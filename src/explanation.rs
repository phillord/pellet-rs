//! Explanations: minimal sets of axioms that entail something (Pellet `PelletExplanation`).
//!
//! A *justification* is a set of the ontology's axioms that entails the target and loses the
//! entailment when any one axiom is removed. [`explain`] finds one, [`explain_all`] finds them
//! all (or the first few) with Reiter's hitting set tree, as Pellet's `HSTExplanationGenerator`
//! does.
//!
//! Pellet can find a single justification two ways: the glass box traces axioms through the
//! dependency sets of the tableau (`USE_TRACING`), and the black box (`BlackBoxExplanation`)
//! treats the reasoner as an oracle for "is it entailed" and shrinks a set of axioms. Only the
//! black box is ported here. It needs nothing from the tableau, so it explains whatever the
//! reasoner can decide, at the price of many entailment tests (each loads the subset into a fresh
//! knowledge base). The glass box waits for dependency sets to carry axioms (see
//! `docs/architecture.md`, section 18). The black box here is Pellet's expand-then-contract with
//! the contraction done by QuickXplain (divide and conquer), which needs fewer tests than a
//! sliding window.
//!
//! As in Pellet every target is reduced to a satisfiability or consistency test (Pellet's
//! `SatisfiabilityConverter`): `C SubClassOf D` is the unsatisfiability of `C and not(D)`, and
//! `a : C` the inconsistency of the ontology with `a : not(C)`. An inconsistent subset therefore
//! entails everything, and the justification of an entailment may be a justification of
//! inconsistency.
//!
//! [`Options::timeout`] and [`Options::interrupt`] cover the whole call. If they stop
//! [`explain_all`] after the first justification it returns what it has, with
//! [`Explanations::stopped`] set; stopped before the first, it is an [`Unsupported`] with an
//! [`interruption`](Unsupported::interruption).

use std::collections::{BTreeSet, HashSet};
use std::time::Instant;

use horned_owl::model::{
    AnnotatedComponent, Build, ClassExpression, Component, ComponentKind, EquivalentClasses,
    ForIRI, Individual, Kinded, MutableOntology, Ontology, IRI,
};
use horned_owl::ontology::set::SetOntology;
use horned_owl::visitor::immutable::{Visit, Walk};

use crate::kb::load::{coverage, load, Coverage};
use crate::options::{Interruption, Options};
use crate::reasoner::Unsupported;

/// IRI of the class standing for the target in the test ontologies.
const TARGET: &str = "urn:pellet-rs:explanation#target";

/// A minimal set of axioms with an entailment.
pub type Justification<A> = BTreeSet<AnnotatedComponent<A>>;

/// What to explain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Entailment<A: ForIRI> {
    /// The ontology has no model.
    Inconsistent,
    /// The class expression cannot have instances.
    Unsatisfiable(ClassExpression<A>),
    /// `sub SubClassOf sup`.
    SubClassOf {
        sub: ClassExpression<A>,
        sup: ClassExpression<A>,
    },
    /// `individual : class`.
    ClassAssertion {
        individual: Individual<A>,
        class: ClassExpression<A>,
    },
}

/// Justifications found by [`explain_all`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Explanations<A: ForIRI> {
    /// Distinct justifications, in the order found.
    pub justifications: Vec<Justification<A>>,
    /// Why the search stopped early, if it did. Then there may be more justifications.
    pub stopped: Option<Interruption>,
    /// The ontology has axioms the reasoner cannot load yet (see
    /// [`Coverage::Deferred`]). They were left out of the search, so there may be more
    /// justifications, namely those that use them.
    pub incomplete: bool,
}

/// One justification of `entailment` in `ontology`, or `None` if it is not entailed.
pub fn explain<A: ForIRI, O: Ontology<A>>(
    ontology: &O,
    entailment: &Entailment<A>,
    options: Options,
) -> Result<Option<Justification<A>>, Unsupported> {
    let explainer = Explainer::new(ontology, entailment, options)?;
    let all: Vec<usize> = (0..explainer.axioms.len()).collect();
    let found = explainer.justification(&all)?;
    explainer.check_not_missed(found.is_some())?;
    Ok(found.map(|j| explainer.to_set(&j)))
}

/// Every justification of `entailment` in `ontology`, or the first `max` found. Empty if it is
/// not entailed.
pub fn explain_all<A: ForIRI, O: Ontology<A>>(
    ontology: &O,
    entailment: &Entailment<A>,
    max: Option<usize>,
    options: Options,
) -> Result<Explanations<A>, Unsupported> {
    let explainer = Explainer::new(ontology, entailment, options)?;
    let mut found: Vec<Vec<usize>> = Vec::new();
    let stopped = match explainer.hitting_set_tree(max, &mut found) {
        Ok(()) => None,
        Err(e) if !found.is_empty() && e.interruption().is_some() => e.interruption(),
        Err(e) => return Err(e),
    };
    explainer.check_not_missed(!found.is_empty())?;
    Ok(Explanations {
        justifications: found.iter().map(|j| explainer.to_set(j)).collect(),
        stopped,
        incomplete: explainer.deferred.is_some(),
    })
}

struct Explainer<A: ForIRI> {
    /// The ontology's logical axioms, in a fixed order; justifications are lists of indices.
    axioms: Vec<AnnotatedComponent<A>>,
    /// The IRIs each axiom mentions.
    signatures: Vec<HashSet<IRI<A>>>,
    /// Axioms every test ontology gets besides the subset, defining the target.
    extra: Vec<AnnotatedComponent<A>>,
    /// The IRIs of the entailment.
    target_signature: HashSet<IRI<A>>,
    /// Whether the target is the satisfiability of the class [`TARGET`].
    target_class: bool,
    options: Options,
    deadline: Option<Instant>,
    /// Why the first axiom the loader would skip (not loaded yet) is not among `axioms`.
    deferred: Option<String>,
}

impl<A: ForIRI> Explainer<A> {
    fn new<O: Ontology<A>>(
        ontology: &O,
        entailment: &Entailment<A>,
        options: Options,
    ) -> Result<Self, Unsupported> {
        // An axiom the loader skips cannot take part in a test, so it stays out of the pool
        // rather than making every explanation unsupported.
        let mut deferred = None;
        let mut axioms: Vec<_> = ontology
            .iter()
            .filter(|ac| is_logical(ac.component.kind()))
            .filter(|ac| match coverage(ac.component.kind()) {
                Coverage::Deferred(why) => {
                    deferred.get_or_insert_with(|| {
                        format!("{:?}: not loaded: {why}", ac.component.kind())
                    });
                    false
                }
                _ => true,
            })
            .cloned()
            .collect();
        axioms.sort();
        let signatures = axioms.iter().map(signature_of).collect();

        let build = Build::<A>::new();
        let target = ClassExpression::Class(build.class(TARGET));
        let (extra, target_class, target_signature) = match entailment {
            Entailment::Inconsistent => (vec![], false, HashSet::new()),
            Entailment::Unsatisfiable(c) => (
                vec![equivalent(target, c.clone())],
                true,
                class_signature(c),
            ),
            Entailment::SubClassOf { sub, sup } => {
                let counterexample = ClassExpression::ObjectIntersectionOf(vec![
                    sub.clone(),
                    ClassExpression::ObjectComplementOf(Box::new(sup.clone())),
                ]);
                let mut signature = class_signature(sub);
                signature.extend(class_signature(sup));
                (vec![equivalent(target, counterexample)], true, signature)
            }
            Entailment::ClassAssertion { individual, class } => {
                let mut signature = class_signature(class);
                signature.extend(individual_signature(individual));
                let assertion = Component::ClassAssertion(horned_owl::model::ClassAssertion {
                    ce: ClassExpression::ObjectComplementOf(Box::new(class.clone())),
                    i: individual.clone(),
                });
                (vec![assertion.into()], false, signature)
            }
        };
        let deadline = options.timeout.map(|t| Instant::now() + t);
        Ok(Explainer {
            axioms,
            signatures,
            extra,
            target_signature,
            target_class,
            options,
            deadline,
            deferred,
        })
    }

    /// Fail if nothing was found but axioms were left out: the entailment may need them.
    fn check_not_missed(&self, found: bool) -> Result<(), Unsupported> {
        match (&self.deferred, found) {
            (Some(why), false) => Err(Unsupported::new(why.clone())),
            _ => Ok(()),
        }
    }

    fn to_set(&self, indices: &[usize]) -> Justification<A> {
        indices.iter().map(|&i| self.axioms[i].clone()).collect()
    }

    /// Is the target entailed by the axioms at `indices`?
    fn entailed(&self, indices: &[usize]) -> Result<bool, Unsupported> {
        let mut options = self.options.clone();
        if let Some(deadline) = self.deadline {
            let left = deadline.saturating_duration_since(Instant::now());
            if left.is_zero() {
                return Err(Interruption::TimedOut.into());
            }
            options.timeout = Some(left);
        }
        if options.interrupt.is_cancelled() {
            return Err(Interruption::Cancelled.into());
        }
        let mut test = SetOntology::default();
        for &i in indices {
            test.insert(self.axioms[i].clone());
        }
        for ac in &self.extra {
            test.insert(ac.clone());
        }
        let loaded = load(&test);
        if let Some(w) = loaded.warnings.first() {
            return Err(Unsupported::new(format!("{:?}: {}", w.kind, w.message)));
        }
        let mut kb = loaded.kb;
        kb.set_options(options);
        kb.control().check()?;
        if !kb.is_consistent()? {
            return Ok(true);
        }
        if !self.target_class {
            return Ok(false);
        }
        let target_iri = Build::<A>::new().iri(TARGET);
        let target = kb
            .classes()
            .find(|(_, iri)| **iri == target_iri)
            .map(|(id, _)| id)
            .expect("the target class is defined by an axiom of every test ontology");
        let term = kb.terms.class(target);
        Ok(!kb.is_satisfiable(term)?)
    }

    /// One justification within `pool`, or `None` if `pool` does not entail the target.
    fn justification(&self, pool: &[usize]) -> Result<Option<Vec<usize>>, Unsupported> {
        if !self.entailed(pool)? {
            return Ok(None);
        }
        let expanded = self.expand(pool)?;
        let mut justification = Vec::new();
        self.contract(&mut Vec::new(), false, &expanded, &mut justification)?;
        justification.sort_unstable();
        Ok(Some(justification))
    }

    /// A subset of `pool` that entails the target, grown from the axioms that mention the
    /// target's symbols, then those that mention theirs, and so on. `pool` must entail it.
    fn expand(&self, pool: &[usize]) -> Result<Vec<usize>, Unsupported> {
        let mut signature = self.target_signature.clone();
        let mut chosen = Vec::new();
        let mut rest = pool.to_vec();
        while !rest.is_empty() {
            let (mut hit, miss): (Vec<_>, Vec<_>) = rest
                .iter()
                .partition(|&&i| !self.signatures[i].is_disjoint(&signature));
            if hit.is_empty() {
                // Nothing is related to what we have: the entailment does not turn on symbols
                // (inconsistency, say), so take it all.
                hit = miss.clone();
            }
            rest = if hit.len() == rest.len() {
                vec![]
            } else {
                miss
            };
            for &i in &hit {
                signature.extend(self.signatures[i].iter().cloned());
            }
            chosen.extend(hit);
            if self.entailed(&chosen)? {
                break;
            }
        }
        Ok(chosen)
    }

    /// QuickXplain: push into `out` a minimal subset of `candidates` that, with `background`,
    /// entails the target. `background` is changed during the call, and restored. `grown` is
    /// whether `background` has changed since the entailment was last found not to hold.
    fn contract(
        &self,
        background: &mut Vec<usize>,
        grown: bool,
        candidates: &[usize],
        out: &mut Vec<usize>,
    ) -> Result<(), Unsupported> {
        if grown && self.entailed(background)? {
            return Ok(());
        }
        if candidates.len() <= 1 {
            out.extend_from_slice(candidates);
            return Ok(());
        }
        let (first, second) = candidates.split_at(candidates.len() / 2);
        let mark = background.len();
        background.extend_from_slice(first);
        let mut from_second = Vec::new();
        self.contract(background, true, second, &mut from_second)?;
        background.truncate(mark);
        background.extend_from_slice(&from_second);
        let mut from_first = Vec::new();
        self.contract(background, !from_second.is_empty(), first, &mut from_first)?;
        background.truncate(mark);
        out.extend(from_first);
        out.extend(from_second);
        Ok(())
    }

    /// Reiter's hitting set tree over single justifications: remove one axiom of each known
    /// justification in turn and look for another justification in what is left. A path
    /// that some known justification misses needs no new search. `found` is filled as it goes,
    /// so it is kept if a test is interrupted.
    fn hitting_set_tree(
        &self,
        max: Option<usize>,
        found: &mut Vec<Vec<usize>>,
    ) -> Result<(), Unsupported> {
        let all: Vec<usize> = (0..self.axioms.len()).collect();
        let Some(first) = self.justification(&all)? else {
            return Ok(());
        };
        found.push(first);
        let mut visited: HashSet<Vec<usize>> = HashSet::new();
        let mut queue = std::collections::VecDeque::from([Vec::<usize>::new()]);
        // Each path is a sorted list of removed axioms; its children remove one more axiom of a
        // justification that avoids the path.
        while let Some(path) = queue.pop_front() {
            if max.is_some_and(|m| found.len() >= m) {
                break;
            }
            let known = found
                .iter()
                .find(|j| j.iter().all(|a| path.binary_search(a).is_err()))
                .cloned();
            let justification = match known {
                Some(j) => j,
                None => {
                    let pool: Vec<usize> =
                        all.iter().copied().filter(|a| !path.contains(a)).collect();
                    match self.justification(&pool)? {
                        Some(j) => {
                            found.push(j.clone());
                            j
                        }
                        None => continue,
                    }
                }
            };
            for &axiom in &justification {
                let mut child = path.clone();
                child.push(axiom);
                child.sort_unstable();
                if visited.insert(child.clone()) {
                    queue.push_back(child);
                }
            }
        }
        Ok(())
    }
}

/// Components with logical content, which can be part of a justification.
fn is_logical(kind: ComponentKind) -> bool {
    use ComponentKind::*;
    !matches!(
        kind,
        DeclareClass
            | DeclareObjectProperty
            | DeclareDataProperty
            | DeclareAnnotationProperty
            | DeclareNamedIndividual
            | DeclareDatatype
    ) && matches!(coverage(kind), Coverage::Loaded | Coverage::Deferred(_))
}

fn equivalent<A: ForIRI>(a: ClassExpression<A>, b: ClassExpression<A>) -> AnnotatedComponent<A> {
    Component::EquivalentClasses(EquivalentClasses(vec![a, b])).into()
}

/// Collects every IRI visited.
struct Iris<A: ForIRI>(HashSet<IRI<A>>);

impl<A: ForIRI> Visit<A> for Iris<A> {
    fn visit_iri(&mut self, iri: &IRI<A>) {
        self.0.insert(iri.clone());
    }
}

fn signature_of<A: ForIRI>(ac: &AnnotatedComponent<A>) -> HashSet<IRI<A>> {
    let mut walk = Walk::new(Iris(HashSet::new()));
    walk.component(&ac.component);
    walk.into_visit().0
}

fn class_signature<A: ForIRI>(c: &ClassExpression<A>) -> HashSet<IRI<A>> {
    let mut walk = Walk::new(Iris(HashSet::new()));
    walk.class_expression(c);
    walk.into_visit().0
}

fn individual_signature<A: ForIRI>(i: &Individual<A>) -> HashSet<IRI<A>> {
    let mut walk = Walk::new(Iris(HashSet::new()));
    walk.individual(i);
    walk.into_visit().0
}

//! Explanations: minimal sets of axioms that entail something (Pellet `PelletExplanation`).
//!
//! A *justification* is a set of the ontology's axioms that entails the target and loses the
//! entailment when any one axiom is removed. [`explain`] finds one, [`explain_all`] finds them
//! all (or the first few) with Reiter's hitting set tree, as Pellet's `HSTExplanationGenerator`
//! does.
//!
//! Pellet can find a single justification two ways: the glass box traces axioms through the
//! dependency sets of the tableau (`USE_TRACING`), and the black box (`BlackBoxExplanation`)
//! treats the reasoner as a test of "is it entailed" and shrinks a set of axioms. The black box
//! needs nothing from the tableau, so it explains whatever the reasoner can decide, at the price
//! of many entailment tests (each loads the subset into a fresh knowledge base). Both are
//! ported. With [`Options::glass_box`] (the default) a tracing run first names the axioms
//! of the contradiction, and only those are shrunk. The black box here is Pellet's expand-then-contract with
//! the contraction done by QuickXplain (divide and conquer), which needs fewer tests than a
//! sliding window.
//!
//! As in Pellet every target is reduced to a satisfiability or consistency test (Pellet's
//! `SatisfiabilityConverter`): `C SubClassOf D` is the unsatisfiability of `C and not(D)`, and
//! `a : C` the inconsistency of the ontology with `a : not(C)`.
//!
//! As in Pellet an inconsistent ontology explains only its inconsistency
//! ([`Entailment::Inconsistent`], or `owl:Thing` unsatisfiable): anything else is
//! [`Error::Inconsistent`], which costs a consistency test before the search.
//!
//! [`Options::timeout`] and [`Options::interrupt`] cover the whole call. If they stop
//! [`explain_all`] after the first justification it returns what it has, with
//! [`Explanations::stopped`] set; stopped before the first, it is [`Error::Interrupted`].

use std::collections::{BTreeSet, HashMap, HashSet};
use std::time::Instant;

use horned_owl::model::{
    AnnotatedComponent, Build, ClassExpression, Component, ComponentKind, EquivalentClasses,
    ForIRI, Individual, Kinded, MutableOntology, Ontology, IRI,
};
use horned_owl::ontology::set::SetOntology;
use horned_owl::visitor::immutable::{Visit, Walk};

use crate::el::classifier::{self as el, Goal};
use crate::el::saturation::ElError;
use crate::kb::load::{coverage, load_kb, source_order, Coverage};
use crate::kb::trace::Trace;
use crate::kb::KnowledgeBase;
use crate::options::{Interruption, Options};
use crate::reasoner::{OWL_NOTHING, OWL_THING};
use crate::terms::TermId;
use crate::Error;

/// IRI of the class standing for the target in the test ontologies.
const TARGET: &str = "urn:pellet-rs:explanation#target";

/// IRI of the class standing for the super class of a subsumption in the EL test ontologies.
const TARGET_SUP: &str = "urn:pellet-rs:explanation#target-sup";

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

/// Is `entailment` the inconsistency of the ontology, in one of the forms Pellet's
/// `SatisfiabilityConverter` reduces to `owl:Thing`?
fn asks_for_inconsistency<A: ForIRI>(entailment: &Entailment<A>) -> bool {
    let is = |c: &ClassExpression<A>, iri: &str| matches!(c, ClassExpression::Class(c) if c.0.as_ref() == iri);
    match entailment {
        Entailment::Inconsistent => true,
        Entailment::Unsatisfiable(c) => is(c, OWL_THING),
        Entailment::SubClassOf { sub, sup } => is(sub, OWL_THING) && is(sup, OWL_NOTHING),
        Entailment::ClassAssertion { .. } => false,
    }
}

/// Justifications found by [`explain_all`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Explanations<A: ForIRI> {
    /// Distinct justifications, in the order found.
    pub justifications: Vec<Justification<A>>,
    /// Why the search stopped early, if it did. Then there may be more justifications.
    pub stopped: Option<Interruption>,
}

/// One justification of `entailment` in `ontology`, or `None` if it is not entailed.
/// [`Error::Inconsistent`] if the ontology is and `entailment` asks about something else.
pub fn explain<A: ForIRI, O: Ontology<A>>(
    ontology: &O,
    entailment: &Entailment<A>,
    options: Options,
) -> Result<Option<Justification<A>>, Error> {
    let explainer = Explainer::new(ontology, entailment, options)?;
    let all: Vec<usize> = (0..explainer.axioms.len()).collect();
    let found = explainer.justification(&all)?;
    Ok(found.map(|j| explainer.to_set(&j)))
}

/// Every justification of `entailment` in `ontology`, or the first `max` found. Empty if it is
/// not entailed, or if `max` is 0. Errors as [`explain`] does.
pub fn explain_all<A: ForIRI, O: Ontology<A>>(
    ontology: &O,
    entailment: &Entailment<A>,
    max: Option<usize>,
    options: Options,
) -> Result<Explanations<A>, Error> {
    let explainer = Explainer::new(ontology, entailment, options)?;
    let mut found: Vec<Vec<usize>> = Vec::new();
    let stopped = match explainer.hitting_set_tree(max, &mut found) {
        Ok(()) => None,
        Err(e) if !found.is_empty() && e.interruption().is_some() => e.interruption(),
        Err(e) => return Err(e),
    };
    Ok(Explanations {
        justifications: found.iter().map(|j| explainer.to_set(j)).collect(),
        stopped,
    })
}

/// The target put as a question for the EL saturation, which has no negation: the classes
/// standing for the sides of the subsumption are defined by the entailment's expressions.
struct ElTarget<A: ForIRI> {
    /// What every test ontology gets besides the subset, in place of `Explainer::extra`.
    extra: Vec<AnnotatedComponent<A>>,
    /// The individual whose class is asked, if any.
    individual: Option<Individual<A>>,
    /// Whether the super class is `Bottom`, and not the class [`TARGET_SUP`].
    sup_bottom: bool,
    /// For `Inconsistent`, which has no subsumption.
    inconsistent: bool,
}

struct Explainer<A: ForIRI> {
    /// The ontology's logical axioms, in a fixed order; justifications are lists of indices.
    axioms: Vec<AnnotatedComponent<A>>,
    /// The IRIs each axiom mentions.
    signatures: Vec<HashSet<IRI<A>>>,
    /// Axioms every test ontology gets besides the subset, defining the target.
    extra: Vec<AnnotatedComponent<A>>,
    /// How the EL saturation tests the target (TASK-238).
    el: ElTarget<A>,
    /// The IRIs of the entailment.
    target_signature: HashSet<IRI<A>>,
    /// Whether the target is the satisfiability of the class [`TARGET`].
    target_class: bool,
    options: Options,
    deadline: Option<Instant>,
}

impl<A: ForIRI> Explainer<A> {
    fn new<O: Ontology<A>>(
        ontology: &O,
        entailment: &Entailment<A>,
        options: Options,
    ) -> Result<Self, Error> {
        let mut axioms: Vec<_> = ontology
            .iter()
            .filter(|ac| is_logical(ac.component.kind()))
            .cloned()
            .collect();
        axioms.sort();
        let signatures = axioms.iter().map(signature_of).collect();

        let deadline = options.timeout.and_then(|t| Instant::now().checked_add(t));
        // Asking for the inconsistency, which needs nothing added to the test ontologies.
        let mut explainer = Explainer {
            axioms,
            signatures,
            extra: vec![],
            el: ElTarget {
                extra: vec![],
                individual: None,
                sup_bottom: true,
                inconsistent: true,
            },
            target_signature: HashSet::new(),
            target_class: false,
            options,
            deadline,
        };
        if !asks_for_inconsistency(entailment) {
            let all: Vec<usize> = (0..explainer.axioms.len()).collect();
            if explainer.entailed(&all)? {
                return Err(Error::Inconsistent);
            }
        }
        explainer.ask(entailment);
        Ok(explainer)
    }

    /// Turn the question from the inconsistency of the ontology to `entailment`.
    fn ask(&mut self, entailment: &Entailment<A>) {
        let build = Build::<A>::new();
        let target = ClassExpression::Class(build.class(TARGET));
        let target_sup = ClassExpression::Class(build.class(TARGET_SUP));
        // The question as the tableau gets it (what every test ontology gets, whether the
        // target is a class, and its symbols) and as the EL saturation does.
        let el = |extra, individual, sup_bottom| ElTarget {
            extra,
            individual,
            sup_bottom,
            inconsistent: false,
        };
        let (extra, target_class, target_signature, el) = match entailment {
            Entailment::Inconsistent => return,
            Entailment::Unsatisfiable(c) => {
                let definition = equivalent(target, c.clone());
                let el = el(vec![definition.clone()], None, true);
                (vec![definition], true, class_signature(c), el)
            }
            Entailment::SubClassOf { sub, sup } => {
                let counterexample = ClassExpression::ObjectIntersectionOf(vec![
                    sub.clone(),
                    ClassExpression::ObjectComplementOf(Box::new(sup.clone())),
                ]);
                let mut signature = class_signature(sub);
                signature.extend(class_signature(sup));
                let sides = vec![
                    equivalent(target.clone(), sub.clone()),
                    equivalent(target_sup, sup.clone()),
                ];
                let extra = vec![equivalent(target, counterexample)];
                (extra, true, signature, el(sides, None, false))
            }
            Entailment::ClassAssertion { individual, class } => {
                let mut signature = class_signature(class);
                signature.extend(individual_signature(individual));
                let assertion = Component::ClassAssertion(horned_owl::model::ClassAssertion {
                    ce: ClassExpression::ObjectComplementOf(Box::new(class.clone())),
                    i: individual.clone(),
                });
                let sup = vec![equivalent(target_sup, class.clone())];
                let el = el(sup, Some(individual.clone()), false);
                (vec![assertion.into()], false, signature, el)
            }
        };

        self.extra = extra;
        self.el = el;
        self.target_signature = target_signature;
        self.target_class = target_class;
    }

    fn to_set(&self, indices: &[usize]) -> Justification<A> {
        indices.iter().map(|&i| self.axioms[i].clone()).collect()
    }

    /// Is the target entailed by the axioms at `indices`?
    fn entailed(&self, indices: &[usize]) -> Result<bool, Error> {
        if self.options.glass_box {
            if let Some(found) = self.el_trace(indices, false)? {
                return Ok(found.is_some());
            }
        }
        let options = self.test_options()?;
        let test = self.test_ontology(indices);
        let mut kb = load_kb(&test, &options)?;
        kb.control().check()?;
        if !kb.is_consistent()? {
            return Ok(true);
        }
        if !self.target_class {
            return Ok(false);
        }
        let term = Self::target_term(&mut kb);
        Ok(!kb.is_satisfiable(term)?)
    }

    /// The test ontology of the axioms at `indices`, with the definition of the target.
    fn test_ontology(&self, indices: &[usize]) -> SetOntology<A> {
        self.test_ontology_with(indices, &self.extra)
    }

    /// The test ontology of the axioms at `indices`, with `extra` the definition of the target.
    fn test_ontology_with(
        &self,
        indices: &[usize],
        extra: &[AnnotatedComponent<A>],
    ) -> SetOntology<A> {
        let mut test = SetOntology::default();
        for &i in indices {
            test.insert(self.axioms[i].clone());
        }
        for ac in extra {
            test.insert(ac.clone());
        }
        test
    }

    /// The options of one test: what is left of the clock, or an error if it has run out.
    fn test_options(&self) -> Result<Options, Error> {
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
        Ok(options)
    }

    /// The class standing for the target in `kb`.
    fn target_term(kb: &mut KnowledgeBase<A>) -> TermId {
        Self::class_term(kb, TARGET)
    }

    /// The class `iri` of the test ontology.
    fn class_term(kb: &mut KnowledgeBase<A>, iri: &str) -> TermId {
        let target_iri = Build::<A>::new().iri(iri);
        let target = kb
            .classes()
            .find(|(_, iri)| **iri == target_iri)
            .map(|(id, _)| id)
            .expect("the target class is defined by an axiom of every test ontology");
        kb.terms.class(target)
    }

    /// The glass box: the axioms among `pool` that one tracing run names as the cause of the
    /// contradiction. `Ok(None)` if the tracing run finds none (the target is not entailed) or
    /// cannot say (a path it does not cover took part); then the black box decides. The set
    /// entails the target, but it need not be minimal and the caller checks it.
    fn traced(&self, pool: &[usize]) -> Result<Option<Vec<usize>>, Error> {
        let mut options = self.test_options()?;
        options.tracing = true;
        let test = self.test_ontology(pool);
        let mut kb = load_kb(&test, &options)?;
        kb.control().check()?;
        let trace = match kb.trace_inconsistent()? {
            Some(trace) => Some(trace),
            None if self.target_class => {
                let term = Self::target_term(&mut kb);
                kb.trace_unsatisfiable(term)?
            }
            None => None,
        };
        let Some(trace) = trace.filter(|t| t.complete) else {
            return Ok(None);
        };
        Ok(Some(self.named_axioms(&test, pool, &trace)))
    }

    /// The axioms among `pool` that the trace of a run over `test` names. The ids are positions
    /// in the sorted test ontology; those of the target's own definition are not axioms of the
    /// ontology.
    fn named_axioms(&self, test: &SetOntology<A>, pool: &[usize], trace: &Trace) -> Vec<usize> {
        let order = source_order(test);
        let by_axiom: HashMap<&AnnotatedComponent<A>, usize> =
            pool.iter().map(|&i| (&self.axioms[i], i)).collect();
        let mut found: Vec<usize> = trace
            .axioms
            .iter()
            .filter_map(|&id| by_axiom.get(order[id as usize]).copied())
            .collect();
        found.sort_unstable();
        found
    }

    /// Ask the EL saturation whether the axioms at `pool` entail the target, and if `traced`
    /// which of them it used (a sufficient set). `Ok(None)` if the saturation cannot say (not
    /// EL, or a trace it cannot complete), and the tableau must; otherwise `Some(None)` is "not
    /// entailed" and `Some(Some(set))` the set (empty when not traced).
    fn el_trace(&self, pool: &[usize], traced: bool) -> Result<Option<Option<Vec<usize>>>, Error> {
        let target = &self.el;
        let options = self.test_options()?;
        let test = self.test_ontology_with(pool, &target.extra);
        let mut kb = load_kb(&test, &options)?;
        kb.control().check()?;
        let goal = if target.inconsistent {
            Goal::Inconsistent
        } else {
            let sub = match &target.individual {
                Some(individual) => {
                    let id = kb.individual(individual);
                    kb.terms.nominal(id)
                }
                None => Self::target_term(&mut kb),
            };
            let sup = if target.sup_bottom {
                kb.terms.bottom()
            } else {
                Self::class_term(&mut kb, TARGET_SUP)
            };
            Goal::Subsumed { sub, sup }
        };
        match el::entails(&mut kb, goal, traced) {
            Ok(None) => Ok(Some(None)),
            Ok(Some(_)) if !traced => Ok(Some(Some(Vec::new()))),
            Ok(Some(trace)) if trace.complete => {
                Ok(Some(Some(self.named_axioms(&test, pool, &trace))))
            }
            Ok(Some(_)) | Err(ElError::NotEl(_)) => Ok(None),
            Err(ElError::Interrupted(why)) => Err(why.into()),
        }
    }

    /// One justification within `pool`, or `None` if `pool` does not entail the target.
    fn justification(&self, pool: &[usize]) -> Result<Option<Vec<usize>>, Error> {
        if self.options.glass_box {
            // EL: the saturation names the axioms (and so also decides whether it is entailed).
            // Otherwise the tracing tableau does.
            let found = match self.el_trace(pool, true)? {
                Some(None) => return Ok(None),
                Some(Some(found)) => Some(found),
                None => self.traced(pool)?,
            };
            // The trace is a sufficient set (checked, as it is one test on a small set), so
            // shrinking it is all that is left. Anything else goes to the black box.
            if let Some(found) = found {
                if self.entailed(&found)? {
                    return self.shrink(&found).map(Some);
                }
            }
        }
        if !self.entailed(pool)? {
            return Ok(None);
        }
        let expanded = self.expand(pool)?;
        self.shrink(&expanded).map(Some)
    }

    /// A justification within `entailing`, a set that entails the target.
    fn shrink(&self, entailing: &[usize]) -> Result<Vec<usize>, Error> {
        let mut justification = Vec::new();
        // QuickXplain takes it that no axioms at all do not entail the target.
        if entailing.is_empty() || self.entailed(&[])? {
            return Ok(justification);
        }
        self.contract(&mut Vec::new(), false, entailing, &mut justification)?;
        justification.sort_unstable();
        Ok(justification)
    }

    /// A subset of `pool` that entails the target, grown from the axioms that mention the
    /// target's symbols, then those that mention theirs, and so on. `pool` must entail it.
    fn expand(&self, pool: &[usize]) -> Result<Vec<usize>, Error> {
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
    ) -> Result<(), Error> {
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
    ) -> Result<(), Error> {
        if max == Some(0) {
            return Ok(());
        }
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
    ) && coverage(kind) == Coverage::Loaded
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

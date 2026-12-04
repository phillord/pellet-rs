//! EL classification of a knowledge base: the wiring of Pellet's
//! `SimplifiedELClassifier.classify()`.
//!
//! Pellet picks the EL classifier only when the expressivity is EL and
//! otherwise falls back to the tableau. [`classify`] applies that gate
//! ([`crate::expressivity::el_expressivity`]) and declines the uses of the
//! top role Pellet's EL classifier mishandles, then saturates and builds the
//! taxonomy.

use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap};

use super::concept::ConceptId;
use super::hierarchy;
use super::saturation::{saturate, saturate_traced, ElError, Saturation};
use super::trace::Tracer;
use crate::expressivity::{self, NotEl};
use crate::kb::abox::{Assertion, Identities};
use crate::kb::rbox::{RoleAxiom, RoleBox};
use crate::kb::trace::Trace;
use crate::kb::{KnowledgeBase, Origins, TOP_OBJECT_PROPERTY};
use crate::tableau::depset::DepSet;
use crate::taxonomy::Taxonomy;
use crate::tbox::{Axiom, Axioms};
use crate::terms::{IndividualId, RoleExpr, RoleId, TermId};
use horned_owl::model::ForIRI;

/// The named classes each individual is an instance of (realisation), as
/// terms, with `Top` among them.
pub type Types = HashMap<IndividualId, BTreeSet<TermId>>;

/// The outcome of classifying an EL knowledge base.
#[derive(Debug)]
pub enum Classified {
    /// `Top` is unsatisfiable: no model, so nothing is worth reporting.
    Inconsistent,
    Taxonomy(Taxonomy<TermId>, Types),
}

/// Refuse the uses of `owl:topObjectProperty` the saturation cannot decide: the role, or a role
/// above it (which then relates every pair too), in a role chain or in an
/// existential restriction (`some(top, C)` holds everywhere once `C` has an instance, a global
/// fact the saturation does not track) and a domain on it. Pellet's EL classifier answers these
/// wrongly (found with the gold standard, TASK-110: `A SubClassOf some(r, B)`, `B SubClassOf C`,
/// `some(top, C) SubClassOf X` makes `A` unsatisfiable, and a domain on `top` is not passed on to
/// sub-roles), so we do not reproduce it: [`is_el`] is false for these and the tableau, which is
/// right (HermiT agrees), classifies them. A deviation from Pellet, TASK-113 (`docs/deviations.md`).
/// Being a super-role of the other roles, and having a range, are handled. A chain through a
/// universal role needs edges between unrelated concepts, which are not made (TASK-275).
fn check_top_role<A: ForIRI>(kb: &KnowledgeBase<A>, roles: &RoleBox) -> Result<(), NotEl> {
    let Some(top) = kb.role_named(TOP_OBJECT_PROPERTY) else {
        return Ok(());
    };
    let top_domain = kb
        .rbox
        .iter()
        .any(|a| matches!(a, RoleAxiom::Domain { role: RoleExpr::Named(r), .. } if *r == top));
    let some_over_universal = kb
        .roles()
        .any(|(r, _)| roles.is_top(RoleExpr::Named(r)) && kb.terms.has_some_over(r));
    // A chain that gives a universal role says nothing; one through it, to another role, does.
    let chain_through_universal = roles.role_exprs().any(|sup| {
        !roles.is_top(sup)
            && roles
                .sub_role_chains(sup)
                .iter()
                .any(|chain| chain.iter().any(|&r| roles.is_top(r)))
    });
    if top_domain || some_over_universal || chain_through_universal {
        return Err(NotEl(
            "owl:topObjectProperty in a restriction, in a chain or with a domain is not handled"
                .into(),
        ));
    }
    Ok(())
}

/// The TBox and the ABox as axioms about one nominal concept per individual,
/// which the saturation treats as a named class: `{i} SubClassOf C` for each
/// assertion `i : C`, `{i} SubClassOf some(r, {j})` for `r(i, j)`, and
/// `{i} EquivalentClasses {j}` for `SameIndividual`. Every individual gets
/// a concept, so those with no assertions still have `Top` as a type.
///
/// With `why` the sets naming each axiom of the result by ontology component are also made, in
/// order (see [`super::trace`]).
fn abox_axioms<A: ForIRI>(kb: &mut KnowledgeBase<A>, mut why: Option<&mut Vec<DepSet>>) -> Axioms {
    let mut axioms = kb.tbox.clone();
    if let Some(why) = why.as_deref_mut() {
        why.extend(Origins::whys(&kb.origins.tbox, kb.tbox.len()));
    }
    let mut note = |set: DepSet| {
        if let Some(why) = why.as_deref_mut() {
            why.push(set);
        }
    };
    let individuals: Vec<_> = kb.individuals().map(|(i, _)| i).collect();
    for i in individuals {
        let (sub, sup) = (kb.terms.nominal(i), kb.terms.top());
        axioms.add(Axiom::SubClassOf { sub, sup });
        note(DepSet::empty());
    }
    for (index, assertion) in kb.abox.iter().enumerate() {
        let terms = &mut kb.terms;
        // A data role is never EL.
        if matches!(assertion, Assertion::Different(_) | Assertion::Data { .. }) {
            continue;
        }
        note(Origins::why(&kb.origins.abox, index));
        axioms.add(match *assertion {
            Assertion::Class { individual, class } => Axiom::SubClassOf {
                sub: terms.nominal(individual),
                sup: class,
            },
            Assertion::Role { role, from, to } => {
                let to = terms.nominal(to);
                Axiom::SubClassOf {
                    sub: terms.nominal(from),
                    sup: terms.some(role, to),
                }
            }
            Assertion::Same(a, b) => Axiom::EquivalentClasses(terms.nominal(a), terms.nominal(b)),
            Assertion::Different(_) | Assertion::Data { .. } => unreachable!("skipped above"),
        });
    }
    axioms
}

/// The concept the saturation made for individual `i`.
fn individual_concept<A: ForIRI>(
    kb: &mut KnowledgeBase<A>,
    sat: &Saturation,
    i: IndividualId,
) -> ConceptId {
    sat.concepts
        .find(kb.terms.nominal(i))
        .expect("every individual is seeded")
}

/// `Top` or an individual that `sat` found unsatisfiable, if any: the ontology then has no model.
fn clash<A: ForIRI>(kb: &mut KnowledgeBase<A>, sat: &Saturation) -> Option<ConceptId> {
    if sat.is_unsatisfiable(sat.top) {
        return Some(sat.top);
    }
    let individuals: Vec<_> = kb.individuals().map(|(i, _)| i).collect();
    individuals
        .into_iter()
        .map(|i| individual_concept(kb, sat, i))
        .find(|&c| sat.is_unsatisfiable(c))
}

/// The named types of each individual in `sat`.
fn types<A: ForIRI>(kb: &mut KnowledgeBase<A>, sat: &Saturation) -> Types {
    let individuals: Vec<_> = kb.individuals().map(|(i, _)| i).collect();
    let mut types = Types::new();
    for i in individuals {
        let nominal = individual_concept(kb, sat, i);
        let named = sat
            .concepts
            .super_classes(nominal)
            .map(|c| sat.concepts.term(c))
            .filter(|&t| kb.terms.is_class(t))
            .chain([kb.terms.top()]);
        types.insert(i, named.collect());
    }
    types
}

/// Is `kb` EL, so that Pellet classifies it with the EL classifier (and not the tableau), and
/// one the saturation decides (not with `owl:topObjectProperty` in a restriction or a domain,
/// which the tableau classifies)?
pub fn is_el<A: ForIRI>(kb: &KnowledgeBase<A>) -> bool {
    let roles = kb.prepare_roles();
    expressivity::el_expressivity(kb, &roles).is_ok()
        && check_top_role(kb, &roles).is_ok()
        && check_complete(&roles).is_ok()
}

/// Classify the named classes of `kb`, which must be an EL ontology.
pub fn classify<A: ForIRI>(kb: &mut KnowledgeBase<A>) -> Result<Classified, ElError> {
    let roles = kb.prepare_roles();
    expressivity::el_expressivity(kb, &roles)?;
    check_top_role(kb, &roles)?;
    check_complete(&roles)?;
    let classes: Vec<_> = kb.classes().map(|(c, _)| c).collect();
    if Identities::new(&kb.abox, kb.individual_count()).is_contradictory() {
        return Ok(Classified::Inconsistent);
    }
    let axioms = if kb.individual_count() == 0 {
        Cow::Borrowed(&kb.tbox)
    } else {
        Cow::Owned(abox_axioms(kb, None))
    };
    let sat = saturate(&mut kb.terms, &axioms, &roles, classes, &kb.control)?;
    if clash(kb, &sat).is_some() {
        return Ok(Classified::Inconsistent);
    }
    let _t = crate::prof::time(crate::prof::Phase::ElHierarchy);
    let types = types(kb, &sat);
    let taxonomy = hierarchy::build(&kb.terms, &sat, &kb.control)?;
    Ok(Classified::Taxonomy(taxonomy, types))
}

/// Refuse the one case the saturation can still lose an entailment in, so the tableau decides
/// (TASK-249): a range on the super-role `s` of a role chain `r1 o ... o rn <= s` that the range
/// of `rn` does not already include. An element at the end of such a chain is in the range of
/// `s`, but the concept standing for it is the filler of an `rn` edge, which is not (the
/// saturation puts the range on the composed edge's target only, `with_range`), so what that
/// element does as a node of its own is missed: `some(r1, A3) <= A3` with `r1 o r1 <= r1` is
/// found, but not `a r0 b`, `r0 o r1 <= r0`, `range(r0) = A2`, `A2 <= some(r1, A4)`,
/// `A0 = some(r1, A1)`, `A2 <= A1` and `A0, A4` disjoint (inconsistent; the chain gives `a r0`
/// the successor of `b`, which is then an `A2`, hence `A1`). Concepts do not carry the context
/// of the edge they were reached by. Pellet's EL classifier misses these as well.
fn check_complete(roles: &RoleBox) -> Result<(), NotEl> {
    for id in 0..roles.role_count() as u32 {
        let s = RoleExpr::Named(RoleId(id));
        let ranges = roles.ranges(s);
        if ranges.is_empty() || roles.is_data(s) {
            continue;
        }
        let unmet = roles.sub_role_chains(s).iter().any(|chain| {
            chain.last().is_some_and(|&last| {
                let of_last = roles.ranges(last);
                ranges.iter().any(|t| !of_last.contains(t))
            })
        });
        if unmet {
            return Err(NotEl("a range on the super-role of a role chain".into()));
        }
    }
    Ok(())
}

/// What to find in a saturation, for [`entails`].
#[derive(Clone, Copy, Debug)]
pub enum Goal {
    /// The ontology has no model.
    Inconsistent,
    /// `sub SubClassOf sup`, with `sub` and `sup` terms of the knowledge base (`sup` may be
    /// `Bottom`); an individual's `sub` is its nominal.
    Subsumed { sub: TermId, sup: TermId },
}

/// Whether the EL knowledge base `kb` entails `goal` (an inconsistent one entails everything),
/// and, if `traced`, the ontology axioms behind it (the glass box for EL, TASK-238; the ids
/// are those of [`Trace`]). `Ok(None)` means it is not entailed. A set is a sufficient one, not
/// a minimal one. `NotEl` for what the saturation cannot decide (the caller uses the tableau).
pub fn entails<A: ForIRI>(
    kb: &mut KnowledgeBase<A>,
    goal: Goal,
    traced: bool,
) -> Result<Option<Trace>, ElError> {
    let roles = if traced {
        kb.prepare_roles_traced()
    } else {
        kb.prepare_roles()
    };
    expressivity::el_expressivity(kb, &roles)?;
    check_top_role(kb, &roles)?;
    check_complete(&roles)?;
    if Identities::new(&kb.abox, kb.individual_count()).is_contradictory() {
        return Err(NotEl("SameIndividual and DifferentIndividuals clash".into()).into());
    }
    let classes: Vec<_> = kb.classes().map(|(c, _)| c).collect();
    let mut why = Vec::new();
    let axioms = Cow::Owned(abox_axioms(kb, traced.then_some(&mut why)));
    let sat = if traced {
        let role_axioms = (0..kb.rbox.len()).fold(DepSet::empty(), |all, i| {
            all.union(&Origins::why(&kb.origins.rbox, i))
        });
        let tracer = Tracer::new(why, role_axioms);
        saturate_traced(&mut kb.terms, &axioms, &roles, classes, &kb.control, tracer)?
    } else {
        saturate(&mut kb.terms, &axioms, &roles, classes, &kb.control)?
    };
    // An inconsistent ontology entails anything: the set is that of the inconsistency.
    let derived = match (clash(kb, &sat), goal) {
        (Some(c), _) => Some(sat.why_super(c, sat.bottom)),
        (None, Goal::Inconsistent) => None,
        (None, Goal::Subsumed { sub, sup }) => {
            let concept = |t| {
                sat.concepts
                    .find(t)
                    .expect("the goal's terms are in the TBox")
            };
            let (sub, sup) = (concept(sub), concept(sup));
            if sat.is_unsatisfiable(sub) {
                Some(sat.why_super(sub, sat.bottom))
            } else if sat.concepts.has_super_class(sub, sup) {
                Some(sat.why_super(sub, sup))
            } else {
                None
            }
        }
    };
    Ok(derived.map(|set| Trace {
        complete: !set.axioms().any(|a| a == DepSet::UNTRACED),
        axioms: set.axioms().filter(|&a| a != DepSet::UNTRACED).collect(),
    }))
}

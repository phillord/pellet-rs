//! EL classification of a knowledge base: the wiring of Pellet's
//! `SimplifiedELClassifier.classify()`.
//!
//! Pellet picks the EL classifier only when the expressivity is EL
//! (`Expressivity.isEL()`: no individuals or nominals, no inverse roles and
//! so on) and otherwise falls back to the tableau. [`classify`] checks the
//! parts of that gate which the loader and saturation do not, then
//! saturates and builds the taxonomy.

use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap};

use super::concept::ConceptId;
use super::hierarchy;
use super::saturation::{saturate, NotEl, Saturation};
use crate::kb::abox::{Assertion, Identities};
use crate::kb::rbox::RoleAxiom;
use crate::kb::KnowledgeBase;
use crate::taxonomy::Taxonomy;
use crate::tbox::{Axiom, Axioms};
use crate::terms::{IndividualId, RoleExpr, TermId};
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

/// Whether a role axiom mentions an inverse role.
fn has_inverse(axiom: &RoleAxiom) -> bool {
    let is_inverse = |r: &RoleExpr| matches!(r, RoleExpr::Inverse(_));
    match axiom {
        RoleAxiom::SubRole { sub, sup } | RoleAxiom::EquivalentRoles(sub, sup) => {
            is_inverse(sub) || is_inverse(sup)
        }
        RoleAxiom::SubRoleChain { chain, sup } => is_inverse(sup) || chain.iter().any(is_inverse),
        RoleAxiom::Transitive(r) | RoleAxiom::Reflexive(r) => is_inverse(r),
        RoleAxiom::Domain { role, .. } | RoleAxiom::Range { role, .. } => is_inverse(role),
    }
}

const BUILTIN_ROLES: [&str; 2] = [
    "http://www.w3.org/2002/07/owl#topObjectProperty",
    "http://www.w3.org/2002/07/owl#bottomObjectProperty",
];

/// Refuse what Pellet's EL expressivity check refuses and the saturation
/// would not notice: nominals in class expressions and inverse roles,
/// including in role assertions.
///
/// Pellet itself reasons about an ontology with individuals with its
/// tableau, which gives the same answers as the EL saturation does here
/// (an individual is a nominal concept; see [`abox_axioms`]), so asserted
/// individuals are accepted when their types are EL.
fn check_profile<A: ForIRI>(kb: &KnowledgeBase<A>) -> Result<(), NotEl> {
    if kb.has_nominal_expressions {
        return Err(NotEl("nominals are not EL".into()));
    }
    // The built-in roles need rules of their own (`some(bottom, C)` is empty).
    if let Some((_, iri)) = kb
        .roles()
        .find(|(_, iri)| BUILTIN_ROLES.contains(&iri.as_ref()))
    {
        return Err(NotEl(format!("built-in role {iri} is not handled yet")));
    }
    let inverse_assertion = kb.abox.iter().any(|a| {
        matches!(
            a,
            Assertion::Role {
                role: RoleExpr::Inverse(_),
                ..
            }
        )
    });
    if inverse_assertion || kb.rbox.iter().any(has_inverse) {
        return Err(NotEl("inverse roles are not EL".into()));
    }
    Ok(())
}

/// The TBox and the ABox as axioms about one nominal concept per individual,
/// which the saturation treats as a named class: `{i} SubClassOf C` for each
/// assertion `i : C`, `{i} SubClassOf some(r, {j})` for `r(i, j)`, and
/// `{i} EquivalentClasses {j}` for `SameIndividual`. Every individual gets
/// a concept, so those with no assertions still have `Top` as a type.
fn abox_axioms<A: ForIRI>(kb: &mut KnowledgeBase<A>) -> Axioms {
    let mut axioms = kb.tbox.clone();
    let individuals: Vec<_> = kb.individuals().map(|(i, _)| i).collect();
    for i in individuals {
        let (sub, sup) = (kb.terms.nominal(i), kb.terms.top());
        axioms.add(Axiom::SubClassOf { sub, sup });
    }
    for assertion in kb.abox.iter() {
        let terms = &mut kb.terms;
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
            Assertion::Different(_) => continue,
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

/// Classify the named classes of `kb`, which must be an EL ontology.
pub fn classify<A: ForIRI>(kb: &mut KnowledgeBase<A>) -> Result<Classified, NotEl> {
    check_profile(kb)?;
    let roles = kb.prepare_roles();
    let classes: Vec<_> = kb.classes().map(|(c, _)| c).collect();
    if Identities::new(&kb.abox, kb.individual_count()).is_contradictory() {
        return Ok(Classified::Inconsistent);
    }
    let axioms = if kb.individual_count() == 0 {
        Cow::Borrowed(&kb.tbox)
    } else {
        Cow::Owned(abox_axioms(kb))
    };
    let sat = saturate(&mut kb.terms, &axioms, &roles, classes)?;
    let individuals: Vec<_> = kb.individuals().map(|(i, _)| i).collect();
    let inconsistent = sat.is_unsatisfiable(sat.top)
        || individuals
            .iter()
            .any(|&i| sat.is_unsatisfiable(individual_concept(kb, &sat, i)));
    if inconsistent {
        return Ok(Classified::Inconsistent);
    }
    let types = types(kb, &sat);
    Ok(Classified::Taxonomy(
        hierarchy::build(&kb.terms, &sat),
        types,
    ))
}

//! EL classification of a knowledge base: the wiring of Pellet's
//! `SimplifiedELClassifier.classify()`.
//!
//! Pellet picks the EL classifier only when the expressivity is EL
//! (`Expressivity.isEL()`: no individuals or nominals, no inverse roles and
//! so on) and otherwise falls back to the tableau. [`classify`] checks the
//! parts of that gate which the loader and saturation do not, then
//! saturates and builds the taxonomy.

use super::hierarchy;
use super::saturation::{saturate, NotEl};
use crate::kb::rbox::RoleAxiom;
use crate::kb::KnowledgeBase;
use crate::taxonomy::Taxonomy;
use crate::terms::{RoleExpr, TermId};
use horned_owl::model::ForIRI;

/// The outcome of classifying an EL knowledge base.
#[derive(Debug)]
pub enum Classified {
    /// `Top` is unsatisfiable: no model, so nothing is worth reporting.
    Inconsistent,
    Taxonomy(Taxonomy<TermId>),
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

/// Refuse what Pellet's EL expressivity check refuses and the saturation
/// would not notice: individuals (and so nominals) and inverse roles.
fn check_profile<A: ForIRI>(kb: &KnowledgeBase<A>) -> Result<(), NotEl> {
    if kb.individual_count() > 0 || !kb.abox.is_empty() {
        return Err(NotEl(
            "individuals are not handled by the EL classifier".into(),
        ));
    }
    if kb.rbox.iter().any(has_inverse) {
        return Err(NotEl("inverse roles are not EL".into()));
    }
    Ok(())
}

/// Classify the named classes of `kb`, which must be an EL ontology.
pub fn classify<A: ForIRI>(kb: &mut KnowledgeBase<A>) -> Result<Classified, NotEl> {
    check_profile(kb)?;
    let roles = kb.prepare_roles();
    let classes: Vec<_> = kb.classes().map(|(c, _)| c).collect();
    let sat = saturate(&mut kb.terms, &kb.tbox, &roles, classes)?;
    if sat.is_unsatisfiable(sat.top) {
        return Ok(Classified::Inconsistent);
    }
    Ok(Classified::Taxonomy(hierarchy::build(&kb.terms, &sat)))
}

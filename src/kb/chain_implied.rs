//! Domains and ranges for the edges a role chain implies (TASK-169).
//!
//! The tableau applies the domain and range of a role to an edge it builds. A chain `a o b <= s`
//! gives `s` an edge that is never built (a universal restriction over `s` reaches across it by
//! the role's automaton), so `s`'s domain and range would not reach the ends of the chain.
//! Where the first role of a chain of `s` is not below `s`, each domain `D` becomes the general
//! axiom `Top <= D or all(s, Bottom)`, which holds of every node and so of the chain's ends.
//! A range `R` of `s` is a domain of the inverse of `s`, whose chains are those of `s` turned
//! round, so it comes out as `Top <= R or all(inverse(s), Bottom)`. Pellet leaves these off and
//! misses the entailment; HermiT finds it.

use std::collections::BTreeSet;

use super::rbox::RoleBox;
use crate::terms::{TermId, Terms};

/// The general axioms `(sub, sup)` that give the domains and ranges of the roles of `roles`
/// to the ends of chains.
pub(super) fn axioms(terms: &mut Terms, roles: &RoleBox) -> Vec<(TermId, TermId)> {
    let mut found = BTreeSet::new();
    for s in roles.role_exprs() {
        let first_outside = roles
            .sub_role_chains(s)
            .iter()
            .any(|c| c.first().is_some_and(|&r| !roles.is_sub_role_of(r, s)));
        if first_outside {
            for &domain in roles.domains(s) {
                let none = terms.all(s, terms.bottom());
                found.insert((terms.top(), terms.or([domain, none])));
            }
        }
    }
    found.into_iter().collect()
}

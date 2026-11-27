//! Domains and ranges for the edges a role chain implies (TASK-169).
//!
//! The tableau applies the domain and range of a role to an edge it builds. A chain `a o b <= s`
//! gives `s` an edge that is never built (a universal restriction over `s` reaches across it by
//! the role's automaton), so `s`'s domain and range would not reach the ends of the chain.
//! Where the first role of a chain of `s` is not below `s` (or the last, for the range), these
//! become general axioms, which hold of every node and so of the chain's ends:
//! `Top <= D or all(s, Bottom)` for a domain `D` and `Top <= all(s, R)` for a range `R`. Pellet
//! leaves the restrictions off and misses the entailment; HermiT finds it.

use std::collections::BTreeSet;

use super::rbox::RoleBox;
use crate::terms::{RoleExpr, RoleId, TermId, Terms};

/// The general axioms `(sub, sup)` that give the domains and ranges of the roles of `roles`
/// to the ends of chains.
pub(super) fn axioms(terms: &mut Terms, roles: &RoleBox) -> Vec<(TermId, TermId)> {
    let mut found = BTreeSet::new();
    for id in 0..roles.role_count() as u32 {
        for s in [RoleExpr::Named(RoleId(id)), RoleExpr::Inverse(RoleId(id))] {
            let chains = roles.sub_role_chains(s);
            let first_outside = chains
                .iter()
                .any(|c| c.first().is_some_and(|&r| !roles.is_sub_role_of(r, s)));
            let last_outside = chains
                .iter()
                .any(|c| c.last().is_some_and(|&r| !roles.is_sub_role_of(r, s)));
            if first_outside {
                for &domain in roles.domains(s) {
                    let none = terms.all(s, terms.bottom());
                    found.insert((terms.top(), terms.or([domain, none])));
                }
            }
            if last_outside {
                for &range in roles.ranges(s) {
                    found.insert((terms.top(), terms.all(s, range)));
                }
            }
        }
    }
    found.into_iter().collect()
}

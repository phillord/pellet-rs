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
//!
//! An axiom is left out when no chain behind it can be walked (TASK-308): some part of every one
//! can never label an edge. An edge starts with a restriction, a role assertion, a rule head (if
//! there are individuals), a reflexive role or `owl:topObjectProperty`. It is also an edge of
//! every role above its own and (turned round) of the inverses, and a chain whose parts all label
//! edges implies more. A query that restricts a role left without edges has the knowledge base
//! prepared again with every axiom ([`KnowledgeBase::prepare_for_query`]).

use std::collections::BTreeSet;

use horned_owl::model::ForIRI;

use super::rbox::RoleBox;
use super::KnowledgeBase;
use crate::kb::abox::Assertion;
use crate::rules::Atom;
use crate::terms::{RoleExpr, RoleId, TermId};

/// The axioms for the ends of chains.
#[derive(Default)]
pub(super) struct Implied {
    /// The general axioms `(sub, sup)`.
    pub(super) axioms: Vec<(TermId, TermId)>,
    /// The roles that label no edge, if an axiom was left out for it: a restriction over one
    /// can call for the axiom.
    pub(super) dormant: BTreeSet<RoleId>,
}

impl<A: ForIRI> KnowledgeBase<A> {
    /// The general axioms that give the domains and ranges of the roles of `roles` to the ends
    /// of chains.
    pub(super) fn chain_implied_axioms(&mut self, roles: &RoleBox) -> Implied {
        let live = self
            .narrow_chain_implied
            .then(|| walkable(roles, self.edge_sources(roles)));
        let walks = |r: &RoleExpr| live.as_ref().is_none_or(|live| live.contains(r));
        let mut found = BTreeSet::new();
        let mut left_out = false;
        for s in roles.role_exprs() {
            if roles.domains(s).is_empty() {
                continue;
            }
            let mut first_outside = roles
                .sub_role_chains(s)
                .iter()
                .filter(|c| c.first().is_some_and(|&r| !roles.is_sub_role_of(r, s)))
                .peekable();
            if first_outside.peek().is_none() {
                continue;
            }
            if !first_outside.any(|c| c.iter().all(walks)) {
                left_out = true;
                continue;
            }
            for &domain in roles.domains(s) {
                let none = self.terms.all(s, self.terms.bottom());
                found.insert((self.terms.top(), self.terms.or([domain, none])));
            }
        }
        let dormant = match left_out {
            true => roles
                .role_exprs()
                .filter(|r| !walks(r))
                .map(|r| r.role())
                .collect(),
            false => BTreeSet::new(),
        };
        Implied {
            axioms: found.into_iter().collect(),
            dormant,
        }
    }

    /// The roles an edge can start with.
    fn edge_sources(&self, roles: &RoleBox) -> Vec<RoleExpr> {
        let mut sources: Vec<RoleExpr> = self.terms.restriction_roles().collect();
        sources.extend(self.abox.iter().filter_map(|a| match a {
            Assertion::Role { role, .. } => Some(*role),
            _ => None,
        }));
        // Only the head of a rule adds an edge, and with no individual a rule has no instance.
        if self.individual_count() > 0 {
            let heads = self.rules.usable().iter().flat_map(|r| &r.head);
            sources.extend(heads.filter_map(|a| match a {
                Atom::Role { role, .. } => Some(*role),
                _ => None,
            }));
        }
        let reflexive = roles.entailed_reflexive_roles().iter();
        sources.extend(reflexive.map(|&r| RoleExpr::Named(r)));
        sources.extend(roles.role_exprs().filter(|&r| roles.is_top(r)));
        sources
    }
}

/// The roles that can label an edge when edges start with `sources`.
fn walkable(roles: &RoleBox, mut sources: Vec<RoleExpr>) -> BTreeSet<RoleExpr> {
    let mut live = BTreeSet::new();
    while !sources.is_empty() {
        for r in sources.drain(..) {
            for &s in roles.super_roles(r).iter().chain([&r]) {
                live.extend([s, s.inverse()]);
            }
        }
        sources.extend(roles.role_exprs().filter(|s| {
            let mut chains = roles.sub_role_chains(*s).iter();
            !live.contains(s) && chains.any(|c| c.iter().all(|r| live.contains(r)))
        }));
    }
    live
}

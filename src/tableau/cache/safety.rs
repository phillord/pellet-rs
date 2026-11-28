//! When may a cached answer for a node's concept be used for a node of the completion graph
//! (Pellet `CacheSafety`, `CacheSafetyAlwaysSafe`, `CacheSafetyNeverSafe`, `CacheSafetyDynamic`,
//! `CacheSafetyFactory`)?
//!
//! Without inverse roles a node's subtree cannot affect anything outside it, so the answer for
//! its concept holds. With them a successor can send concepts up to its parent, so the cached
//! model of the node is checked against the edge to the parent first.

use std::collections::BTreeSet;

use crate::expressivity::Expressivity;
use crate::kb::rbox::RoleBox;
use crate::tableau::cache::merge::first_roles;
use crate::tableau::cache::{CachedNode, ConceptCache, Model};
use crate::tableau::graph::{Graph, NodeId};
use crate::terms::{RoleExpr, RoleId, Term, TermId, Terms};

/// The safety check for a satisfiability test.
#[derive(Clone, Debug)]
pub enum Safety {
    /// No inverse roles and no nominals.
    Always,
    /// Nominals (never used: the caches are off then).
    Never,
    /// Inverse roles, no nominals: check each use.
    Dynamic(Dynamic),
}

/// `CacheSafetyDynamic`: what it knows of the roles with an inverse.
#[derive(Clone, Debug)]
pub struct Dynamic {
    anon_inverses: BTreeSet<RoleId>,
    /// Roles that some role with an anonymous inverse and complex sub-roles can be built from
    /// (the alphabet of its automaton). Empty without complex sub-roles.
    chain_alphabet: BTreeSet<RoleExpr>,
}

impl Safety {
    /// `CacheSafetyFactory.createCacheSafety`.
    pub fn new(expressivity: &Expressivity, roles: &RoleBox) -> Safety {
        if expressivity.has_nominal() {
            Safety::Never
        } else if expressivity.inverse || roles.chain_inverses().next().is_some() {
            Safety::Dynamic(Dynamic::new(expressivity, roles))
        } else {
            Safety::Always
        }
    }

    /// Whether the cached answer for the concept `key` of node `x` of `graph` can be used for `x`
    /// (Pellet `isSafe(c, ind)`).
    pub fn is_safe(
        &self,
        cache: &ConceptCache,
        terms: &Terms,
        roles: &RoleBox,
        graph: &Graph,
        x: NodeId,
        key: &[TermId],
    ) -> bool {
        match self {
            Safety::Always => true,
            Safety::Never => false,
            Safety::Dynamic(d) => d.is_safe(cache, terms, roles, graph, x, key),
        }
    }
}

impl Dynamic {
    fn new(expressivity: &Expressivity, roles: &RoleBox) -> Dynamic {
        // An inverse in a chain is no inverse of the expressivity, but it is one here.
        let mut anon_inverses = expressivity.anon_inverses.clone();
        anon_inverses.extend(roles.chain_inverses());
        let mut chain_alphabet = BTreeSet::new();
        if expressivity.complex_sub_roles {
            for &p in &anon_inverses {
                let p = RoleExpr::Named(p);
                if roles.has_complex_sub_role(p) {
                    alphabet(roles, p, &mut chain_alphabet);
                }
            }
        }
        Dynamic {
            anon_inverses,
            chain_alphabet,
        }
    }

    fn is_safe(
        &self,
        cache: &ConceptCache,
        terms: &Terms,
        roles: &RoleBox,
        graph: &Graph,
        x: NodeId,
        key: &[TermId],
    ) -> bool {
        let Some((role, parent)) = parent_edge(graph, roles, x) else {
            return false;
        };
        if !parent_is_safe(terms, roles, graph, role, parent) {
            return false;
        }
        let nodes = cached_nodes(cache, key);
        if nodes.is_empty() {
            return false;
        }
        if self.interacts_with_inverses(roles, role) {
            for node in nodes {
                match node {
                    CachedNode::Bottom => return true,
                    CachedNode::Model(m) => {
                        if !model_is_safe(terms, roles, graph, parent, role.inverse(), m) {
                            return false;
                        }
                    }
                    _ => return false,
                }
            }
        }
        true
    }

    /// `interactsWithInverses`: `role` or a super-role of it is an anonymous inverse or has one,
    /// or an anonymous inverse is built from chains that use `role`.
    fn interacts_with_inverses(&self, roles: &RoleBox, role: RoleExpr) -> bool {
        roles
            .super_roles(role)
            .iter()
            .any(|&sup| self.has_anon_inverse(roles, sup))
            || self.chain_alphabet.contains(&role)
    }

    fn has_anon_inverse(&self, roles: &RoleBox, role: RoleExpr) -> bool {
        !roles.is_top(role)
            && match role {
                RoleExpr::Inverse(_) => true,
                RoleExpr::Named(p) => self.anon_inverses.contains(&p),
            }
    }
}

/// The roles `role` stands for in a chain: its sub-roles, and, for each chain below it, the
/// roles of the chain and what they stand for (the alphabet of `Role.getFSM`).
fn alphabet(roles: &RoleBox, role: RoleExpr, found: &mut BTreeSet<RoleExpr>) {
    if !found.insert(role) {
        return;
    }
    for &sub in roles.sub_roles(role) {
        alphabet(roles, sub, found);
    }
    for chain in roles.sub_role_chains(role) {
        for &r in chain {
            alphabet(roles, r, found);
        }
    }
}

/// The edge from the parent of `x` to it with the most specific role, and the parent
/// (`getParentEdge`).
fn parent_edge(graph: &Graph, roles: &RoleBox, x: NodeId) -> Option<(RoleExpr, NodeId)> {
    let parent = graph.node(x).parent()?;
    let mut found: Option<RoleExpr> = None;
    for &e in graph.node(x).in_edges() {
        let e = graph.edge(e);
        if e.from == parent && found.is_none_or(|r| roles.is_sub_role_of(e.role, r)) {
            found = Some(e.role);
        }
    }
    found.map(|r| (r, parent))
}

/// `isParentSafe`: the new edge cannot make the parent break a functionality or a maximum.
fn parent_is_safe(
    terms: &Terms,
    roles: &RoleBox,
    graph: &Graph,
    role: RoleExpr,
    parent: NodeId,
) -> bool {
    if roles.is_functional(role) && graph.r_neighbors(roles, parent, role).len() > 1 {
        return false;
    }
    graph
        .node(parent)
        .label()
        .bucket(crate::tableau::label::Bucket::Max)
        .iter()
        .all(|&max| match terms.get(max) {
            Term::Max(_, max_role, _) => !roles.is_sub_role_of(role, *max_role),
            _ => true,
        })
}

/// `getCachedNodes`: the cached node of the concept, or those of its conjuncts when each has
/// one (just the bottom node if one conjunct is unsatisfiable); none if some are unknown.
fn cached_nodes<'a>(cache: &'a ConceptCache, key: &[TermId]) -> Vec<&'a CachedNode> {
    if let Some(node) = cache.get(key) {
        return vec![node];
    }
    if key.len() < 2 {
        return Vec::new();
    }
    let mut nodes = Vec::with_capacity(key.len());
    for &d in key.iter() {
        match cache.get(&[d]) {
            None => return Vec::new(),
            Some(node) if node.is_bottom() => return vec![node],
            Some(node) => nodes.push(node),
        }
    }
    nodes
}

/// `isSafe(kb, parent, role, node)`: the cached model of a child that the parent reaches over
/// `role` (seen from the child) sends nothing up that the parent does not allow.
fn model_is_safe(
    terms: &Terms,
    roles: &RoleBox,
    graph: &Graph,
    parent: NodeId,
    role: RoleExpr,
    node: &Model,
) -> bool {
    if roles.is_functional(role) && has_r_neighbor_edge(roles, node, role) {
        return false;
    }
    node.types.keys().all(|c| match terms.get(c) {
        Term::All(s, filler) => all_values_is_safe(roles, graph, parent, role, *s, *filler),
        Term::AllChain(chain, filler) => {
            all_values_is_safe(roles, graph, parent, role, chain[0], *filler)
        }
        Term::Max(_, max_role, _) => !roles.is_sub_role_of(role, *max_role),
        _ => true,
    })
}

/// A role-neighbour of the cached model over `role` (`getRNeighbors(node, role)` not empty).
fn has_r_neighbor_edge(roles: &RoleBox, node: &Model, role: RoleExpr) -> bool {
    node.out_edges
        .iter()
        .any(|e| roles.is_sub_role_of(e.role, role))
        || node
            .in_edges
            .iter()
            .any(|e| roles.is_sub_role_of(e.role, role.inverse()))
}

/// `isAllValuesSafe`: `all(s, filler)` in the child would put `filler` on the parent, and over a
/// transitive sub-role of `s` that the parent is reached by also `all(t, filler)`, which goes on to
/// the parent's other neighbours, the child among them (`gold-standard/sat-repros/cache-transitive-all-up.ofn`;
/// Pellet checks the filler only).
fn all_values_is_safe(
    roles: &RoleBox,
    graph: &Graph,
    parent: NodeId,
    role: RoleExpr,
    s: RoleExpr,
    filler: crate::terms::TermId,
) -> bool {
    if roles.has_complex_sub_role(s) {
        !first_roles(roles, s)
            .into_iter()
            .any(|t| roles.is_sub_role_of(role, t))
    } else {
        !(roles.is_sub_role_of(role, s)
            && (!graph.node(parent).has_type(filler)
                || roles
                    .transitive_sub_roles(s)
                    .any(|t| roles.is_sub_role_of(role, t))))
    }
}

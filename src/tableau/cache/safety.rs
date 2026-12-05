//! When may a cached answer for a node's concept be used for a node of the completion graph
//! (Pellet `CacheSafety`, `CacheSafetyAlwaysSafe`, `CacheSafetyNeverSafe`, `CacheSafetyDynamic`,
//! `CacheSafetyFactory`)?
//!
//! Without inverse roles a node's subtree cannot affect anything outside it, so the answer for
//! its concept holds. With them a successor can send concepts up to its parent, so the cached
//! model of the node is checked against the edge to the parent first.

use crate::expressivity::Expressivity;
use crate::kb::rbox::RoleBox;
use crate::tableau::cache::merge::{first_roles, is_mergable, Env};
use crate::tableau::cache::{CachedNode, ConceptCache, Model};
use crate::tableau::graph::{Graph, NodeId};
use crate::taxonomy::Bool;
use crate::terms::{RoleExpr, Term, TermId, Terms};

/// The safety check for a satisfiability test.
#[derive(Clone, Debug)]
pub enum Safety {
    /// No inverse roles and no nominals.
    Always,
    /// Nominals (never used: the caches are off then).
    Never,
    /// Inverse roles, no nominals: check each use.
    Dynamic,
}

impl Safety {
    /// `CacheSafetyFactory.createCacheSafety`.
    pub fn new(expressivity: &Expressivity, roles: &RoleBox) -> Safety {
        if expressivity.has_nominal() {
            Safety::Never
        } else if expressivity.edges_go_up(roles) {
            Safety::Dynamic
        } else {
            Safety::Always
        }
    }

    /// Whether the concept a node was expanded with may be cached as satisfiable once the test
    /// succeeds. Not with inverse roles: the node's subtree may have used the node's parent (an
    /// inverse existential met by it, a universal sent down to it), so the concept alone, with no
    /// parent, need not be satisfiable. Pellet records it and answers some subsumptions wrongly
    /// (`gold-standard/sat-repros/cache-subsumption-differs-shiq.ofn`, TASK-174).
    pub fn records_node_concepts(&self) -> bool {
        !matches!(self, Safety::Dynamic)
    }

    /// Whether the cached answer for the concept `key` of node `x` of `graph` can be used for `x`
    /// (Pellet `isSafe(c, ind)`).
    pub fn is_safe(
        &self,
        cache: &ConceptCache,
        env: Env<'_>,
        graph: &Graph,
        x: NodeId,
        key: &[TermId],
    ) -> bool {
        match self {
            Safety::Always => true,
            Safety::Never => false,
            Safety::Dynamic => is_safe_with_inverses(cache, env, graph, x, key),
        }
    }
}

/// `CacheSafetyDynamic.isSafe`: the cached model of `key` is checked against the edges to the
/// parent of `x`, whatever their roles. Pellet skips the check unless the edge role or a
/// super-role is the inverse of a role that is used with an inverse; but a sub-role of the edge
/// role used with an inverse reaches the parent as well (`r0 <= r2 <= r1`, `r1` inverse
/// functional: the child's `r0`-inverse neighbour and its parent are both `r1`-neighbours and
/// must be one), so the check is made for every edge
/// (`gold-standard/sat-repros/cache-subsumption-differs-shiq.ofn`, TASK-174). A concept with no
/// model to look at ([`cached_nodes`]) is no use here, as nothing says what the node sends up.
fn is_safe_with_inverses(
    cache: &ConceptCache,
    env: Env<'_>,
    graph: &Graph,
    x: NodeId,
    key: &[TermId],
) -> bool {
    let Env { terms, roles, .. } = env;
    let Some(parent) = cacheable_parent(graph, x) else {
        return false;
    };
    // Merged successors leave the parent more than one role to the node, in either direction;
    // each of them is a way up (Pellet checks the most specific edge from the parent only,
    // `gold-standard/sat-repros/cache-edges-both-roles-of-the-parent.ofn`, TASK-266).
    let up = || graph.roles_from_parent(x, parent);
    if !up().all(|role| parent_is_safe(terms, roles, graph, role, parent)) {
        return false;
    }
    let nodes = cached_nodes(cache, env, key);
    if nodes.is_empty() {
        return false;
    }
    for node in nodes {
        match node {
            CachedNode::Bottom => return true,
            CachedNode::Model(m) => {
                if !up().all(|role| model_is_safe(terms, roles, graph, parent, role.inverse(), m)) {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

/// The parent of `x`, if it has an edge to `x`: a node that only has edges to its parent is
/// expanded whatever the cache says (`getParentEdge`).
fn cacheable_parent(graph: &Graph, x: NodeId) -> Option<NodeId> {
    let parent = graph.node(x).parent()?;
    graph
        .node(x)
        .in_edges()
        .iter()
        .any(|&e| graph.edge(e).from == parent)
        .then_some(parent)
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

/// The cached nodes that say what a node with the concept `key` sends up (Pellet
/// `getCachedNodes`): the concept's own. A conjunction answered by merging the models of its two
/// conjuncts has no model of its own, and then they are those two: the merged root has the types
/// and edges of both, and each check on it is a check on one of them. They must still merge, as
/// the entry may be older than the models. (Pellet rejects such an entry.) None if unknown.
pub(super) fn cached_nodes<'a>(
    cache: &'a ConceptCache,
    env: Env<'_>,
    key: &[TermId],
) -> Vec<&'a CachedNode> {
    match (cache.get(key), key) {
        (Some(CachedNode::Satisfiable), &[c, d]) => match (cache.get(&[c]), cache.get(&[d])) {
            (Some(c), Some(d)) if is_mergable(env, c, d) == Bool::True => vec![c, d],
            _ => Vec::new(),
        },
        (node, _) => node.into_iter().collect(),
    }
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
    // The model's root may not have a neighbour that the parent would have to be too, over
    // `role` or over a functional super-role of it (`r1 <= r2`, `r2` inverse functional: a model
    // with an `r2` neighbour already has its one, which cannot also be the parent,
    // `gold-standard/sat-repros/cache-functional-super-role.ofn`, TASK-253).
    if roles
        .functional_supers(role)
        .iter()
        .any(|&f| has_r_neighbor_edge(roles, node, f))
    {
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

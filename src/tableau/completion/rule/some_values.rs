//! `SomeValuesRule`: the existential restriction `some(r, C)` at a node needs an `r`-neighbour
//! with `C`, so create one unless a suitable one exists.
//!
//! The tree successors are the only nodes it creates here. With `max(1, r)` at the node, or a
//! functional `r`, an existing neighbour is reused rather than a second one created and merged
//! later; for a functional role that includes a neighbour over a functional super-role. With a
//! nominal as the filler the neighbour is the node of the individual. Over a data role the
//! neighbour is a literal node, the one of the value for a data value (see `completion::data`).

use crate::tableau::completion::strategy::Completion;
use crate::tableau::depset::DepSet;
use crate::tableau::graph::{EdgeId, NodeId};
use crate::tableau::label::Bucket;
use crate::terms::{RoleExpr, Term, TermId};

pub fn apply(c: &mut Completion<'_>, x: NodeId) {
    super::apply_new(
        c,
        x,
        Bucket::Some,
        |c| c.is_closed() || !c.graph().node(x).is_live(),
        |c, concept| apply_one(c, x, concept),
    );
}

fn apply_one(c: &mut Completion<'_>, x: NodeId, sv: TermId) {
    let Term::Some(role, filler) = *c.terms().get(sv) else {
        unreachable!("the some bucket holds existential restrictions")
    };
    let ds = c.graph().node(x).dependency(sv);
    // A neighbour of a blockable node always counts; for a nominal it must not be blocked
    // (the safety condition of the SHOIQ algorithm).
    let safe = c.graph().node(x).is_blockable();
    let graph = c.graph();
    let found = graph.r_neighbors(c.roles(), x, role).into_iter().any(|y| {
        graph.node(y).has_type(filler)
            && (safe || graph.node(y).is_literal() || !c.blocking().is_blocked(graph, y))
    });
    if found {
        return;
    }
    let mut ds = ds;
    let data = c.roles().is_data(role);
    // `some(r, value)` over a data role: the literal of the value.
    if data && matches!(c.terms().get(filler), Term::DataValue(_)) {
        if let Some(y) = c.valued_literal(filler, x) {
            c.add_edge(x, role, y, ds);
        }
        return;
    }
    // `some(r, {o})`: the neighbour is the node of `o` itself, not a new one.
    if let Term::Nominal(individual) = *c.terms().get(filler) {
        let y = c.individual_node(individual, filler);
        let (y, merge_ds) = c.merge_representative(y);
        c.add_edge(x, role, y, ds.union(&merge_ds));
        return;
    }
    let mut reused = None;
    if let Some(max_ds) = c.graph().node(x).at_most_one(c.terms(), c.roles(), role) {
        ds = ds.union(&max_ds);
        // At most one neighbour: whatever there is must be the one.
        if let Some(e) = live_neighbor_edges(c, x, role).last() {
            let edge = c.graph().edge(e);
            let why = c.graph().neighbor_edge_why(c.roles(), x, e, role);
            let (y, ds) = (
                edge.neighbor(x).expect("incident edge"),
                ds.union(&edge.ds).union(&why),
            );
            c.add_type(y, filler, ds);
            return;
        }
        reused = reuse_over_functional_supers(c, x, role, &ds);
        // The merges in it can merge `x` away.
        if c.is_closed() || !c.graph().node(x).is_live() {
            return;
        }
    }
    let (y, ds) = match reused {
        Some((y, edge_ds)) => (y, ds.union(&edge_ds)),
        None if data => (c.add_fresh_literal(ds.clone()), ds),
        None => (c.add_fresh_individual(x, ds.clone()), ds),
    };
    c.add_type(y, filler, ds.clone());
    // A self restriction in the filler merges at once, which can take away `x` (the restriction
    // goes with it) or a reused `y` (Pellet adds the edge to the pruned node, where no rule sees
    // it).
    if !c.graph().node(x).is_live() {
        return;
    }
    let (y, merge_ds) = c.merge_representative(y);
    let ds = ds.union(&merge_ds);
    // The edge to the concept root, which a reused neighbour can be, goes from the root, so that
    // the tree keeps its direction (no edge from a node to its parent).
    if c.graph().node(x).is_blockable() && c.graph().node(y).is_concept_root() {
        c.add_edge(y, role.inverse(), x, ds);
    } else {
        c.add_edge(x, role, y, ds);
    }
}

/// The edges to the `role`-neighbours of `x` that are not pruned. A pruned node stays in the
/// graph and an edge from a live node can still lead to it (a node with two parents, one of them
/// pruned); it is out of the model and cannot be given a type (TASK-253).
fn live_neighbor_edges<'a>(
    c: &'a Completion<'_>,
    x: NodeId,
    role: RoleExpr,
) -> impl Iterator<Item = EdgeId> + 'a {
    let graph = c.graph();
    graph
        .r_neighbor_edges(c.roles(), x, role)
        .filter(move |&e| {
            !graph
                .node(graph.edge(e).neighbor(x).expect("incident edge"))
                .is_pruned()
        })
}

/// A functional `role` with no `role`-neighbour yet but a neighbour over a functional super-role
/// `f`: that neighbour is the one, so it is reused (several, over different super-roles, are
/// merged). Returns it and the dependency set of the edge that led to it (inline in Pellet's
/// `SomeValuesRule`). Pellet merges into the first node
/// even once it was merged away; here it is followed to the node that stands for it.
fn reuse_over_functional_supers(
    c: &mut Completion<'_>,
    x: NodeId,
    role: RoleExpr,
    ds: &DepSet,
) -> Option<(NodeId, DepSet)> {
    let mut first: Option<(NodeId, DepSet)> = None;
    for &f in c.roles().functional_supers(role) {
        let Some(e) = live_neighbor_edges(c, x, f).next() else {
            continue;
        };
        let edge = c.graph().edge(e);
        // The neighbour over `f` is the one, since `role` is below `f` and `f` is functional.
        let edge_ds = edge
            .ds
            .union(&c.graph().neighbor_edge_why(c.roles(), x, e, f))
            .union(&c.roles().why_sub(role, f))
            .union(&c.roles().why_functional(f));
        let other = edge.neighbor(x).expect("incident edge");
        match &first {
            None => first = Some((other, edge_ds)),
            Some((y, first_ds)) => {
                // The first may have been merged away by an earlier merge.
                let merged = c.graph().merge_dependency(*y, true);
                let y = c.graph().same(*y);
                c.merge_to(y, other, ds.union(first_ds).union(&edge_ds).union(&merged));
            }
        }
    }
    first.map(|(y, edge_ds)| {
        let merged = c.graph().merge_dependency(y, true);
        (c.graph().same(y), edge_ds.union(&merged))
    })
}

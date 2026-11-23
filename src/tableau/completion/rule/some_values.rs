//! `SomeValuesRule`: the existential restriction `some(r, C)` at a node needs an `r`-neighbour
//! with `C`, so create one unless a suitable one exists.
//!
//! The tree successors are the only nodes it creates here. With `max(1, r)` at the node an
//! existing neighbour is reused rather than a second one created and merged later. Not covered:
//! functional roles (which also merge the neighbours over their super-roles; the flag is not in
//! the role box yet, TASK-126), nominal fillers (TASK-19), datatype roles and the top object property.

use crate::tableau::completion::strategy::Completion;
use crate::tableau::graph::NodeId;
use crate::tableau::label::Bucket;
use crate::terms::{Term, TermId};

pub fn apply(c: &mut Completion<'_>, x: NodeId) {
    if !c.graph().node(x).can_apply(Bucket::Some) {
        return;
    }
    let size = c.graph().node(x).label().bucket(Bucket::Some).len();
    for j in c.graph().node(x).apply_next(Bucket::Some)..size {
        let sv = c.graph().node(x).label().bucket(Bucket::Some)[j];
        apply_one(c, x, sv);
        if c.is_closed() || c.graph().node(x).is_pruned() {
            return;
        }
    }
    c.graph_mut().set_apply_next(x, Bucket::Some, size);
}

fn apply_one(c: &mut Completion<'_>, x: NodeId, sv: TermId) {
    let Term::Some(role, filler) = *c.terms().get(sv) else {
        unreachable!("the some bucket holds existential restrictions")
    };
    let ds = c
        .graph()
        .node(x)
        .depends(sv)
        .expect("a bucket concept has a set")
        .clone();
    // A neighbour of a blockable node always counts; for a nominal it must not be blocked
    // (the safety condition of the SHOIQ algorithm).
    let safe = c.graph().node(x).is_blockable();
    let graph = c.graph();
    let found = graph
        .r_neighbors(c.roles(), x, role)
        .into_iter()
        .any(|y| graph.node(y).has_type(filler) && (safe || !c.blocking().is_blocked(graph, y)));
    if found {
        return;
    }
    let mut ds = ds;
    if let Some(max_ds) = c.graph().node(x).has_max1(c.terms(), c.roles(), role) {
        ds = ds.union(max_ds);
        // At most one neighbour: whatever there is must be the one.
        if let Some(e) = c.graph().r_neighbor_edges(c.roles(), x, role).last() {
            let edge = c.graph().edge(e);
            let (y, ds) = (edge.neighbor(x).expect("incident edge"), ds.union(&edge.ds));
            c.add_type(y, filler, ds);
            return;
        }
    }
    let y = c.add_fresh_individual(x, ds.clone());
    c.add_type(y, filler, ds.clone());
    c.add_edge(x, role, y, ds);
}

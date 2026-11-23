//! `MinRule`: `min(n, r, C)` at a node needs `n` pairwise different `r`-neighbours with `C`, so
//! create the missing ones unless that many exist.

use crate::tableau::completion::strategy::Completion;
use crate::tableau::graph::NodeId;
use crate::tableau::label::Bucket;
use crate::terms::{Term, TermId};

pub fn apply(c: &mut Completion<'_>, x: NodeId) {
    if !c.graph().node(x).can_apply(Bucket::Min) {
        return;
    }
    let size = c.graph().node(x).label().bucket(Bucket::Min).len();
    for j in c.graph().node(x).apply_next(Bucket::Min)..size {
        let mc = c.graph().node(x).label().bucket(Bucket::Min)[j];
        apply_one(c, x, mc);
        if c.is_closed() {
            return;
        }
    }
    c.graph_mut().set_apply_next(x, Bucket::Min, size);
}

fn apply_one(c: &mut Completion<'_>, x: NodeId, mc: TermId) {
    let Term::Min(n, role, filler) = *c.terms().get(mc) else {
        unreachable!("the min bucket holds minimum restrictions")
    };
    if c.graph()
        .has_distinct_r_neighbors_for_min(c.roles(), x, role, n, filler, false)
    {
        return;
    }
    let ds = c
        .graph()
        .node(x)
        .depends(mc)
        .expect("a bucket concept has a set")
        .clone();
    let mut created: Vec<NodeId> = Vec::new();
    for _ in 0..n {
        let y = c.add_fresh_individual(x, ds.clone());
        c.add_edge(x, role, y, ds.clone());
        // A functional role merges the new node into the neighbour it already has.
        let (succ, ds) = if c.graph().node(y).is_pruned() {
            let merge_ds = c.graph().merge_dependency(y, true);
            (c.graph().same(y), ds.union(&merge_ds))
        } else {
            (y, ds.clone())
        };
        c.add_type(succ, filler, ds.clone());
        for &other in &created {
            c.graph_mut().set_different(succ, other, ds.clone());
        }
        created.push(y);
    }
}

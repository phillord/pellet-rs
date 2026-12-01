//! `MinRule`: `min(n, r, C)` at a node needs `n` pairwise different `r`-neighbours with `C`, so
//! create the missing ones unless that many exist.

use crate::tableau::completion::strategy::Completion;
use crate::tableau::graph::NodeId;
use crate::tableau::label::Bucket;
use crate::terms::{Term, TermId, HUGE_MINIMUM};

pub fn apply(c: &mut Completion<'_>, x: NodeId) {
    super::apply_new(
        c,
        x,
        Bucket::Min,
        |c| c.is_closed() || !c.graph().node(x).is_live(),
        |c, concept| apply_one(c, x, concept),
    );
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
    let ds = c.graph().node(x).dependency(mc);
    if n > HUGE_MINIMUM {
        c.refuse(
            x,
            ds,
            format!("a minimum restriction of {n} is too large to build"),
        );
        return;
    }
    let mut created: Vec<NodeId> = Vec::new();
    for _ in 0..n {
        // Adding an edge can merge `x` away (a functional role elsewhere).
        if !c.graph().node(x).is_live() {
            return;
        }
        let y = if c.roles().is_data(role) {
            c.add_fresh_literal(ds.clone())
        } else {
            c.add_fresh_individual(x, ds.clone())
        };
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

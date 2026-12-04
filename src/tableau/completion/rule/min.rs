//! `MinRule`: `min(n, r, C)` at a node needs `n` pairwise different `r`-neighbours with `C`, so
//! create the missing ones unless that many exist.
//!
//! The new nodes are made different pair by pair, as Pellet does, up to [`GROUPED_MINIMUM`];
//! above it they form a difference group, which says the same in linear space.

use crate::options::Ticker;
use crate::tableau::completion::strategy::Completion;
use crate::tableau::depset::DepSet;
use crate::tableau::graph::NodeId;
use crate::tableau::label::Bucket;
use crate::terms::{Term, TermId, HUGE_MINIMUM};

/// The largest minimum whose successors get their differences pair by pair (half a million of
/// them). Pellet always does that, and runs out of a 4 GB heap between 5000 and 10000.
pub const GROUPED_MINIMUM: u32 = 1000;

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
    let found = c.graph().has_distinct_r_neighbors_for_min(
        c.roles(),
        x,
        role,
        n,
        filler,
        false,
        c.control(),
    );
    match found {
        Ok(true) => return,
        Ok(false) => {}
        Err(why) => return c.interrupt(x, why),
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
    let group = (n > GROUPED_MINIMUM).then(|| c.graph_mut().add_difference_group(ds.clone()));
    let mut created: Vec<NodeId> = Vec::new();
    // The nodes made that are not in the group.
    let mut loose: Vec<NodeId> = Vec::new();
    let mut ticker = Ticker::default();
    for _ in 0..n {
        if c.is_interrupted(x, &mut ticker) {
            return;
        }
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
        let (succ, merge_ds) = c.merge_representative(y);
        // Or it merges `x` into another node, which prunes the new node with it, unmerged: the
        // minimum is on the node `x` went into, which gets its successors there. Pellet's
        // `MinRule` adds the type regardless, and throws.
        if c.graph().node(succ).is_pruned() {
            debug_assert!(c.is_closed() || !c.graph().node(x).is_live());
            return;
        }
        let ds = ds.union(&merge_ds);
        c.add_type(succ, filler, ds.clone());
        // A node that no merge has touched can be the same as no other, so it can join the
        // group; any other is made different from each node, to find the clashes.
        let node = c.graph().node(y);
        match group {
            Some(group) if succ == y && node.is_live() && node.merged().is_empty() => {
                c.graph_mut().join_difference_group(y, group);
                set_all_different(c, succ, &loose, &ds);
            }
            _ => {
                set_all_different(c, succ, &created, &ds);
                loose.push(y);
            }
        }
        created.push(y);
    }
}

fn set_all_different(c: &mut Completion<'_>, x: NodeId, others: &[NodeId], ds: &DepSet) {
    for &other in others {
        c.graph_mut().set_different(x, other, ds.clone());
    }
}

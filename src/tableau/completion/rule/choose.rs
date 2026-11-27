//! `ChooseRule`: with `max(n, r, C)` at a node, each `r`-neighbour must decide whether it is a
//! `C`, or the merging of neighbours that the max rule counts could not tell them apart.

use crate::tableau::branch::{Branch, StatsKey};
use crate::tableau::completion::strategy::Completion;
use crate::tableau::graph::NodeId;
use crate::tableau::label::Bucket;
use crate::terms::{Term, TermId, Terms};

pub fn apply(c: &mut Completion<'_>, x: NodeId) {
    if !c.chooses() || !c.graph().node(x).can_apply(Bucket::Max) {
        return;
    }
    for mc in c.graph().node(x).label().bucket(Bucket::Max).to_vec() {
        apply_one(c, x, mc);
        if c.is_closed() || !c.graph().node(x).is_live() {
            return;
        }
    }
}

fn apply_one(c: &mut Completion<'_>, x: NodeId, mc: TermId) {
    let Term::Max(_, role, filler) = *c.terms().get(mc) else {
        unreachable!("the max bucket holds maximum restrictions")
    };
    if filler == Terms::TOP {
        return;
    }
    let not_filler = c
        .terms()
        .find_complement(filler)
        .expect("session::prepare interned the complements");
    let ds = c.graph().node(x).dependency(mc);
    let neighbors = c.graph().r_neighbors(c.roles(), x, role);
    for y in neighbors {
        // An earlier choice in this loop may have merged nodes and so pruned this neighbour.
        if !c.graph().node(y).is_live() {
            continue;
        }
        let label = c.graph().node(y).label();
        if !label.contains(filler) && !label.contains(not_filler) {
            let alternatives = vec![not_filler, filler];
            c.open_branch(|number, mark| {
                Branch::disjunction(
                    number,
                    mark,
                    y,
                    StatsKey::Choose(filler),
                    alternatives,
                    ds.clone(),
                )
            });
            if c.is_closed() || !c.graph().node(x).is_live() {
                return;
            }
        }
    }
}

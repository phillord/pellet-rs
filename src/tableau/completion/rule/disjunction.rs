//! `DisjunctionRule`: a disjunction at a node with none of its disjuncts opens a branch.

use crate::tableau::branch::{Branch, StatsKey};
use crate::tableau::completion::strategy::Completion;
use crate::tableau::graph::NodeId;
use crate::tableau::label::Bucket;
use crate::terms::{Term, TermId};

/// Apply the rule to the disjunctions at `x` not yet looked at, oldest first (Pellet's
/// `OLDEST_FIRST` sorting: the dependency set with the smallest latest branch).
pub fn apply(c: &mut Completion<'_>, x: NodeId) {
    if !c.graph().node(x).can_apply(Bucket::Or) {
        return;
    }
    let node = c.graph().node(x);
    let size = node.label().bucket(Bucket::Or).len();
    let mut disjunctions = node.label().bucket(Bucket::Or)[node.apply_next(Bucket::Or)..].to_vec();
    disjunctions.sort_by_key(|&d| node.depends(d).expect("in the label").max());
    for d in disjunctions {
        apply_one(c, x, d);
        if c.is_closed() || c.graph().node(x).is_merged() {
            return;
        }
    }
    c.graph_mut().set_apply_next(x, Bucket::Or, size);
}

fn apply_one(c: &mut Completion<'_>, x: NodeId, disjunction: TermId) {
    let Term::Or(disjuncts) = c.terms().get(disjunction) else {
        unreachable!("the or bucket holds disjunctions")
    };
    let node = c.graph().node(x);
    if disjuncts.iter().any(|&d| node.has_type(d)) {
        return;
    }
    let ds = node.depends(disjunction).expect("in the label").clone();
    let alternatives = disjuncts.to_vec();
    c.open_branch(|number, mark| {
        Branch::disjunction(
            number,
            mark,
            x,
            StatsKey::Disjunction(disjunction),
            alternatives,
            ds,
        )
    });
}

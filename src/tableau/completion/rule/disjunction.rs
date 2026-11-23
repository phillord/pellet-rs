//! `DisjunctionRule`: a disjunction at a node with none of its disjuncts opens a branch.

use crate::tableau::branch::Branch;
use crate::tableau::completion::strategy::Completion;
use crate::tableau::graph::{NodeId, Restore};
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
    let number = c.branches().len() as u32 + 1;
    let branch = Branch::disjunction(
        number,
        c.graph().mark(),
        x,
        disjunction,
        disjuncts.to_vec(),
        ds,
    );
    c.push_branch(branch);
    c.try_branch(number as usize - 1);
}

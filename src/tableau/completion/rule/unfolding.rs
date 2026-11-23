//! `UnfoldingRule`.

use crate::tableau::completion::strategy::Completion;
use crate::tableau::graph::NodeId;
use crate::tableau::label::Bucket;

/// For each atomic concept `A` (or `Top`) in the label not yet looked at, add what the TBox
/// unfolds it to, depending on `A`'s own dependency set. Unfolding can add atoms that
/// themselves unfold, so the bucket is re-read as it grows.
///
/// Pellet also joins the dependency set of the unfolding's condition (binary absorption) and
/// its explanation; neither exists until absorption (TASK-67).
pub fn apply(c: &mut Completion<'_>, node: NodeId) {
    let mut j = c.graph().node(node).apply_next(Bucket::Atom);
    while j < c.graph().node(node).label().bucket(Bucket::Atom).len() {
        let label = c.graph().node(node).label();
        let atom = label.bucket(Bucket::Atom)[j];
        let ds = label
            .depends(atom)
            .expect("a bucket concept has a set")
            .clone();
        let results: Vec<_> = c.unfolder().unfold(c.terms(), atom).collect();
        for result in results {
            c.add_type(node, result, ds.clone());
        }
        if c.is_closed() {
            return;
        }
        j += 1;
    }
    c.graph_mut().set_apply_next(node, Bucket::Atom, j);
}

//! One module per tableau rule (Pellet `tableau/completion/rule`).
//!
//! Rules are an enum, not objects holding a pointer back to the strategy
//! (architecture, section 11): [`Rule::apply`] takes the [`Completion`] to act on.

use crate::tableau::completion::strategy::Completion;
use crate::tableau::graph::NodeId;
use crate::tableau::label::Bucket;

/// The tableau rules, in the order [`Completion`] sweeps them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rule {
    Unfolding,
}

impl Rule {
    /// Apply the rule to everything new at `node`.
    pub fn apply(self, c: &mut Completion<'_>, node: NodeId) {
        match self {
            Rule::Unfolding => unfold(c, node),
        }
    }
}

/// `UnfoldingRule`: for each atomic concept `A` (or `Top`) in the label not yet looked at, add
/// what the TBox unfolds it to, depending on `A`'s own dependency set. Unfolding can add atoms
/// that themselves unfold, so the bucket is re-read as it grows.
///
/// Pellet also joins the dependency set of the unfolding's condition (binary absorption) and
/// its explanation; neither exists until absorption (TASK-67).
fn unfold(c: &mut Completion<'_>, node: NodeId) {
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

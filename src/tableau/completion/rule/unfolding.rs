//! `UnfoldingRule`.

use crate::tableau::completion::strategy::Completion;
use crate::tableau::graph::NodeId;
use crate::tableau::label::Bucket;

/// For each atomic concept `A` (or `Top`) in the label not yet looked at, add what the TBox
/// unfolds it to, depending on `A`'s own dependency set. Unfolding can add atoms that
/// themselves unfold, so the bucket is re-read as it grows.
///
/// Pellet also joins the dependency set of the unfolding's condition (binary absorption); that
/// is not ported. A tracing unfolder ([`Unfolder::is_traced`]) adds the ontology axioms behind
/// the definition (or general axiom, with what its absorption used) to the set, as Pellet's
/// explanation does.
pub fn apply(c: &mut Completion<'_>, node: NodeId) {
    let mut j = c.graph().node(node).apply_next(Bucket::Atom);
    while j < c.graph().node(node).label().bucket(Bucket::Atom).len() {
        let label = c.graph().node(node).label();
        let atom = label.bucket(Bucket::Atom)[j];
        let ds = c.graph().node(node).dependency(atom);
        if c.unfolder().is_traced() {
            for (result, why) in c.unfolder().unfold_why(c.terms(), atom) {
                c.add_type(node, result, ds.union(&why));
            }
        } else {
            let results: Vec<_> = c.unfolder().unfold(c.terms(), atom).collect();
            for result in results {
                c.add_type(node, result, ds.clone());
            }
        }
        // A type added can merge `node` away.
        if c.is_closed() || !c.graph().node(node).is_live() {
            return;
        }
        j += 1;
    }
    c.graph_mut().set_apply_next(node, Bucket::Atom, j);
}

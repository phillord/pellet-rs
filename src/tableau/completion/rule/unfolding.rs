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
    // One buffer for the whole call: most atoms unfold to nothing, and a fresh `Vec` per atom was
    // the top allocation site without caches (TASK-218).
    let mut results = Vec::new();
    let prof = crate::prof::is_on();
    let count = |c: &Completion<'_>, result| {
        if prof {
            use crate::prof::{count_type, UNFOLDED, UNFOLDED_GUARDED};
            count_type(&UNFOLDED, &UNFOLDED_GUARDED, c.terms(), result);
        }
    };
    while j < c.graph().node(node).label().bucket(Bucket::Atom).len() {
        let label = c.graph().node(node).label();
        let atom = label.bucket(Bucket::Atom)[j];
        let ds = c.graph().node(node).dependency(atom);
        // A type added can merge `node` away, which then takes no more.
        if c.unfolder().is_traced() {
            for (result, why) in c.unfolder().unfold_why(c.terms(), atom) {
                count(c, result);
                c.add_type(node, result, ds.union(&why));
                if c.is_gone(node) {
                    return;
                }
            }
        } else {
            // Less the disjunctions a lazy rule stands for (there are none when tracing).
            let lazy = c.roles().lazy_rules().replaced(atom);
            results.extend(
                c.unfolder()
                    .unfold(c.terms(), atom)
                    .filter(|t| lazy.is_none_or(|replaced| !replaced.contains(t))),
            );
            for result in results.drain(..) {
                count(c, result);
                c.add_type(node, result, ds.clone());
                if c.is_gone(node) {
                    return;
                }
            }
        }
        j += 1;
    }
    c.graph_mut().set_apply_next(node, Bucket::Atom, j);
}

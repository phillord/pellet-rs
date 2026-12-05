//! One module per tableau rule (Pellet `tableau/completion/rule`).
//!
//! Each module's `apply` takes the [`Completion`] to act on and the node, and looks only at
//! what is new there ([`Completion::expand`] runs them in Pellet's order). The all-values rule
//! is not applied per node: like Pellet it runs from [`Completion::add_type`] and
//! [`Completion::add_edge`] (see [`all_values`]).

pub mod all_values;
pub mod choose;
pub mod disjunction;
pub mod guess;
pub mod lazy;
pub mod max;
pub mod min;
pub mod nominal;
pub mod role_properties;
pub mod some_values;
pub mod swrl;
pub mod unfolding;

use crate::tableau::completion::strategy::Completion;
use crate::tableau::graph::NodeId;
use crate::tableau::label::Bucket;
use crate::terms::TermId;

/// Run `one` on the concepts of `bucket` at `x` added since the rule last ran, then move the
/// cursor past them. Stops early, leaving the cursor, once `done` says the rule cannot go on.
pub(crate) fn apply_new(
    c: &mut Completion<'_>,
    x: NodeId,
    bucket: Bucket,
    done: impl Fn(&Completion<'_>) -> bool,
    mut one: impl FnMut(&mut Completion<'_>, TermId),
) {
    if !c.graph().node(x).can_apply(bucket) {
        return;
    }
    let size = c.graph().node(x).label().bucket(bucket).len();
    for j in c.graph().node(x).apply_next(bucket)..size {
        let concept = c.graph().node(x).label().bucket(bucket)[j];
        one(c, concept);
        if done(c) {
            return;
        }
    }
    c.graph_mut().set_apply_next(x, bucket, size);
}

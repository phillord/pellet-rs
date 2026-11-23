//! One module per tableau rule (Pellet `tableau/completion/rule`).
//!
//! Rules are an enum, not objects holding a pointer back to the strategy (architecture,
//! section 11): [`Rule::apply`] takes the [`Completion`] to act on. The all-values rule is not
//! in the list: like Pellet it runs from [`Completion::add_type`] and
//! [`Completion::add_edge`] (see [`all_values`]).

use crate::tableau::completion::strategy::Completion;
use crate::tableau::graph::NodeId;

pub mod all_values;
pub mod disjunction;
pub mod some_values;
pub mod unfolding;

/// The tableau rules, in the order [`Completion`] sweeps them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rule {
    Unfolding,
    Disjunction,
    SomeValues,
}

impl Rule {
    /// Apply the rule to everything new at `node`.
    pub fn apply(self, c: &mut Completion<'_>, node: NodeId) {
        match self {
            Rule::Unfolding => unfolding::apply(c, node),
            Rule::Disjunction => disjunction::apply(c, node),
            Rule::SomeValues => some_values::apply(c, node),
        }
    }
}

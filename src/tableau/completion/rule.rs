//! One module per tableau rule (Pellet `tableau/completion/rule`).
//!
//! Rules are an enum, not objects holding a pointer back to the strategy (architecture,
//! section 11): [`Rule::apply`] takes the [`Completion`] to act on. The all-values rule is not
//! in the list: like Pellet it runs from [`Completion::add_type`] and
//! [`Completion::add_edge`] (see [`all_values`]).

use crate::tableau::completion::strategy::Completion;
use crate::tableau::graph::NodeId;
use crate::terms::Terms;

pub mod all_values;
pub mod choose;
pub mod disjunction;
pub mod max;
pub mod min;
pub mod some_values;
pub mod unfolding;

/// The tableau rules, in the order [`Completion`] sweeps them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rule {
    Choose,
    Max,
    Unfolding,
    Disjunction,
    SomeValues,
    Min,
}

impl Rule {
    /// The rules to sweep, in order (Pellet `configureTableauRules`): the choose rule only if
    /// some number restriction has a filler other than `Top`.
    pub fn configure(terms: &Terms) -> Vec<Rule> {
        let (_, qualified) = terms.number_restrictions();
        let mut rules = Vec::new();
        if qualified {
            rules.push(Rule::Choose);
        }
        rules.extend([
            Rule::Max,
            Rule::Unfolding,
            Rule::Disjunction,
            Rule::SomeValues,
            Rule::Min,
        ]);
        rules
    }

    /// Apply the rule to everything new at `node`.
    pub fn apply(self, c: &mut Completion<'_>, node: NodeId) {
        match self {
            Rule::Choose => choose::apply(c, node),
            Rule::Max => max::apply(c, node),
            Rule::Unfolding => unfolding::apply(c, node),
            Rule::Disjunction => disjunction::apply(c, node),
            Rule::SomeValues => some_values::apply(c, node),
            Rule::Min => min::apply(c, node),
        }
    }
}

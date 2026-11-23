//! One module per tableau rule (Pellet `tableau/completion/rule`).
//!
//! Each module's `apply` takes the [`Completion`] to act on and the node, and looks only at
//! what is new there ([`Completion::expand`] runs them in Pellet's order). The all-values rule
//! is not applied per node: like Pellet it runs from [`Completion::add_type`] and
//! [`Completion::add_edge`] (see [`all_values`]).

pub mod all_values;
pub mod choose;
pub mod disjunction;
pub mod max;
pub mod min;
pub mod some_values;
pub mod unfolding;

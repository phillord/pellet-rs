//! pellet-rs: a Rust port of the Pellet OWL 2 reasoner on horned-owl.
//!
//! Modules mirror the Pellet Java packages (see `docs/plan.md`, section 1).
//! Everything is generic over horned-owl's `ForIRI`.

#[cfg(feature = "alloc-profile")]
pub mod alloc_profile;
pub mod api;
pub mod datatypes;
pub mod el;
pub mod explanation;
pub mod expressivity;
pub mod fsm;
pub mod imports;
pub mod inferred;
pub mod kb;
pub mod options;
pub mod prof;
pub mod properties;
pub mod reasoner;
pub mod rules;
pub mod syntax;
pub mod tableau;
pub mod taxonomy;
pub mod tbox;
pub mod terms;

#[cfg(test)]
mod test_support;

pub use api::{
    axiom_report, classify, classify_properties, classify_properties_with, classify_with,
    expressivity, AxiomReport, ClassHierarchy, PelletReasoner, Refresh,
};
pub use explanation::{explain, explain_all, Entailment, Explanations, Justification};
pub use inferred::{AxiomGenerator, AxiomSelection};
pub use options::{Interrupt, Interruption, Options, Progress, ProgressMonitor};
pub use properties::{PropertyHierarchy, PropertyTaxonomy};
pub use reasoner::Unsupported;
pub use terms::OperandOrder;

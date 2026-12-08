//! pellet-rs: a Rust port of the Pellet OWL 2 reasoner on horned-owl.
//!
//! Modules mirror the Pellet Java packages.
//! Everything is generic over horned-owl's `ForIRI`.
//!
//! # Stable API
//!
//! Only the following is stable (semver-stable within a 0.x minor version); `docs/api.md` has the
//! same list.
//!
//! - Classification: [`classify`], [`classify_with`], [`classify_properties`],
//!   [`classify_properties_with`], [`ClassHierarchy`], [`PropertyHierarchy`], [`PropertyTaxonomy`].
//! - Incremental use: [`PelletReasoner`], [`Refresh`].
//! - Reports: [`expressivity`], [`axiom_report`], [`AxiomReport`].
//! - Explanations: [`explain`], [`explain_all`], [`Entailment`], [`Explanations`],
//!   [`Justification`].
//! - Inferred axioms: [`AxiomGenerator`], [`AxiomSelection`].
//! - Options and control: [`Options`], [`Interrupt`], [`Interruption`], [`Progress`],
//!   [`ProgressMonitor`], [`OperandOrder`].
//! - Failure: [`Error`], which tells an inconsistent ontology from unsupported input and from a
//!   run that was stopped.
//! - [`imports`] (loading with an OASIS catalog) and [`syntax`] (reading ontologies).
//! - [`VERSION`].
//!
//! Everything else is unstable and may change in any release. Modules not listed above are
//! either private or `pub` only so that this crate's binaries, tests and examples can use them,
//! and are hidden from the documentation (`kb`, `tableau`, `terms`, `reasoner`, and so on).
//!
//! ```
//! use horned_owl::io::{ofn, ParserConfiguration};
//! use horned_owl::model::{Build, RcStr};
//! use horned_owl::ontology::set::SetOntology;
//!
//! let text = "Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n\
//!             SubClassOf(:A :B) SubClassOf(:B :C) ClassAssertion(:A :a))";
//! let build = Build::<RcStr>::new();
//! let (ontology, _): (SetOntology<RcStr>, _) =
//!     ofn::reader::read(&mut text.as_bytes(), ParserConfiguration::new(Build::new())).unwrap();
//!
//! let hierarchy = pellet::classify(&ontology).unwrap();
//! let a = build.iri("http://example.org/t#A");
//! let c = build.iri("http://example.org/t#C");
//! assert!(hierarchy.subsumers(&a, false).unwrap().contains(&c));
//! let ind = build.iri("http://example.org/t#a");
//! assert!(hierarchy.types(&ind, false).unwrap().contains(&c));
//! ```

#[cfg(feature = "alloc-profile")]
#[doc(hidden)]
pub mod alloc_profile;
pub(crate) mod api;
#[doc(hidden)]
pub mod datatypes;
#[doc(hidden)]
pub mod el;
pub(crate) mod error;
pub(crate) mod explanation;
pub(crate) mod expressivity;
pub(crate) mod fsm;
pub mod imports;
pub(crate) mod inferred;
#[doc(hidden)]
pub mod kb;
#[doc(hidden)]
pub mod options;
#[doc(hidden)]
pub mod prof;
pub(crate) mod properties;
#[doc(hidden)]
pub mod reasoner;
pub(crate) mod rules;
pub mod syntax;
#[doc(hidden)]
pub mod tableau;
#[doc(hidden)]
pub mod taxonomy;
pub(crate) mod tbox;
#[doc(hidden)]
pub mod terms;

#[cfg(test)]
mod test_support;

pub use api::{
    axiom_report, classify, classify_properties, classify_properties_with, classify_with,
    expressivity, AxiomReport, ClassHierarchy, PelletReasoner, Refresh,
};
pub use error::Error;
pub use explanation::{explain, explain_all, Entailment, Explanations, Justification};
pub use inferred::{AxiomGenerator, AxiomSelection};
pub use options::{Interrupt, Interruption, Options, Progress, ProgressMonitor};
pub use properties::{PropertyHierarchy, PropertyTaxonomy};
pub use terms::OperandOrder;

/// The version of pellet-rs, as in its `Cargo.toml`.
pub const VERSION: &str = env!("CARGO_PKG_VERSION");

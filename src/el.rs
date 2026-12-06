//! Unstable, not part of the public API: it may change in any release (see the crate docs).
//!
//! EL fast path (Pellet `el`).
//!
//! Only the live branch of Pellet's `el` package is ported
//! (`SimplifiedELClassifier` and its helpers; see `docs/architecture.md`,
//! sections 1 and 2). `ELClassifier`, `Trigger` and the rule-based and
//! Jena-based variants are unused in Pellet and are not ported.

pub mod classifier;
pub mod concept;
mod conjunctions;
pub mod hierarchy;
mod idset;
pub mod role_chains;
pub mod role_restrictions;
pub mod saturation;
pub mod trace;

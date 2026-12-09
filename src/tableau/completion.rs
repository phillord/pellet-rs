//! Completion strategies and rules (Pellet `tableau/completion`).
//!
//! Pellet's completion queues (`MAINTAIN_COMPLETION_QUEUE`, `queue/*`) are off by default and
//! only serve incremental reasoning, so they are not ported. The work list is the per-node
//! rule cursor ([`crate::tableau::graph::Node::apply_next`]): a rule looks only at concepts
//! added since it last ran, and a restore resets the cursors.

pub mod caching;
pub mod data;
pub mod merge;
pub mod queue;
pub mod rule;
pub mod strategy;

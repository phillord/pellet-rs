//! Clashes (Pellet `Clash` and `ClashType`).
//!
//! A clash records the node where a contradiction was found, what kind it is and the
//! dependency set of the facts that caused it; `ds.max()` is the branch to backjump to.
//! Pellet's explanation strings and `ATerm[]` arguments are replaced by typed payloads.

use crate::tableau::depset::DepSet;
use crate::tableau::graph::NodeId;
use crate::terms::{RoleExpr, RoleId, TermId};

/// The kind of contradiction, with what Pellet keeps as arguments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClashKind {
    /// A node has a type and its complement (the positive one is given).
    Atomic(TermId),
    /// A min cardinality larger than a max cardinality.
    MinMax,
    /// A max cardinality is violated.
    MaxCard {
        role: RoleExpr,
        n: u32,
    },
    /// A functional role has more than one value.
    FuncMaxCard(RoleExpr),
    /// `max(0, r)` is violated.
    MaxZero,
    /// Two nodes are both the same and different; the other node is given.
    Nominal(NodeId),
    EmptyDatatype,
    ValueDatatype,
    MissingDatatype,
    InvalidLiteral,
    /// Two disjoint roles relate the same pair.
    DisjointProps(RoleId, RoleId),
    /// An edge labelled with the bottom role.
    BottomProp(RoleExpr),
    Unexplained,
}

/// A contradiction found at a node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Clash {
    pub node: NodeId,
    pub kind: ClashKind,
    pub ds: DepSet,
}

impl Clash {
    pub fn new(node: NodeId, kind: ClashKind, ds: DepSet) -> Self {
        Clash { node, kind, ds }
    }

    pub fn atomic(node: NodeId, ds: DepSet, positive: TermId) -> Self {
        Self::new(node, ClashKind::Atomic(positive), ds)
    }

    pub fn nominal(node: NodeId, ds: DepSet, other: NodeId) -> Self {
        Self::new(node, ClashKind::Nominal(other), ds)
    }

    pub fn bottom_property(node: NodeId, ds: DepSet, role: RoleExpr) -> Self {
        Self::new(node, ClashKind::BottomProp(role), ds)
    }

    pub fn unexplained(node: NodeId, ds: DepSet) -> Self {
        Self::new(node, ClashKind::Unexplained, ds)
    }

    /// The branch to backjump to; 0 means no branch can help.
    pub fn backjump_target(&self) -> u32 {
        self.ds.max()
    }
}

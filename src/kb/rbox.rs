//! Asserted role axioms (Pellet `RBox`; closure and FSMs come at prepare time).
//!
//! Stored as loaded, like [`crate::tbox`]. Role characteristics that EL uses
//! (transitive, reflexive) are axioms rather than flags on a role object, so
//! the loader stays a plain translation.

use crate::terms::{RoleExpr, TermId};

/// One asserted role axiom.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RoleAxiom {
    /// `sub <= sup`.
    SubRole {
        sub: RoleExpr,
        sup: RoleExpr,
    },
    /// `chain[0] o ... o chain[n-1] <= sup`, with `n >= 2`.
    SubRoleChain {
        chain: Vec<RoleExpr>,
        sup: RoleExpr,
    },
    /// A pair; `EquivalentObjectProperties(r1..rn)` is stored as `n - 1`
    /// adjacent pairs.
    EquivalentRoles(RoleExpr, RoleExpr),
    Transitive(RoleExpr),
    Reflexive(RoleExpr),
    /// Anything with a `role` successor is in `class`.
    Domain {
        role: RoleExpr,
        class: TermId,
    },
    /// Every `role` successor is in `class`.
    Range {
        role: RoleExpr,
        class: TermId,
    },
}

/// The asserted role axioms, in load order.
#[derive(Clone, Debug, Default)]
pub struct RoleAxioms {
    axioms: Vec<RoleAxiom>,
}

impl RoleAxioms {
    pub fn add(&mut self, axiom: RoleAxiom) {
        self.axioms.push(axiom);
    }

    pub fn iter(&self) -> impl Iterator<Item = &RoleAxiom> {
        self.axioms.iter()
    }

    pub fn len(&self) -> usize {
        self.axioms.len()
    }

    pub fn is_empty(&self) -> bool {
        self.axioms.is_empty()
    }
}

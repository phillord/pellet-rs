//! Asserted individual axioms (Pellet `ABox`, assertions only; the tableau's
//! node and edge graph is DL-phase work).

use crate::terms::{IndividualId, RoleExpr, TermId};

/// One asserted individual axiom.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Assertion {
    /// `individual : class`.
    Class {
        individual: IndividualId,
        class: TermId,
    },
    /// `from role to`.
    Role {
        role: RoleExpr,
        from: IndividualId,
        to: IndividualId,
    },
    /// A pair; `SameIndividual(a1..an)` is stored as `n - 1` adjacent pairs.
    Same(IndividualId, IndividualId),
    /// Pairwise different, at least two members.
    Different(Vec<IndividualId>),
}

/// The asserted individual axioms, in load order.
#[derive(Clone, Debug, Default)]
pub struct Assertions {
    assertions: Vec<Assertion>,
}

impl Assertions {
    pub fn add(&mut self, assertion: Assertion) {
        self.assertions.push(assertion);
    }

    pub fn iter(&self) -> impl Iterator<Item = &Assertion> {
        self.assertions.iter()
    }

    pub fn len(&self) -> usize {
        self.assertions.len()
    }

    pub fn is_empty(&self) -> bool {
        self.assertions.is_empty()
    }
}

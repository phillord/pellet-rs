//! Asserted class axioms (Pellet `tbox`) and, in [`unfolder`], the DL phase's unfolding
//! TBox (Pellet's `TBoxExpImpl` with `TuBox` and `TgBox`, which absorbs general axioms).
//!
//! The EL classifier reads the raw asserted axioms (architecture, section 2),
//! so this stores them as loaded, after Pellet's load-time normalisation
//! (n-ary `EquivalentClasses` becomes a chain of pairs).

use crate::terms::TermId;

pub mod tg;
pub mod tu;
pub mod unfolder;

/// One asserted class axiom over terms of the owning knowledge base.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Axiom {
    SubClassOf {
        sub: TermId,
        sup: TermId,
    },
    /// A pair; `EquivalentClasses(c1..cn)` is stored as `n - 1` adjacent pairs.
    EquivalentClasses(TermId, TermId),
    /// Pairwise disjoint, at least two members.
    DisjointClasses(Vec<TermId>),
}

/// The asserted axioms, in load order.
#[derive(Clone, Debug, Default)]
pub struct Axioms {
    axioms: Vec<Axiom>,
}

impl Axioms {
    pub fn add(&mut self, axiom: Axiom) {
        self.axioms.push(axiom);
    }

    pub fn iter(&self) -> impl Iterator<Item = &Axiom> {
        self.axioms.iter()
    }

    pub fn len(&self) -> usize {
        self.axioms.len()
    }

    pub fn is_empty(&self) -> bool {
        self.axioms.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::terms::Terms;

    #[test]
    fn keeps_load_order() {
        let t = Terms::new();
        let mut ax = Axioms::default();
        assert!(ax.is_empty());
        ax.add(Axiom::SubClassOf {
            sub: t.bottom(),
            sup: t.top(),
        });
        ax.add(Axiom::DisjointClasses(vec![t.top(), t.bottom()]));
        assert_eq!(ax.len(), 2);
        assert!(matches!(ax.iter().next(), Some(Axiom::SubClassOf { .. })));
    }
}

//! Node labels: the concepts a node has, with their dependency sets, bucketed by kind
//! (Pellet `Node.depends` and `Individual.types[]`).
//!
//! Terms are in negation normal form ([`Terms::nnf`]), so Pellet's `some(R, C)` stored as
//! `not(all(R, not C))` and `max` stored as `not(min)` are plain `Some` and `Max` terms here.
//! The bucket decides which rule looks at a concept. A conjunction is kept in the label but in
//! no bucket (its conjuncts are added separately), and so are the negated self restriction and
//! the markers of the lazy rules.

use rustc_hash::FxHashMap as HashMap;

use crate::tableau::depset::DepSet;
use crate::terms::{Term, TermId, Terms};

/// Which rule applies to a concept (Pellet `Node.ATOM` to `Node.NOM`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Bucket {
    Atom = 0,
    Or = 1,
    Some = 2,
    All = 3,
    Min = 4,
    Max = 5,
    Nom = 6,
}

impl Bucket {
    /// Number of buckets (Pellet `Node.TYPES`).
    pub const COUNT: usize = 7;

    pub const ALL: [Bucket; Bucket::COUNT] = [
        Bucket::Atom,
        Bucket::Or,
        Bucket::Some,
        Bucket::All,
        Bucket::Min,
        Bucket::Max,
        Bucket::Nom,
    ];

    /// The bucket of an NNF concept, or `None` for a conjunction, a negated self restriction or
    /// a marker.
    pub fn of(terms: &Terms, t: TermId) -> Option<Bucket> {
        match terms.get(t) {
            Term::Top
            | Term::Bottom
            | Term::Class(_)
            | Term::SelfRestriction(_)
            | Term::Datatype(_)
            | Term::RestrictedDatatype(..) => Some(Bucket::Atom),
            Term::Not(inner) => match terms.get(*inner) {
                Term::SelfRestriction(_) => None,
                _ => Some(Bucket::Atom),
            },
            // No rule goes over the markers of the lazy rules (they act as they arrive).
            Term::And(_) | Term::NeighbourIn(..) => None,
            Term::Or(_) => Some(Bucket::Or),
            Term::Some(..) => Some(Bucket::Some),
            Term::All(..) | Term::AllChain(..) => Some(Bucket::All),
            Term::Min(..) => Some(Bucket::Min),
            Term::Max(..) => Some(Bucket::Max),
            Term::Nominal(_) | Term::DataValue(_) => Some(Bucket::Nom),
        }
    }
}

/// The concepts of one node. Mutation is only through [`crate::tableau::graph::Graph`], which
/// records an undo entry for each change.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Label {
    depends: HashMap<TermId, DepSet>,
    buckets: [Vec<TermId>; Bucket::COUNT],
    /// A bloom-style summary: bit `bit(c)` is set for each concept `c` held, so a label that is
    /// not a subset of another shows up without looking at either's concepts.
    signature: u64,
    /// `signature` before each insertion, for [`Label::pop`].
    earlier_signatures: Vec<u64>,
}

impl Label {
    /// Whether the node has the concept.
    pub fn contains(&self, c: TermId) -> bool {
        self.depends.contains_key(&c)
    }

    /// The dependency set of the concept, if present.
    pub fn depends(&self, c: TermId) -> Option<&DepSet> {
        self.depends.get(&c)
    }

    /// The bloom summary of the concepts: if `a`'s signature has a bit that `b`'s lacks,
    /// `a` is not a subset of `b`.
    pub fn signature(&self) -> u64 {
        self.signature
    }

    /// All concepts, in no particular order (Pellet `getTypes`).
    pub fn types(&self) -> impl Iterator<Item = TermId> + '_ {
        self.depends.keys().copied()
    }

    /// The concepts of one bucket in insertion order (Pellet `getTypes(int)`).
    pub fn bucket(&self, b: Bucket) -> &[TermId] {
        &self.buckets[b as usize]
    }

    /// Number of concepts.
    pub fn len(&self) -> usize {
        self.depends.len()
    }

    pub fn is_empty(&self) -> bool {
        self.depends.is_empty()
    }

    pub(crate) fn insert(&mut self, c: TermId, bucket: Option<Bucket>, ds: DepSet) {
        let old = self.depends.insert(c, ds);
        debug_assert!(old.is_none(), "concept added twice");
        self.earlier_signatures.push(self.signature);
        self.signature |= 1 << (c.index().wrapping_mul(0x9E37_79B9) >> 26);
        if let Some(b) = bucket {
            self.buckets[b as usize].push(c);
        }
    }

    /// Undo of [`Label::insert`]; concepts are removed in reverse insertion order.
    pub(crate) fn pop(&mut self, c: TermId, bucket: Option<Bucket>) {
        self.depends.remove(&c);
        self.signature = self.earlier_signatures.pop().expect("a concept to undo");
        if let Some(b) = bucket {
            let last = self.buckets[b as usize].pop();
            debug_assert_eq!(last, Some(c), "label undone out of order");
        }
    }
}

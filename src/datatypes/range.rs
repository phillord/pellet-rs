//! Value spaces (Pellet `DataRange`, `RestrictedDatatype`, `DataValueEnumeration`,
//! `NegatedDataRange`, `UnionDataRange`).

use std::any::Any;
use std::collections::HashSet;
use std::fmt::Debug;
use std::sync::Arc;

use crate::datatypes::{DatatypeError, Value};
use crate::terms::DatatypeId;

/// The value space of a datatype with some facets applied (Pellet `RestrictedDatatype`).
///
/// All the ranges the reasoner intersects, unions or excludes from one another have the same
/// [`primitive`](Restricted::primitive) datatype, so an implementation may downcast `other`
/// with [`as_any`](Restricted::as_any).
pub trait Restricted: Debug + Send + Sync {
    /// The primitive datatype this range is a subset of.
    fn primitive(&self) -> DatatypeId;
    fn contains(&self, value: &Value) -> bool;
    /// Whether the questions about how many values there are can be answered. The reasoner asks
    /// of every range it makes before it asks those.
    fn check(&self) -> Result<(), DatatypeError> {
        Ok(())
    }
    /// Whether the range has at least `n` values.
    fn contains_at_least(&self, n: usize) -> bool;
    fn is_empty(&self) -> bool {
        !self.contains_at_least(1)
    }
    fn is_finite(&self) -> bool;
    fn is_enumerable(&self) -> bool;
    /// The number of values of a finite range; [`usize::MAX`] for an infinite one.
    fn size(&self) -> usize;
    /// The values of an enumerable range (possibly an infinite iterator).
    fn values(&self) -> Box<dyn Iterator<Item = Value>>;
    /// The range further restricted by a constraining facet (named by its IRI).
    fn apply_facet(&self, facet: &str, value: &Value)
        -> Result<Arc<dyn Restricted>, DatatypeError>;
    /// The values in both this range and `other`, or in this range and not in `other` when
    /// `negated`.
    fn intersect(&self, other: &dyn Restricted, negated: bool) -> Arc<dyn Restricted>;
    /// The range without the given values.
    fn exclude(&self, values: &[Value]) -> Arc<dyn Restricted>;
    /// The values in this range or in `other`.
    fn union(&self, other: &dyn Restricted) -> Arc<dyn Restricted>;
    fn as_any(&self) -> &dyn Any;
}

/// `other` as the range type `R`, for [`Restricted::intersect`] and [`Restricted::union`].
pub(super) fn same_type<R: Restricted + 'static>(other: &dyn Restricted) -> &R {
    other
        .as_any()
        .downcast_ref()
        .expect("ranges of one primitive datatype are of one Rust type")
}

/// The values excluded from the union of two ranges that each exclude some: those that neither
/// holds.
pub(super) fn union_excluded(
    (a, a_excluded): (&dyn Restricted, &HashSet<Value>),
    (b, b_excluded): (&dyn Restricted, &HashSet<Value>),
) -> HashSet<Value> {
    a_excluded
        .iter()
        .chain(b_excluded)
        .filter(|v| !a.contains(v) && !b.contains(v))
        .cloned()
        .collect()
}

/// A data range as the reasoner computes with it.
#[derive(Clone, Debug)]
pub enum Range {
    /// `rdfs:Literal`: everything. Pellet's `TRIVIALLY_SATISFIABLE`, also what an infinite
    /// range is replaced with once its emptiness is settled.
    Trivial,
    Empty,
    /// A non-empty finite set of values.
    Enumeration(Vec<Value>),
    /// The complement of a range. Never empty, never finite.
    Negated(Box<Range>),
    Restricted(Arc<dyn Restricted>),
    /// Restricted ranges of different primitive datatypes and extra values; always finite.
    Union {
        ranges: Vec<Arc<dyn Restricted>>,
        values: Vec<Value>,
    },
}

impl Range {
    /// An enumeration of the distinct values, or [`Range::Empty`] for none.
    pub fn enumeration(values: impl IntoIterator<Item = Value>) -> Range {
        let mut vs: Vec<Value> = Vec::new();
        for v in values {
            if !vs.contains(&v) {
                vs.push(v);
            }
        }
        if vs.is_empty() {
            Range::Empty
        } else {
            Range::Enumeration(vs)
        }
    }

    /// The range, if its restricted parts can be counted ([`Restricted::check`]).
    pub fn checked(self) -> Result<Range, DatatypeError> {
        match &self {
            Range::Restricted(r) => r.check()?,
            Range::Union { ranges, .. } => ranges.iter().try_for_each(|r| r.check())?,
            _ => {}
        }
        Ok(self)
    }

    pub fn contains(&self, value: &Value) -> bool {
        match self {
            Range::Trivial => true,
            Range::Empty => false,
            Range::Enumeration(vs) => vs.contains(value),
            Range::Negated(r) => !r.contains(value),
            Range::Restricted(r) => r.contains(value),
            Range::Union { ranges, values } => {
                values.contains(value) || ranges.iter().any(|r| r.contains(value))
            }
        }
    }

    pub fn contains_at_least(&self, n: usize) -> bool {
        match self {
            Range::Trivial | Range::Negated(_) => true,
            Range::Empty => n == 0,
            Range::Enumeration(vs) => vs.len() >= n,
            Range::Restricted(r) => r.contains_at_least(n),
            Range::Union { ranges, values } => {
                // The values are not in any range (see `DatatypeReasoner::disjunction`).
                let Some(mut n) = n.checked_sub(values.len()).filter(|&n| n > 0) else {
                    return true;
                };
                for r in ranges {
                    if r.contains_at_least(n) {
                        return true;
                    }
                    n = n.saturating_sub(r.size());
                    if n == 0 {
                        return true;
                    }
                }
                false
            }
        }
    }

    pub fn is_empty(&self) -> bool {
        match self {
            Range::Empty => true,
            Range::Restricted(r) => r.is_empty(),
            _ => false,
        }
    }

    pub fn is_finite(&self) -> bool {
        match self {
            Range::Trivial | Range::Negated(_) => false,
            Range::Empty | Range::Enumeration(_) | Range::Union { .. } => true,
            Range::Restricted(r) => r.is_finite(),
        }
    }

    pub fn is_enumerable(&self) -> bool {
        match self {
            Range::Trivial | Range::Negated(_) => false,
            Range::Empty | Range::Enumeration(_) | Range::Union { .. } => true,
            Range::Restricted(r) => r.is_enumerable(),
        }
    }

    /// The values of an enumerable range.
    ///
    /// # Panics
    /// If the range is not [enumerable](Range::is_enumerable).
    pub fn values(&self) -> Box<dyn Iterator<Item = Value>> {
        match self {
            Range::Empty => Box::new(std::iter::empty()),
            Range::Enumeration(vs) => Box::new(vs.clone().into_iter()),
            Range::Restricted(r) => r.values(),
            Range::Union { ranges, values } => Box::new(
                values
                    .clone()
                    .into_iter()
                    .chain(ranges.clone().into_iter().flat_map(|r| r.values())),
            ),
            Range::Trivial | Range::Negated(_) => panic!("the range is not enumerable"),
        }
    }
}

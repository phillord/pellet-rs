//! Datatypes whose ranges are all, or none, of infinitely many values: the datatypes the
//! reasoner does not know (Pellet `InfiniteNamedDatatype`) and, as ranges, those it knows but
//! gives no facets (`xsd:anyURI`, `xsd:duration`, the binary types).

use std::any::Any;
use std::collections::HashSet;
use std::sync::Arc;

use super::{DatatypeError, Restricted, Value};
use crate::terms::{DatatypeId, Literal};

/// A datatype the reasoner has no definition of: one value per literal, so infinitely many
/// that are equal only when the literals are (Pellet `InfiniteNamedDatatype`).
pub(super) struct Undefined(pub DatatypeId);

impl Undefined {
    pub fn value(&self, literal: &Literal) -> Value {
        Value::Opaque(literal.clone())
    }

    pub fn range(&self) -> Arc<dyn Restricted> {
        InfiniteRange::all(self.0)
    }
}

/// The primitive datatype of a value that is an element of an [`InfiniteRange`].
fn infinite_primitive(value: &Value) -> Option<DatatypeId> {
    match value {
        Value::Opaque(l) => Some(l.datatype),
        Value::Canonical { datatype, .. } => Some(*datatype),
        _ => None,
    }
}

/// All, or none, of the infinitely many values of a datatype without facets, less some
/// excluded values.
#[derive(Clone, Debug)]
pub(super) struct InfiniteRange {
    datatype: DatatypeId,
    included: bool,
    excluded: HashSet<Value>,
}

impl InfiniteRange {
    pub fn all(datatype: DatatypeId) -> Arc<dyn Restricted> {
        Arc::new(InfiniteRange {
            datatype,
            included: true,
            excluded: HashSet::new(),
        })
    }

    fn of(other: &dyn Restricted) -> &InfiniteRange {
        other
            .as_any()
            .downcast_ref()
            .expect("ranges of one primitive datatype are of one Rust type")
    }
}

impl Restricted for InfiniteRange {
    fn primitive(&self) -> DatatypeId {
        self.datatype
    }

    fn contains(&self, value: &Value) -> bool {
        self.included
            && infinite_primitive(value) == Some(self.datatype)
            && !self.excluded.contains(value)
    }

    fn contains_at_least(&self, n: usize) -> bool {
        n == 0 || self.included
    }

    fn is_finite(&self) -> bool {
        false
    }

    fn is_enumerable(&self) -> bool {
        false
    }

    fn size(&self) -> usize {
        usize::MAX
    }

    fn values(&self) -> Box<dyn Iterator<Item = Value>> {
        panic!("an infinite datatype is not enumerable")
    }

    fn apply_facet(&self, _: &str, _: &Value) -> Result<Arc<dyn Restricted>, DatatypeError> {
        Err(DatatypeError::Unsupported(
            "a facet on a datatype without facets",
        ))
    }

    fn intersect(&self, other: &dyn Restricted, negated: bool) -> Arc<dyn Restricted> {
        let o = Self::of(other);
        debug_assert!(!negated || o.excluded.is_empty());
        let mut excluded = self.excluded.clone();
        if !negated {
            excluded.extend(o.excluded.iter().cloned());
        }
        Arc::new(InfiniteRange {
            datatype: self.datatype,
            included: self.included && (o.included != negated),
            excluded,
        })
    }

    fn exclude(&self, values: &[Value]) -> Arc<dyn Restricted> {
        let mut r = self.clone();
        r.excluded.extend(values.iter().cloned());
        Arc::new(r)
    }

    fn union(&self, other: &dyn Restricted) -> Arc<dyn Restricted> {
        let o = Self::of(other);
        let excluded = self
            .excluded
            .iter()
            .chain(&o.excluded)
            .filter(|v| !self.contains(v) && !o.contains(v))
            .cloned()
            .collect();
        Arc::new(InfiniteRange {
            datatype: self.datatype,
            included: self.included || o.included,
            excluded,
        })
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

//! `xsd:boolean` (Pellet `XSDBoolean`, `RestrictedBooleanDatatype`).

use std::any::Any;
use std::sync::Arc;

use super::reasoner::Datatype;
use super::{DatatypeError, Restricted, Value};
use crate::terms::{DatatypeId, Literal};

pub(super) struct XsdBoolean(pub DatatypeId);

impl Datatype for XsdBoolean {
    fn primitive(&self) -> DatatypeId {
        self.0
    }

    fn value(&self, literal: &Literal) -> Result<Value, DatatypeError> {
        match literal.lexical.trim() {
            "true" | "1" => Ok(Value::Bool(true)),
            "false" | "0" => Ok(Value::Bool(false)),
            _ => Err(DatatypeError::InvalidLiteral {
                datatype: self.0,
                lexical: literal.lexical.clone(),
            }),
        }
    }

    fn range(&self) -> Arc<dyn Restricted> {
        Arc::new(BooleanRange {
            primitive: self.0,
            permit_true: true,
            permit_false: true,
        })
    }
}

/// A subset of `{true, false}`.
#[derive(Debug)]
struct BooleanRange {
    primitive: DatatypeId,
    permit_true: bool,
    permit_false: bool,
}

impl BooleanRange {
    fn with(&self, permit_true: bool, permit_false: bool) -> Arc<dyn Restricted> {
        Arc::new(BooleanRange {
            primitive: self.primitive,
            permit_true,
            permit_false,
        })
    }

    fn of(other: &dyn Restricted) -> &BooleanRange {
        other
            .as_any()
            .downcast_ref()
            .expect("ranges of one primitive datatype are of one Rust type")
    }
}

impl Restricted for BooleanRange {
    fn primitive(&self) -> DatatypeId {
        self.primitive
    }

    fn contains(&self, value: &Value) -> bool {
        match value {
            Value::Bool(true) => self.permit_true,
            Value::Bool(false) => self.permit_false,
            _ => false,
        }
    }

    fn contains_at_least(&self, n: usize) -> bool {
        n <= self.size()
    }

    fn is_finite(&self) -> bool {
        true
    }

    fn is_enumerable(&self) -> bool {
        true
    }

    fn size(&self) -> usize {
        usize::from(self.permit_true) + usize::from(self.permit_false)
    }

    fn values(&self) -> Box<dyn Iterator<Item = Value>> {
        let (t, f) = (self.permit_true, self.permit_false);
        Box::new(
            [(t, true), (f, false)]
                .into_iter()
                .filter(|(p, _)| *p)
                .map(|(_, b)| Value::Bool(b)),
        )
    }

    fn apply_facet(&self, facet: &str, _: &Value) -> Result<Arc<dyn Restricted>, DatatypeError> {
        Err(DatatypeError::InvalidFacet {
            facet: facet.into(),
        })
    }

    // Pellet ignores `negated` here, which makes `boolean and not(boolean)` satisfiable;
    // the complement is taken properly.
    fn intersect(&self, other: &dyn Restricted, negated: bool) -> Arc<dyn Restricted> {
        let o = Self::of(other);
        let (t, f) = if negated {
            (!o.permit_true, !o.permit_false)
        } else {
            (o.permit_true, o.permit_false)
        };
        self.with(self.permit_true && t, self.permit_false && f)
    }

    fn exclude(&self, values: &[Value]) -> Arc<dyn Restricted> {
        let (mut t, mut f) = (self.permit_true, self.permit_false);
        for v in values {
            match v {
                Value::Bool(true) => t = false,
                Value::Bool(false) => f = false,
                _ => {}
            }
        }
        self.with(t, f)
    }

    fn union(&self, other: &dyn Restricted) -> Arc<dyn Restricted> {
        let o = Self::of(other);
        self.with(
            self.permit_true || o.permit_true,
            self.permit_false || o.permit_false,
        )
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

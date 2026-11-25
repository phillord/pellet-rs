//! `rdf:PlainLiteral`, `xsd:string` (Pellet `RDFPlainLiteral`, `XSDString`,
//! `RestrictedTextDatatype`) and the datatypes the reasoner does not know
//! (Pellet `InfiniteNamedDatatype`).
//!
//! Facets (`xsd:length`, `xsd:pattern`, ...) are not supported, as in Pellet. Pellet's ranges
//! of text never record that a negated restriction removes values; these do.

use std::any::Any;
use std::collections::HashSet;
use std::sync::Arc;

use super::reasoner::Datatype;
use super::{DatatypeError, Restricted, Value};
use crate::terms::{DatatypeId, Literal};

/// `rdf:PlainLiteral` (with language tags) or `xsd:string` (without).
pub(super) struct PlainText {
    /// `rdf:PlainLiteral`, which is the primitive datatype of both.
    pub plain: DatatypeId,
    pub tagged: bool,
}

impl Datatype for PlainText {
    fn primitive(&self) -> DatatypeId {
        self.plain
    }

    fn value(&self, literal: &Literal) -> Result<Value, DatatypeError> {
        let lang = if self.tagged { &literal.lang } else { "" };
        Ok(Value::Text {
            lexical: literal.lexical.clone(),
            lang: lang.into(),
        })
    }

    fn range(&self) -> Arc<dyn Restricted> {
        Arc::new(TextRange {
            primitive: self.plain,
            untagged: true,
            tagged: self.tagged,
            excluded: HashSet::new(),
        })
    }
}

/// A set of plain literals: the ones without a language tag, those with one, or both, less
/// some excluded values. Never finite.
#[derive(Clone, Debug)]
struct TextRange {
    primitive: DatatypeId,
    untagged: bool,
    tagged: bool,
    excluded: HashSet<Value>,
}

impl TextRange {
    fn of(other: &dyn Restricted) -> &TextRange {
        other
            .as_any()
            .downcast_ref()
            .expect("ranges of one primitive datatype are of one Rust type")
    }
}

impl Restricted for TextRange {
    fn primitive(&self) -> DatatypeId {
        self.primitive
    }

    fn contains(&self, value: &Value) -> bool {
        match value {
            Value::Text { lang, .. } => {
                (if lang.is_empty() {
                    self.untagged
                } else {
                    self.tagged
                }) && !self.excluded.contains(value)
            }
            _ => false,
        }
    }

    // Both kinds of text are infinite, so excluded values never use one up.
    fn contains_at_least(&self, n: usize) -> bool {
        n == 0 || self.untagged || self.tagged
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
        panic!("text is not enumerable")
    }

    fn apply_facet(&self, _: &str, _: &Value) -> Result<Arc<dyn Restricted>, DatatypeError> {
        Err(DatatypeError::Unsupported("a facet on a text datatype"))
    }

    fn intersect(&self, other: &dyn Restricted, negated: bool) -> Arc<dyn Restricted> {
        let o = Self::of(other);
        // Only ranges from `Datatype::range` are negated, and they exclude nothing.
        debug_assert!(!negated || o.excluded.is_empty());
        let (u, t) = if negated {
            (!o.untagged, !o.tagged)
        } else {
            (o.untagged, o.tagged)
        };
        let mut excluded = self.excluded.clone();
        if !negated {
            excluded.extend(o.excluded.iter().cloned());
        }
        Arc::new(TextRange {
            primitive: self.primitive,
            untagged: self.untagged && u,
            tagged: self.tagged && t,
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
        Arc::new(TextRange {
            primitive: self.primitive,
            untagged: self.untagged || o.untagged,
            tagged: self.tagged || o.tagged,
            excluded,
        })
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

/// A datatype the reasoner has no definition of: one value per literal, so infinitely many
/// that are equal only when the literals are.
pub(super) struct Undefined(pub DatatypeId);

impl Undefined {
    pub fn value(&self, literal: &Literal) -> Value {
        Value::Opaque(literal.clone())
    }

    pub fn range(&self) -> Arc<dyn Restricted> {
        Arc::new(OpaqueRange {
            datatype: self.0,
            included: true,
            excluded: HashSet::new(),
        })
    }
}

#[derive(Clone, Debug)]
struct OpaqueRange {
    datatype: DatatypeId,
    included: bool,
    excluded: HashSet<Value>,
}

impl OpaqueRange {
    fn of(other: &dyn Restricted) -> &OpaqueRange {
        other
            .as_any()
            .downcast_ref()
            .expect("ranges of one primitive datatype are of one Rust type")
    }
}

impl Restricted for OpaqueRange {
    fn primitive(&self) -> DatatypeId {
        self.datatype
    }

    fn contains(&self, value: &Value) -> bool {
        match value {
            Value::Opaque(l) => {
                self.included && l.datatype == self.datatype && !self.excluded.contains(value)
            }
            _ => false,
        }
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
        panic!("an undefined datatype is not enumerable")
    }

    fn apply_facet(&self, _: &str, _: &Value) -> Result<Arc<dyn Restricted>, DatatypeError> {
        Err(DatatypeError::Unsupported(
            "a facet on an undefined datatype",
        ))
    }

    fn intersect(&self, other: &dyn Restricted, negated: bool) -> Arc<dyn Restricted> {
        let o = Self::of(other);
        debug_assert!(!negated || o.excluded.is_empty());
        let mut excluded = self.excluded.clone();
        if !negated {
            excluded.extend(o.excluded.iter().cloned());
        }
        Arc::new(OpaqueRange {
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
        Arc::new(OpaqueRange {
            datatype: self.datatype,
            included: self.included || o.included,
            excluded,
        })
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

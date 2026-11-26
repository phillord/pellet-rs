//! The numeric datatypes: `owl:real`, `owl:rational`, `xsd:decimal`, `xsd:integer` and the
//! datatypes derived from it (Pellet `types/real`: `OWLReal`, `OWLRational`, `XSDDecimal`,
//! `XSDInteger`, ..., `RestrictedRealDatatype`).
//!
//! All of them share one primitive datatype, the numbers, so ranges of different numeric
//! datatypes intersect, as their value spaces do. (Pellet gives `xsd:decimal` and the integer
//! types the primitive `xsd:decimal` and `owl:real` and `owl:rational` the primitive `owl:real`,
//! so that `xsd:decimal and owl:real` is empty there, though the decimals are rational numbers.)
//!
//! A range is three sets of numbers, one for each [`Kind`]: the integers, the decimals that
//! are not integers and the rationals that are not decimals. Pellet keeps them apart for the
//! same reason: a continuous interval has infinitely many of the second and third kind but
//! the datatypes differ in which kinds they have.

use std::any::Any;
use std::sync::Arc;

use num_bigint::BigInt;
use num_traits::ToPrimitive;

use super::intervals::{Bound, Interval, IntervalSet};
use super::number::{Kind, Number};
use super::reasoner::Datatype;
use super::{DatatypeError, Restricted, Value};
use crate::terms::{DatatypeId, Literal};

pub const OWL_REAL: &str = "http://www.w3.org/2002/07/owl#real";
pub const OWL_RATIONAL: &str = "http://www.w3.org/2002/07/owl#rational";
pub const XSD_DECIMAL: &str = "http://www.w3.org/2001/XMLSchema#decimal";
pub const XSD_INTEGER: &str = "http://www.w3.org/2001/XMLSchema#integer";

const XSD: &str = "http://www.w3.org/2001/XMLSchema#";

/// The integer datatypes derived from `xsd:integer`, with the bounds of their value spaces
/// (local names in the XSD namespace).
pub const DERIVED_INTEGERS: [(&str, Option<i128>, Option<i128>); 12] = [
    ("nonPositiveInteger", None, Some(0)),
    ("negativeInteger", None, Some(-1)),
    ("long", Some(i64::MIN as i128), Some(i64::MAX as i128)),
    ("int", Some(i32::MIN as i128), Some(i32::MAX as i128)),
    ("short", Some(i16::MIN as i128), Some(i16::MAX as i128)),
    ("byte", Some(i8::MIN as i128), Some(i8::MAX as i128)),
    ("nonNegativeInteger", Some(0), None),
    ("positiveInteger", Some(1), None),
    ("unsignedLong", Some(0), Some(u64::MAX as i128)),
    ("unsignedInt", Some(0), Some(u32::MAX as i128)),
    ("unsignedShort", Some(0), Some(u16::MAX as i128)),
    ("unsignedByte", Some(0), Some(u8::MAX as i128)),
];

/// Which numbers a datatype has and how its literals are written.
#[derive(Clone, Debug)]
pub(super) enum Shape {
    /// `owl:real`: every number, and no literals.
    Real,
    /// `owl:rational`: every number, written `n/d`.
    Rational,
    /// `xsd:decimal`: the integers and the decimals.
    Decimal,
    /// `xsd:integer` and the types derived from it: the integers between the bounds.
    Integer(Option<BigInt>, Option<BigInt>),
}

pub(super) struct NumericType {
    /// The primitive datatype of all the numbers, `owl:real`.
    pub primitive: DatatypeId,
    pub name: DatatypeId,
    pub shape: Shape,
}

impl Datatype for NumericType {
    fn primitive(&self) -> DatatypeId {
        self.primitive
    }

    fn value(&self, literal: &Literal) -> Result<Value, DatatypeError> {
        let parsed = match &self.shape {
            Shape::Real => None,
            Shape::Rational => Number::parse_rational(&literal.lexical),
            Shape::Decimal => Number::parse_decimal(&literal.lexical),
            Shape::Integer(lo, hi) => Number::parse_integer(&literal.lexical).filter(|n| {
                let i = n.numerator();
                lo.as_ref().is_none_or(|lo| i >= lo) && hi.as_ref().is_none_or(|hi| i <= hi)
            }),
        };
        parsed
            .map(Value::Real)
            .ok_or_else(|| DatatypeError::InvalidLiteral {
                datatype: self.name,
                lexical: literal.lexical.clone(),
            })
    }

    fn range(&self) -> Arc<dyn Restricted> {
        let continuous = |on| {
            if on {
                IntervalSet::all(false)
            } else {
                IntervalSet::empty(false)
            }
        };
        let (ints, decs, rats) = match &self.shape {
            Shape::Real | Shape::Rational => {
                (IntervalSet::all(true), continuous(true), continuous(true))
            }
            Shape::Decimal => (IntervalSet::all(true), continuous(true), continuous(false)),
            Shape::Integer(lo, hi) => {
                let bound = |b: &Option<BigInt>| {
                    b.as_ref().map(|b| Bound {
                        value: Number::from_int(b.clone()),
                        closed: true,
                    })
                };
                let ints = IntervalSet::from_intervals(
                    true,
                    [Interval {
                        lower: bound(lo),
                        upper: bound(hi),
                    }],
                );
                (ints, continuous(false), continuous(false))
            }
        };
        Arc::new(RealRange::new(self.primitive, ints, decs, rats))
    }
}

/// The facets that bound a numeric range, and the interval each one cuts.
pub(super) fn facet_interval(facet: &str, n: &Number) -> Option<Interval> {
    let bound = |closed| Bound {
        value: n.clone(),
        closed,
    };
    let local = facet.strip_prefix(XSD)?;
    Some(match local {
        "minInclusive" => Interval {
            lower: Some(bound(true)),
            upper: None,
        },
        "minExclusive" => Interval {
            lower: Some(bound(false)),
            upper: None,
        },
        "maxInclusive" => Interval {
            lower: None,
            upper: Some(bound(true)),
        },
        "maxExclusive" => Interval {
            lower: None,
            upper: Some(bound(false)),
        },
        _ => return None,
    })
}

/// A set of numbers (Pellet `RestrictedRealDatatype`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RealRange {
    primitive: DatatypeId,
    ints: IntervalSet,
    /// The decimals that are not integers.
    decs: IntervalSet,
    /// The rationals that are not decimals.
    rats: IntervalSet,
}

impl RealRange {
    fn new(primitive: DatatypeId, ints: IntervalSet, decs: IntervalSet, rats: IntervalSet) -> Self {
        // A point stands for one number, which must be of the kind of the set it is in.
        let only = |set: IntervalSet, kind: Kind| {
            let keep = set
                .parts()
                .iter()
                .filter(|p| {
                    !p.is_point() || p.lower.as_ref().is_some_and(|b| b.value.kind() == kind)
                })
                .cloned();
            IntervalSet::from_intervals(false, keep)
        };
        RealRange {
            primitive,
            ints,
            decs: only(decs, Kind::Decimal),
            rats: only(rats, Kind::Rational),
        }
    }

    fn of(other: &dyn Restricted) -> &RealRange {
        other
            .as_any()
            .downcast_ref()
            .expect("ranges of one primitive datatype are of one Rust type")
    }

    fn set(&self, kind: Kind) -> &IntervalSet {
        match kind {
            Kind::Integer => &self.ints,
            Kind::Decimal => &self.decs,
            Kind::Rational => &self.rats,
        }
    }

    fn with(&self, ints: IntervalSet, decs: IntervalSet, rats: IntervalSet) -> Arc<dyn Restricted> {
        Arc::new(RealRange::new(self.primitive, ints, decs, rats))
    }

    /// The number of values, or `None` if there are infinitely many.
    fn count(&self) -> Option<BigInt> {
        Some(self.ints.count()? + self.decs.count()? + self.rats.count()?)
    }
}

impl Restricted for RealRange {
    fn primitive(&self) -> DatatypeId {
        self.primitive
    }

    fn contains(&self, value: &Value) -> bool {
        match value {
            Value::Real(n) => self.set(n.kind()).contains(n),
            _ => false,
        }
    }

    fn contains_at_least(&self, n: usize) -> bool {
        match self.count() {
            None => true,
            Some(count) => count >= BigInt::from(n),
        }
    }

    fn is_finite(&self) -> bool {
        self.count().is_some()
    }

    fn is_enumerable(&self) -> bool {
        self.is_finite() || (self.decs.is_empty() && self.rats.is_empty())
    }

    fn size(&self) -> usize {
        match self.count() {
            None => usize::MAX,
            Some(count) => count.to_usize().unwrap_or(usize::MAX),
        }
    }

    fn values(&self) -> Box<dyn Iterator<Item = Value>> {
        debug_assert!(self.is_enumerable());
        Box::new(
            self.ints
                .numbers()
                .chain(self.decs.numbers())
                .chain(self.rats.numbers())
                .map(Value::Real),
        )
    }

    fn apply_facet(
        &self,
        facet: &str,
        value: &Value,
    ) -> Result<Arc<dyn Restricted>, DatatypeError> {
        let invalid = || DatatypeError::InvalidFacet {
            facet: facet.into(),
        };
        let Value::Real(n) = value else {
            return Err(invalid());
        };
        let cut = facet_interval(facet, n).ok_or_else(invalid)?;
        Ok(self.with(
            self.ints.intersect_interval(&cut),
            self.decs.intersect_interval(&cut),
            self.rats.intersect_interval(&cut),
        ))
    }

    fn intersect(&self, other: &dyn Restricted, negated: bool) -> Arc<dyn Restricted> {
        let o = Self::of(other);
        let by = |mine: &IntervalSet, theirs: &IntervalSet| {
            if negated {
                mine.difference(theirs)
            } else {
                mine.intersect(theirs)
            }
        };
        self.with(
            by(&self.ints, &o.ints),
            by(&self.decs, &o.decs),
            by(&self.rats, &o.rats),
        )
    }

    fn exclude(&self, values: &[Value]) -> Arc<dyn Restricted> {
        let (mut ints, mut decs, mut rats) =
            (self.ints.clone(), self.decs.clone(), self.rats.clone());
        for v in values {
            if let Value::Real(n) = v {
                match n.kind() {
                    Kind::Integer => ints = ints.without(n),
                    Kind::Decimal => decs = decs.without(n),
                    Kind::Rational => rats = rats.without(n),
                }
            }
        }
        self.with(ints, decs, rats)
    }

    fn union(&self, other: &dyn Restricted) -> Arc<dyn Restricted> {
        let o = Self::of(other);
        self.with(
            self.ints.union(&o.ints),
            self.decs.union(&o.decs),
            self.rats.union(&o.rats),
        )
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lit(lexical: &str) -> Literal {
        Literal {
            lexical: lexical.into(),
            lang: "".into(),
            datatype: DatatypeId(0),
        }
    }

    fn ty(shape: Shape) -> NumericType {
        NumericType {
            primitive: DatatypeId(0),
            name: DatatypeId(1),
            shape,
        }
    }

    fn real(s: &str) -> Value {
        Value::Real(Number::parse_decimal(s).unwrap())
    }

    fn facet(r: &Arc<dyn Restricted>, name: &str, v: &str) -> Arc<dyn Restricted> {
        r.apply_facet(&format!("{XSD}{name}"), &real(v)).unwrap()
    }

    #[test]
    fn literals_of_each_datatype() {
        let int = ty(Shape::Integer(None, None));
        assert_eq!(int.value(&lit(" +007 ")).unwrap(), real("7"));
        assert!(int.value(&lit("1.0")).is_err());
        let byte = ty(Shape::Integer(Some((-128).into()), Some(127.into())));
        assert!(byte.value(&lit("127")).is_ok() && byte.value(&lit("128")).is_err());
        assert_eq!(ty(Shape::Decimal).value(&lit("1.50")).unwrap(), real("1.5"));
        assert_eq!(
            ty(Shape::Rational).value(&lit("3/6")).unwrap(),
            real("0.5"),
            "one value however it is written"
        );
        assert!(
            ty(Shape::Real).value(&lit("1")).is_err(),
            "owl:real has no literals"
        );
    }

    #[test]
    fn the_value_spaces_nest() {
        let (int, dec, rat) = (
            ty(Shape::Integer(None, None)).range(),
            ty(Shape::Decimal).range(),
            ty(Shape::Rational).range(),
        );
        let third = Value::Real(Number::parse_rational("1/3").unwrap());
        assert!(int.contains(&real("3")) && !int.contains(&real("3.5")));
        assert!(dec.contains(&real("3")) && dec.contains(&real("3.5")) && !dec.contains(&third));
        assert!(rat.contains(&real("3")) && rat.contains(&real("3.5")) && rat.contains(&third));
        assert!(!int.contains(&Value::Bool(true)));
    }

    #[test]
    fn facets_cut_each_kind() {
        let dec = ty(Shape::Decimal).range();
        let r = facet(&facet(&dec, "minExclusive", "1"), "maxExclusive", "2");
        assert!(r.contains(&real("1.5")) && !r.contains(&real("1")) && !r.contains(&real("2")));
        assert!(!r.is_finite() && r.contains_at_least(1000));
        // No integer is strictly between 1 and 2, and the decimals are infinitely many.
        let ints = facet(
            &facet(&ty(Shape::Integer(None, None)).range(), "minExclusive", "1"),
            "maxExclusive",
            "2",
        );
        assert!(ints.is_empty());
        let ints = facet(
            &facet(&ty(Shape::Integer(None, None)).range(), "minExclusive", "1"),
            "maxExclusive",
            "3",
        );
        assert_eq!(ints.size(), 1);
        assert!(ints.contains(&real("2")));
        assert!(dec
            .apply_facet(&format!("{XSD}length"), &real("3"))
            .is_err());
        assert!(dec
            .apply_facet(&format!("{XSD}minInclusive"), &Value::Bool(true))
            .is_err());
    }

    #[test]
    fn counting_finite_ranges() {
        let int = ty(Shape::Integer(None, None)).range();
        let r = facet(&facet(&int, "minInclusive", "1"), "maxInclusive", "5");
        assert_eq!(r.size(), 5);
        assert!(r.contains_at_least(5) && !r.contains_at_least(6));
        let r = r.exclude(&[real("3"), real("9")]);
        assert_eq!(r.size(), 4);
        assert_eq!(r.values().count(), 4);
        // A point of a continuous set is one decimal, and 2 is an integer: not in the set.
        let dec = ty(Shape::Decimal).range();
        let p = facet(&facet(&dec, "minInclusive", "1.5"), "maxInclusive", "1.5");
        assert_eq!(p.size(), 1);
        assert!(p.contains(&real("1.5")));
        let q = facet(
            &facet(
                &ty(Shape::Integer(None, None)).range(),
                "minInclusive",
                "1.5",
            ),
            "maxInclusive",
            "1.5",
        );
        assert!(q.is_empty());
        // 1/3 is not a decimal.
        let third = Number::parse_rational("1/3").unwrap();
        let r = ty(Shape::Decimal).range();
        let none = r
            .apply_facet(&format!("{XSD}minInclusive"), &Value::Real(third.clone()))
            .unwrap();
        let none = none
            .apply_facet(&format!("{XSD}maxInclusive"), &Value::Real(third))
            .unwrap();
        assert!(none.is_empty(), "no decimal equals 1/3");
    }

    #[test]
    fn intersection_union_and_complement() {
        let int = ty(Shape::Integer(None, None)).range();
        let dec = ty(Shape::Decimal).range();
        let rat = ty(Shape::Rational).range();
        // decimals and integers: the integers
        let both = dec.intersect(&*int, false);
        assert!(both.contains(&real("2")) && !both.contains(&real("2.5")));
        // decimals without integers: the non-integer decimals
        let frac = dec.intersect(&*int, true);
        assert!(!frac.contains(&real("2")) && frac.contains(&real("2.5")));
        // rationals without decimals: only the rationals that are not decimals
        let strange = rat.intersect(&*dec, true);
        let third = Value::Real(Number::parse_rational("1/3").unwrap());
        assert!(strange.contains(&third) && !strange.contains(&real("0.5")));
        // union
        let low = facet(&int, "maxInclusive", "3");
        let high = facet(&int, "minInclusive", "5");
        let u = low.union(&*high);
        assert!(u.contains(&real("3")) && !u.contains(&real("4")) && u.contains(&real("5")));
        let gap = u.intersect(&*u, true);
        assert!(gap.is_empty());
        // two integers short of each other are one range
        let w = facet(&int, "maxInclusive", "3").union(&*facet(&int, "minInclusive", "4"));
        assert!(!w.is_finite() && w.contains(&real("100")) && w.contains(&real("-100")));
    }
}

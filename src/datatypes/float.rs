//! `xsd:float` and `xsd:double` (Pellet `types/floating`: `XSDFloat`, `XSDDouble`,
//! `IEEEFloatType`, `IEEEDoubleType`, `FloatingPointInterval`, `RestrictedFloatingPointDatatype`).
//!
//! Each is a primitive datatype of its own, a finite set of values in the IEEE total order that
//! Java's `Double.compareTo` gives (the order Pellet uses): `-INF`, the negative numbers, `-0`,
//! `+0`, the positive numbers, `+INF`, with `-0` and `+0` two values, and `NaN` one value
//! outside the order that a facet removes (XSD 1.1: NaN is incomparable with every float).
//! The facets compare by equality, in which the two zeros are one number (OWL 2 4.2): a bound
//! at either zero takes in both of them or neither, so `[0.0, 0.0]` has two values. Pellet
//! compares in the total order instead (docs/deviations.md).
//!
//! The finite values are numbered by *ordinal*: consecutive integers in the order, `-0` being
//! `-1` and `+0` being `0`, so a range is a set of integers (an [`IntervalSet`]) plus a flag for
//! `NaN`, and the next float above or below a bound (what an exclusive facet needs) is the
//! ordinal plus or minus one.

use std::any::Any;
use std::sync::Arc;

use num_bigint::BigInt;
use num_traits::ToPrimitive;

use super::intervals::{Bound, Interval, IntervalSet};
use super::number::Number;
use super::range::same_type;
use super::real::facet_interval;
use super::reasoner::Datatype;
use super::{DatatypeError, Restricted, Value};
use crate::terms::{DatatypeId, Literal};

/// Which of the two datatypes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Width {
    Float,
    Double,
}

impl Width {
    fn sign(self) -> u64 {
        match self {
            Width::Float => 1 << 31,
            Width::Double => 1 << 63,
        }
    }

    fn infinity_bits(self) -> u64 {
        match self {
            Width::Float => 0x7f80_0000,
            Width::Double => 0x7ff0_0000_0000_0000,
        }
    }

    fn nan_bits(self) -> u64 {
        match self {
            Width::Float => 0x7fc0_0000,
            Width::Double => 0x7ff8_0000_0000_0000,
        }
    }

    /// The position of a number (not `NaN`) in the order, given as its IEEE bits.
    fn ordinal(self, bits: u64) -> i64 {
        let magnitude = (bits & !self.sign()) as i64;
        if bits & self.sign() != 0 {
            -magnitude - 1
        } else {
            magnitude
        }
    }

    fn bits(self, ordinal: i64) -> u64 {
        if ordinal >= 0 {
            ordinal as u64
        } else {
            self.sign() | (-(ordinal + 1)) as u64
        }
    }

    /// The ordinals of `-INF` and `+INF`.
    fn domain(self) -> Interval {
        let closed = |n: i64| Bound {
            value: Number::from_int(n),
            closed: true,
        };
        let inf = self.infinity_bits() as i64;
        Interval {
            lower: Some(closed(-inf - 1)),
            upper: Some(closed(inf)),
        }
    }

    /// The value of a float given as IEEE bits.
    fn value(self, bits: u64) -> Value {
        let magnitude = bits & !self.sign();
        let bits = if magnitude > self.infinity_bits() {
            self.nan_bits()
        } else {
            bits
        };
        Value::Float {
            double: self == Width::Double,
            bits,
        }
    }

    /// The bits of a value of this datatype, `None` for any other value.
    fn bits_of(self, value: &Value) -> Option<u64> {
        match *value {
            Value::Float { double, bits } if double == (self == Width::Double) => Some(bits),
            _ => None,
        }
    }

    /// `Some(ordinal)` for a number, `None` for `NaN`.
    fn ordinal_of(self, bits: u64) -> Option<i64> {
        ((bits & !self.sign()) <= self.infinity_bits()).then(|| self.ordinal(bits))
    }

    /// The value of a lexical form: a number with an optional sign and exponent (rounded to the
    /// nearest float, to `INF` if too large), `INF`, `-INF`, `+INF` or `NaN`.
    fn parse(self, lexical: &str) -> Option<Value> {
        let s = lexical.trim();
        let bits = match s {
            "NaN" => self.nan_bits(),
            "INF" | "+INF" => self.infinity_bits(),
            "-INF" => self.sign() | self.infinity_bits(),
            _ => {
                if !is_decimal_float(s) {
                    return None;
                }
                match self {
                    Width::Float => u64::from(s.parse::<f32>().ok()?.to_bits()),
                    Width::Double => s.parse::<f64>().ok()?.to_bits(),
                }
            }
        };
        Some(self.value(bits))
    }
}

/// The XSD lexical space of a number: `[+-]? (digits ('.' digits?)? | '.' digits) ([eE] [+-]? digits)?`.
fn is_decimal_float(s: &str) -> bool {
    let s = s.strip_prefix(['+', '-']).unwrap_or(s);
    let (mantissa, exponent) = match s.find(['e', 'E']) {
        Some(i) => (&s[..i], Some(&s[i + 1..])),
        None => (s, None),
    };
    let digits = |t: &str| t.bytes().all(|b| b.is_ascii_digit());
    let (int, frac) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let mantissa_ok = digits(int) && digits(frac) && int.len() + frac.len() > 0;
    let exponent_ok = exponent.is_none_or(|e| {
        let e = e.strip_prefix(['+', '-']).unwrap_or(e);
        !e.is_empty() && digits(e)
    });
    mantissa_ok && exponent_ok
}

/// `xsd:float` or `xsd:double`, a primitive datatype.
pub(super) struct FloatType {
    pub id: DatatypeId,
    pub width: Width,
}

impl Datatype for FloatType {
    fn ill_typed_is_inconsistent(&self) -> bool {
        true
    }

    fn primitive(&self) -> DatatypeId {
        self.id
    }

    fn value(&self, literal: &Literal) -> Result<Value, DatatypeError> {
        self.width
            .parse(&literal.lexical)
            .ok_or_else(|| DatatypeError::InvalidLiteral {
                datatype: self.id,
                lexical: literal.lexical.clone(),
            })
    }

    fn range(&self) -> Arc<dyn Restricted> {
        Arc::new(FloatRange {
            id: self.id,
            width: self.width,
            numbers: IntervalSet::from_intervals(true, [self.width.domain()]),
            nan: true,
        })
    }
}

/// A set of floats: the ordinals of its numbers, and whether it has `NaN`
/// (Pellet `RestrictedFloatingPointDatatype`).
#[derive(Clone, Debug)]
pub(super) struct FloatRange {
    id: DatatypeId,
    width: Width,
    numbers: IntervalSet,
    nan: bool,
}

impl FloatRange {
    fn with(&self, numbers: IntervalSet, nan: bool) -> Arc<dyn Restricted> {
        Arc::new(FloatRange {
            numbers,
            nan,
            ..self.clone()
        })
    }

    /// How many values, `None` if more than fit in a `usize`.
    fn count(&self) -> Option<usize> {
        let numbers = self.numbers.count().expect("a set of floats is finite");
        (numbers + BigInt::from(usize::from(self.nan))).to_usize()
    }
}

impl Restricted for FloatRange {
    fn primitive(&self) -> DatatypeId {
        self.id
    }

    fn contains(&self, value: &Value) -> bool {
        let Some(bits) = self.width.bits_of(value) else {
            return false;
        };
        match self.width.ordinal_of(bits) {
            Some(ordinal) => self.numbers.contains(&Number::from_int(ordinal)),
            None => self.nan,
        }
    }

    fn contains_at_least(&self, n: usize) -> bool {
        self.count().is_none_or(|count| count >= n)
    }

    fn is_finite(&self) -> bool {
        true
    }

    fn is_enumerable(&self) -> bool {
        true
    }

    fn size(&self) -> usize {
        self.count().unwrap_or(usize::MAX)
    }

    /// The numbers in order, then `NaN` (Pellet's iterator leaves `NaN` out: `TODO`).
    fn values(&self) -> Box<dyn Iterator<Item = Value>> {
        let width = self.width;
        let numbers = self.numbers.numbers().map(move |n| {
            let ordinal = n.numerator().to_i64().expect("an ordinal fits an i64");
            width.value(width.bits(ordinal))
        });
        Box::new(numbers.chain(self.nan.then(|| width.value(width.nan_bits()))))
    }

    /// The four bounds; any of them removes `NaN`, which is incomparable (XSD 1.1), and one
    /// against `NaN` leaves nothing.
    fn apply_facet(
        &self,
        facet: &str,
        value: &Value,
    ) -> Result<Arc<dyn Restricted>, DatatypeError> {
        let invalid = || DatatypeError::InvalidFacet {
            facet: facet.into(),
        };
        let bits = self.width.bits_of(value).ok_or_else(invalid)?;
        let Some(mut ordinal) = self.width.ordinal_of(bits) else {
            // A bound that is `NaN`: no number is above or below it.
            facet_interval(facet, &Number::from_int(0)).ok_or_else(invalid)?;
            return Ok(self.with(IntervalSet::empty(true), false));
        };
        // The two zeros are equal, so the bound is the one at the end the facet needs.
        if bits & !self.width.sign() == 0 {
            let lowest = facet.ends_with("minInclusive") || facet.ends_with("maxExclusive");
            ordinal = if lowest { -1 } else { 0 };
        }
        let cut = facet_interval(facet, &Number::from_int(ordinal)).ok_or_else(invalid)?;
        let cut = cut.intersect(&self.width.domain());
        Ok(self.with(self.numbers.intersect_interval(&cut), false))
    }

    fn intersect(&self, other: &dyn Restricted, negated: bool) -> Arc<dyn Restricted> {
        let o = same_type::<Self>(other);
        let numbers = self.numbers.restrict(&o.numbers, negated);
        // Pellet: `NaN` stays if the other has it and it is not negated, or the other lacks it
        // and it is.
        self.with(numbers, self.nan && o.nan != negated)
    }

    fn exclude(&self, values: &[Value]) -> Arc<dyn Restricted> {
        let mut numbers = self.numbers.clone();
        let mut nan = self.nan;
        for v in values {
            let Some(bits) = self.width.bits_of(v) else {
                continue;
            };
            match self.width.ordinal_of(bits) {
                Some(ordinal) => numbers = numbers.without(&Number::from_int(ordinal)),
                // Unlike Pellet, whose `exclude` never removes `NaN`.
                None => nan = false,
            }
        }
        self.with(numbers, nan)
    }

    fn union(&self, other: &dyn Restricted) -> Arc<dyn Restricted> {
        let o = same_type::<Self>(other);
        self.with(self.numbers.union(&o.numbers), self.nan || o.nan)
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const XSD: &str = "http://www.w3.org/2001/XMLSchema#";

    fn ty(width: Width) -> FloatType {
        FloatType {
            id: DatatypeId(7),
            width,
        }
    }

    fn lit(lexical: &str) -> Literal {
        Literal {
            lexical: lexical.into(),
            lang: "".into(),
            datatype: DatatypeId(7),
        }
    }

    fn double(s: &str) -> Value {
        ty(Width::Double).value(&lit(s)).unwrap()
    }

    fn float(s: &str) -> Value {
        ty(Width::Float).value(&lit(s)).unwrap()
    }

    fn facet(r: &Arc<dyn Restricted>, name: &str, v: &Value) -> Arc<dyn Restricted> {
        r.apply_facet(&format!("{XSD}{name}"), v).unwrap()
    }

    #[test]
    fn lexical_forms() {
        let d = ty(Width::Double);
        for ok in [
            "1", "+1.5", "-.5", "5.", "1e10", "1E-3", " 2.5 ", "INF", "-INF", "+INF", "NaN",
        ] {
            assert!(d.value(&lit(ok)).is_ok(), "{ok}");
        }
        for bad in [
            "", ".", "e5", "1e", "1.5f", "inf", "nan", "Infinity", "0x10", "1 2", "--1",
        ] {
            assert!(d.value(&lit(bad)).is_err(), "{bad}");
        }
        // Rounding to the nearest float, and overflow to infinity.
        assert_eq!(float("1e50"), float("INF"));
        assert_eq!(
            float("0.1"),
            Value::Float {
                double: false,
                bits: u64::from(0.1f32.to_bits())
            }
        );
        assert_ne!(double("0.1"), float("0.1"));
    }

    #[test]
    fn signed_zeros_are_two_values_and_nan_is_one() {
        assert_ne!(double("0"), double("-0"));
        assert_eq!(double("NaN"), double("NaN"));
        assert_eq!(double("0.0"), double("0e5"));
        let all = ty(Width::Double).range();
        assert!(all.contains(&double("-0.0")) && all.contains(&double("NaN")));
        assert!(!all.contains(&float("1")), "a float is not a double");
    }

    #[test]
    fn facets_follow_the_ieee_order_and_remove_nan() {
        let all = ty(Width::Double).range();
        let positive = facet(&all, "minExclusive", &double("0"));
        assert!(positive.contains(&double("INF")));
        assert!(!positive.contains(&double("NaN")));
        // The next double above 0 is the smallest subnormal.
        let tiny = Value::Float {
            double: true,
            bits: 1,
        };
        assert!(positive.contains(&tiny));
        // Nothing is above +INF, below -INF or compares with NaN.
        assert!(facet(&all, "minExclusive", &double("INF")).is_empty());
        assert!(facet(&all, "maxExclusive", &double("-INF")).is_empty());
        assert!(facet(&all, "minInclusive", &double("NaN")).is_empty());
        assert!(all
            .apply_facet(&format!("{XSD}length"), &double("1"))
            .is_err());
        assert!(all
            .apply_facet(&format!("{XSD}minInclusive"), &float("1"))
            .is_err());
    }

    #[test]
    fn facets_take_the_two_zeros_as_equal() {
        let all = ty(Width::Double).range();
        for bound in ["0", "-0"] {
            for zero in ["0", "-0"] {
                let has = |name| facet(&all, name, &double(bound)).contains(&double(zero));
                assert!(has("minInclusive") && has("maxInclusive"), "{bound} {zero}");
                assert!(
                    !has("minExclusive") && !has("maxExclusive"),
                    "{bound} {zero}"
                );
            }
            let point = facet(
                &facet(&all, "minInclusive", &double(bound)),
                "maxInclusive",
                &double(bound),
            );
            assert_eq!(point.size(), 2, "{bound}");
        }
    }

    #[test]
    fn sizes_count_the_floats_between() {
        let all = ty(Width::Float).range();
        let one = facet(
            &facet(&all, "minInclusive", &float("1")),
            "maxInclusive",
            &float("1"),
        );
        assert_eq!(one.size(), 1);
        let neighbours = facet(
            &facet(&all, "minInclusive", &float("-0")),
            "maxInclusive",
            &float("0"),
        );
        assert_eq!(neighbours.size(), 2, "-0 and +0");
        let ends = facet(&all, "minInclusive", &float("-INF"));
        assert!(!ends.is_empty());
        // 2^32 bit patterns less the 2^24 - 2 NaNs, and one NaN value.
        assert_eq!(all.size(), (1usize << 32) - (1 << 24) + 3);
        assert!(all.contains_at_least(1 << 31));
        assert!(!all.contains_at_least(1 << 32));
        let mut two = facet(&all, "minInclusive", &float("0"));
        two = facet(&two, "maxExclusive", &double_as_float(2));
        assert!(two.contains_at_least(1000));
        assert_eq!(
            facet(
                &facet(&all, "minInclusive", &float("1")),
                "maxInclusive",
                &float("1.0000001")
            )
            .size(),
            2
        );
    }

    fn double_as_float(n: i32) -> Value {
        float(&n.to_string())
    }

    #[test]
    fn set_operations_treat_nan_as_a_value() {
        let all = ty(Width::Double).range();
        let numbers = facet(&all, "minInclusive", &double("-INF"));
        assert!(!numbers.contains(&double("NaN")));
        let only_nan = all.intersect(&*numbers, true);
        assert_eq!(only_nan.size(), 1);
        assert!(only_nan.contains(&double("NaN")));
        assert_eq!(only_nan.values().collect::<Vec<_>>(), vec![double("NaN")]);
        assert!(only_nan.exclude(&[double("NaN")]).is_empty());
        assert!(numbers.intersect(&*all, false).contains(&double("1")));
        assert!(!numbers.intersect(&*all, false).contains(&double("NaN")));
        assert!(all.intersect(&*all, true).is_empty());
        assert!(numbers.union(&*only_nan).contains(&double("NaN")));
        let two = numbers.exclude(&[double("1")]);
        assert!(!two.contains(&double("1")) && two.contains(&double("2")));
    }

    #[test]
    fn values_are_listed_in_order() {
        let all = ty(Width::Float).range();
        let r = facet(
            &facet(&all, "minInclusive", &float("-0")),
            "maxInclusive",
            &float("1e-45"),
        );
        let listed: Vec<_> = r.values().collect();
        assert_eq!(
            listed,
            vec![
                float("-0"),
                float("0"),
                Value::Float {
                    double: false,
                    bits: 1
                }
            ]
        );
    }
}

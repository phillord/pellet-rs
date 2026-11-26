//! Exact rational numbers: the values of `owl:real`, `owl:rational`, `xsd:decimal` and
//! `xsd:integer` (Pellet's `Number` objects normalised by `OWLRealUtils.getCanonicalObject`
//! and `Rational`).
//!
//! The value spaces are nested, `xsd:integer` in `xsd:decimal` in `owl:rational`, and a number
//! is the same value whichever datatype it was written in: `"1"^^xsd:integer`, `"1.0"^^xsd:decimal`
//! and `"2/2"^^owl:rational` are one value. A [`Number`] is therefore always in lowest terms.

use std::cmp::Ordering;
use std::fmt;

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

/// A rational number in lowest terms with a positive denominator.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Number {
    num: BigInt,
    den: BigInt,
}

/// Which of the three kinds of number a value is. The kinds partition the rationals: the
/// integers, the decimals that are not integers (a denominator of 2s and 5s only), and the
/// rest. Pellet keeps one list of intervals for each.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    Integer,
    Decimal,
    Rational,
}

impl Number {
    pub fn from_int(n: impl Into<BigInt>) -> Number {
        Number {
            num: n.into(),
            den: BigInt::one(),
        }
    }

    /// `num / den`, or `None` if `den` is zero.
    pub fn new(num: BigInt, den: BigInt) -> Option<Number> {
        if den.is_zero() {
            return None;
        }
        let g = num.gcd(&den);
        let (mut num, mut den) = (num / &g, den / &g);
        if den.is_negative() {
            num = -num;
            den = -den;
        }
        Some(Number { num, den })
    }

    pub fn numerator(&self) -> &BigInt {
        &self.num
    }

    pub fn denominator(&self) -> &BigInt {
        &self.den
    }

    pub fn is_integer(&self) -> bool {
        self.den.is_one()
    }

    pub fn kind(&self) -> Kind {
        if self.is_integer() {
            Kind::Integer
        } else if is_two_five_smooth(&self.den) {
            Kind::Decimal
        } else {
            Kind::Rational
        }
    }

    pub fn floor(&self) -> BigInt {
        self.num.div_floor(&self.den)
    }

    pub fn ceil(&self) -> BigInt {
        -((-&self.num).div_floor(&self.den))
    }

    pub fn add(&self, other: &Number) -> Number {
        Number::new(
            &self.num * &other.den + &other.num * &self.den,
            &self.den * &other.den,
        )
        .expect("a product of positive denominators is not zero")
    }

    pub fn neg(&self) -> Number {
        Number {
            num: -&self.num,
            den: self.den.clone(),
        }
    }

    /// The integer value, if it is one.
    pub fn to_integer(&self) -> Option<&BigInt> {
        self.is_integer().then_some(&self.num)
    }

    // ---- lexical forms ----

    /// `xsd:integer`: an optional sign and digits.
    pub fn parse_integer(lexical: &str) -> Option<Number> {
        let s = lexical.trim();
        let digits = s.strip_prefix(['+', '-']).unwrap_or(s);
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let n: BigInt = s.strip_prefix('+').unwrap_or(s).parse().ok()?;
        Some(Number::from_int(n))
    }

    /// `xsd:decimal`: an optional sign, digits with an optional point, at least one digit.
    pub fn parse_decimal(lexical: &str) -> Option<Number> {
        let s = lexical.trim();
        let (negative, body) = match s.as_bytes().first()? {
            b'-' => (true, &s[1..]),
            b'+' => (false, &s[1..]),
            _ => (false, s),
        };
        let (int, frac) = body.split_once('.').unwrap_or((body, ""));
        let digits = |t: &str| t.bytes().all(|b| b.is_ascii_digit());
        if !digits(int) || !digits(frac) || int.len() + frac.len() == 0 {
            return None;
        }
        let all: BigInt = format!("{int}{frac}").parse().ok()?;
        let den = BigInt::from(10).pow(frac.len() as u32);
        Number::new(if negative { -all } else { all }, den)
    }

    /// `owl:rational`: `numerator/denominator`, the numerator signed, the denominator positive,
    /// spaces allowed around the parts (Pellet `Rational.valueOf`).
    pub fn parse_rational(lexical: &str) -> Option<Number> {
        let (n, d) = lexical.split_once('/')?;
        let (n, d) = (n.trim(), d.trim());
        let sign_free = n.strip_prefix(['+', '-']).unwrap_or(n);
        // Pellet's pattern allows spaces between the sign and the digits.
        let n_digits = sign_free.trim_start();
        let negative = n.starts_with('-');
        if n_digits.is_empty()
            || !n_digits.bytes().all(|b| b.is_ascii_digit())
            || d.is_empty()
            || !d.bytes().all(|b| b.is_ascii_digit())
        {
            return None;
        }
        let num: BigInt = n_digits.parse().ok()?;
        let den: BigInt = d.parse().ok()?;
        if !den.is_positive() {
            return None;
        }
        Number::new(if negative { -num } else { num }, den)
    }
}

/// Whether `d` has no prime factors other than 2 and 5.
fn is_two_five_smooth(d: &BigInt) -> bool {
    let mut d = d.clone();
    for p in [2u32, 5] {
        let p = BigInt::from(p);
        while (&d % &p).is_zero() {
            d /= &p;
        }
    }
    d.is_one()
}

impl PartialOrd for Number {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Number {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.den == other.den {
            return self.num.cmp(&other.num);
        }
        (&self.num * &other.den).cmp(&(&other.num * &self.den))
    }
}

impl From<i64> for Number {
    fn from(n: i64) -> Self {
        Number::from_int(n)
    }
}

impl fmt::Display for Number {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_integer() {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn n(s: &str) -> Number {
        Number::parse_decimal(s).unwrap()
    }

    #[test]
    fn one_value_whatever_the_lexical_form() {
        assert_eq!(n("1"), Number::parse_integer("+1").unwrap());
        assert_eq!(n("1.00"), Number::from(1));
        assert_eq!(Number::parse_rational("2/2").unwrap(), Number::from(1));
        assert_eq!(Number::parse_rational(" -6 / 4 ").unwrap(), n("-1.5"));
        assert_eq!(n(".5"), Number::parse_rational("1/2").unwrap());
        assert_eq!(n("5."), Number::from(5));
    }

    #[test]
    fn bad_lexical_forms_are_refused() {
        for s in ["", "+", ".", "1e3", "1.2.3", "a", "- 1", "0x1"] {
            assert!(Number::parse_decimal(s).is_none(), "{s}");
        }
        for s in ["", "1.5", "+", "1 2", "x"] {
            assert!(Number::parse_integer(s).is_none(), "{s}");
        }
        for s in ["1", "1/0", "1/-2", "/2", "1/", "1.5/2"] {
            assert!(Number::parse_rational(s).is_none(), "{s}");
        }
    }

    #[test]
    fn kinds_partition_the_rationals() {
        assert_eq!(n("3").kind(), Kind::Integer);
        assert_eq!(n("0.125").kind(), Kind::Decimal);
        assert_eq!(
            Number::parse_rational("1/3").unwrap().kind(),
            Kind::Rational
        );
        assert_eq!(
            Number::parse_rational("1/6").unwrap().kind(),
            Kind::Rational
        );
        assert_eq!(
            Number::parse_rational("3/10").unwrap().kind(),
            Kind::Decimal
        );
    }

    #[test]
    fn order_and_rounding() {
        assert!(n("1.5") < n("2"));
        assert!(n("-1.5") < n("-1.25"));
        assert_eq!(n("1.5").floor(), BigInt::from(1));
        assert_eq!(n("1.5").ceil(), BigInt::from(2));
        assert_eq!(n("-1.5").floor(), BigInt::from(-2));
        assert_eq!(n("-1.5").ceil(), BigInt::from(-1));
        assert_eq!(n("2").ceil(), BigInt::from(2));
    }
}

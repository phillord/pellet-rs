//! The date and time datatypes: `xsd:dateTime`, `xsd:dateTimeStamp`, `xsd:date`, `xsd:time`,
//! `xsd:gYearMonth`, `xsd:gYear`, `xsd:gMonthDay`, `xsd:gDay` and `xsd:gMonth` (Pellet
//! `types/datetime`: `XSDDateTime`, ..., `RestrictedTimelineDatatype`).
//!
//! Each kind is a primitive datatype (`xsd:dateTimeStamp` shares that of `xsd:dateTime`). A value
//! is a point on a line of seconds, read from the fields the kind has, with the others taken
//! as a fixed default (Pellet does the same, `calendarToReal`); a value with a time zone is
//! moved to UTC. A value with a time zone and one without are never equal and not ordered
//! unless they are more than fourteen hours apart (the zone could be any between -14:00 and
//! +14:00), so a range is two sets of points, one for each, and a bound on one cuts the other
//! fourteen hours inside it.
//!
//! `xsd:dateTime` and `xsd:time` have fractional seconds, so their points are dense. The others
//! are discrete, which Pellet does not see (it takes every kind to be dense, so a range strictly
//! between two adjacent dates is not empty there): a [`Lattice`] numbers the points of a kind and
//! a zone by consecutive integers, and a range is a discrete set of those ordinals.

use std::any::Any;
use std::sync::Arc;

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, ToPrimitive};

use super::intervals::{Bound, Interval, IntervalSet};
use super::number::Number;
use super::reasoner::Datatype;
use super::{DatatypeError, Restricted, Value};
use crate::terms::{DatatypeId, Literal};

const XSD: &str = "http://www.w3.org/2001/XMLSchema#";

/// The largest offset of a time zone, in seconds.
const FOURTEEN_HOURS: i64 = 14 * 3600;

/// The most digits of a year that are read. XSD has no limit; years are big integers here, so
/// the limit only keeps the work on a hostile literal small.
const MAX_YEAR_DIGITS: usize = 1000;

/// The days from 1970-01-01 to 2000-01-01, the year the fields a kind lacks are taken from.
const DAYS_TO_2000: i64 = 10957;

/// The number of minutes of the time zones, -14:00 to +14:00 inclusive: the values of one
/// period with a zone (see [`Lattice`]).
const WINDOW: i64 = 2 * 14 * 60 + 1;

/// Which fields a date or time datatype has.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Kind {
    DateTime,
    Time,
    Date,
    GYearMonth,
    GYear,
    GMonthDay,
    GDay,
    GMonth,
}

impl Kind {
    /// The kinds, with their local names in the XSD namespace.
    pub const ALL: [(&'static str, Kind); 8] = [
        ("dateTime", Kind::DateTime),
        ("time", Kind::Time),
        ("date", Kind::Date),
        ("gYearMonth", Kind::GYearMonth),
        ("gYear", Kind::GYear),
        ("gMonthDay", Kind::GMonthDay),
        ("gDay", Kind::GDay),
        ("gMonth", Kind::GMonth),
    ];
}

impl Kind {
    /// The kinds with fractional seconds, whose points are dense.
    fn dense(self) -> bool {
        matches!(self, Kind::DateTime | Kind::Time)
    }

    /// The period of a discrete kind a value is in, as a whole number: the day for `date`, the
    /// year for `gYear`, the month (counted from year 0) for `gYearMonth`, the month for
    /// `gMonth`, the day of the month less one for `gDay` and the day of the year less one
    /// for `gMonthDay`. `days` is the day of the date read. `None` for a dense kind.
    fn period(self, year: &BigInt, month: u32, day: u32, days: &BigInt) -> Option<BigInt> {
        Some(match self {
            Kind::DateTime | Kind::Time => return None,
            Kind::Date => days.clone(),
            Kind::GYear => year.clone(),
            Kind::GYearMonth => year * 12 + (month - 1),
            Kind::GMonth => BigInt::from(month),
            Kind::GDay => BigInt::from(day - 1),
            Kind::GMonthDay => days - DAYS_TO_2000,
        })
    }

    /// The first and last period there are: those of a kind that has all the periods of one
    /// year or month are bounded.
    fn period_limits(self) -> Option<(i64, i64)> {
        match self {
            Kind::GMonth => Some((1, 12)),
            Kind::GDay => Some((0, 30)),
            Kind::GMonthDay => Some((0, 365)),
            _ => None,
        }
    }

    /// The first second of a period, without a time zone.
    fn period_start(self, period: &BigInt) -> BigInt {
        let days = match self {
            Kind::DateTime | Kind::Time => unreachable!("a dense kind has no periods"),
            Kind::Date => period.clone(),
            Kind::GYear => days_from_civil(period, 1, 1),
            Kind::GYearMonth => {
                let (year, month) = period.div_mod_floor(&BigInt::from(12));
                days_from_civil(&year, month.to_u32().expect("a month") + 1, 1)
            }
            Kind::GMonth => days_from_civil(
                &BigInt::from(2000),
                period.to_u32().expect("a month of the year"),
                1,
            ),
            Kind::GDay | Kind::GMonthDay => period + DAYS_TO_2000,
        };
        days * 86400
    }

    /// Whether the zoned values of consecutive periods run into each other: periods a day
    /// apart, less than the 28 hours the zones span.
    fn overlapping(self) -> bool {
        matches!(self, Kind::Date | Kind::GDay | Kind::GMonthDay)
    }
}

/// The points of a discrete kind (those with a time zone, or those without) numbered by
/// consecutive integers, their *ordinals*, in the order of the time line, so that the set of a
/// range is a discrete [`IntervalSet`] and adjacent values are one apart.
///
/// Without a zone the ordinal is the period (see [`Kind::period`]). With a zone a period is a
/// start, the first second of the period without a zone, shifted by an offset of a whole
/// number of minutes, -14:00 to +14:00. Where the periods are a day apart
/// ([`Kind::overlapping`]) the shifted starts of consecutive periods overlap and every minute
/// is a value: the ordinal is the minute. Otherwise the values of a period are a window of
/// [`WINDOW`] minutes, no two windows touch, and the ordinal is `period * WINDOW + 840 - offset`
/// in minutes. A dense kind has no ordinals: its points are its seconds.
#[derive(Clone, Copy)]
struct Lattice {
    kind: Kind,
    zoned: bool,
}

impl Lattice {
    /// The first and last ordinal there are, if bounded.
    fn limits(self) -> Option<(BigInt, BigInt)> {
        let (first, last) = self.kind.period_limits()?;
        let (first, last) = (BigInt::from(first), BigInt::from(last));
        Some(match (self.zoned, self.kind.overlapping()) {
            (false, _) => (first, last),
            (true, false) => (first * WINDOW, last * WINDOW + (WINDOW - 1)),
            (true, true) => {
                let minutes = |p: &BigInt| self.kind.period_start(p) / 60;
                (minutes(&first) - WINDOW / 2, minutes(&last) + WINDOW / 2)
            }
        })
    }

    /// Every point.
    fn all(self) -> IntervalSet {
        if self.kind.dense() {
            return IntervalSet::all(false);
        }
        let bound = |n: BigInt| Bound {
            value: Number::from_int(n),
            closed: true,
        };
        let (lower, upper) = match self.limits() {
            Some((first, last)) => (Some(bound(first)), Some(bound(last))),
            None => (None, None),
        };
        IntervalSet::from_intervals(true, [Interval { lower, upper }])
    }

    /// No point.
    fn none(self) -> IntervalSet {
        IntervalSet::empty(!self.kind.dense())
    }

    /// The seconds of a point, for a discrete kind.
    fn seconds(self, ordinal: &BigInt) -> BigInt {
        match (self.zoned, self.kind.overlapping()) {
            (false, _) => self.kind.period_start(ordinal),
            (true, true) => ordinal * 60,
            (true, false) => {
                let (period, place) = ordinal.div_mod_floor(&BigInt::from(WINDOW));
                self.kind.period_start(&period) + (place - WINDOW / 2) * 60
            }
        }
    }

    /// The point with the given ordinal as a value.
    fn moment(self, primitive: DatatypeId, ordinal: Number) -> Value {
        let seconds = if self.kind.dense() {
            ordinal.clone()
        } else {
            Number::from_int(self.seconds(ordinal.to_integer().expect("an integer ordinal")))
        };
        Value::Time(Moment {
            kind: primitive,
            seconds,
            ordinal,
            zoned: self.zoned,
        })
    }

    /// The first ordinal whose seconds satisfy `after`, which holds from some second on (the
    /// last ordinal and one more if none does).
    fn first(self, after: impl Fn(&Number) -> bool) -> BigInt {
        let holds = |k: &BigInt| after(&Number::from_int(self.seconds(k)));
        let one = BigInt::one();
        // `no` is an ordinal where `after` fails, `yes` one where it holds.
        let (mut no, mut yes) = match self.limits() {
            Some((first, last)) => {
                if holds(&first) {
                    return first;
                }
                if !holds(&last) {
                    return last + 1;
                }
                (first, last)
            }
            None => {
                let mut no = -one.clone();
                while holds(&no) {
                    no *= 2;
                }
                let mut yes = one;
                while !holds(&yes) {
                    yes *= 2;
                }
                (no, yes)
            }
        };
        while &yes - &no > BigInt::one() {
            let middle = (&no + &yes).div_floor(&BigInt::from(2));
            if holds(&middle) {
                yes = middle;
            } else {
                no = middle;
            }
        }
        yes
    }

    /// The ordinals the seconds of an interval cover.
    fn cut(self, cut: &Interval) -> Interval {
        if self.kind.dense() {
            return cut.clone();
        }
        let closed = |k: BigInt| Bound {
            value: Number::from_int(k),
            closed: true,
        };
        Interval {
            lower: cut.lower.as_ref().map(|b| {
                closed(self.first(|s| {
                    if b.closed {
                        *s >= b.value
                    } else {
                        *s > b.value
                    }
                }))
            }),
            upper: cut.upper.as_ref().map(|b| {
                closed(
                    self.first(|s| {
                        if b.closed {
                            *s > b.value
                        } else {
                            *s >= b.value
                        }
                    }) - 1,
                )
            }),
        }
    }
}

/// A point of the time line: seconds (UTC if the value has a zone), whether it has one and its
/// ordinal in the [`Lattice`] of its kind and zone (the seconds for a dense kind). The kind is
/// the primitive datatype.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Moment {
    kind: DatatypeId,
    seconds: Number,
    ordinal: Number,
    zoned: bool,
}

/// A value read from a lexical form.
struct Point {
    seconds: Number,
    ordinal: Number,
    zoned: bool,
}

impl Point {
    fn moment(self, kind: DatatypeId) -> Moment {
        Moment {
            kind,
            seconds: self.seconds,
            ordinal: self.ordinal,
            zoned: self.zoned,
        }
    }
}

/// A date or time datatype.
pub(super) struct TimeType {
    pub kind: Kind,
    /// The primitive datatype: that of `xsd:dateTime` for `xsd:dateTimeStamp`.
    pub primitive: DatatypeId,
    pub name: DatatypeId,
    /// Only values with a time zone (`xsd:dateTimeStamp`).
    pub zoned_only: bool,
}

impl Datatype for TimeType {
    fn primitive(&self) -> DatatypeId {
        self.primitive
    }

    fn value(&self, literal: &Literal) -> Result<Value, DatatypeError> {
        parse(self.kind, &literal.lexical)
            .filter(|p| p.zoned || !self.zoned_only)
            .map(|p| Value::Time(p.moment(self.primitive)))
            .ok_or_else(|| DatatypeError::InvalidLiteral {
                datatype: self.name,
                lexical: literal.lexical.clone(),
            })
    }

    fn range(&self) -> Arc<dyn Restricted> {
        let lattice = |zoned| Lattice {
            kind: self.kind,
            zoned,
        };
        Arc::new(TimeRange {
            primitive: self.primitive,
            kind: self.kind,
            zoned: lattice(true).all(),
            unzoned: if self.zoned_only {
                lattice(false).none()
            } else {
                lattice(false).all()
            },
        })
    }
}

// ---- lexical forms ----

/// The value of a lexical form.
fn parse(kind: Kind, lexical: &str) -> Option<Point> {
    let s = lexical.trim_matches([' ', '\t', '\r', '\n']);
    let (body, zone) = split_zone(s)?;
    let mut p = Cursor(body);
    let (mut year, mut month, mut day) = (BigInt::from(2000), 1u32, 1u32);
    let (mut h, mut mi, mut sec, mut frac) = (0u32, 0u32, 0u32, Number::from_int(0));
    let hms = |p: &mut Cursor| -> Option<(u32, u32, u32, Number)> {
        let h = p.digits(2)?;
        p.eat(':')?;
        let mi = p.digits(2)?;
        p.eat(':')?;
        let s = p.digits(2)?;
        let frac = if p.eat('.').is_some() {
            let f = p.take_digits();
            if f.is_empty() {
                return None;
            }
            Number::new(f.parse().ok()?, BigInt::from(10).pow(f.len() as u32))?
        } else {
            Number::from_int(0)
        };
        Some((h, mi, s, frac))
    };
    match kind {
        Kind::DateTime => {
            year = p.year()?;
            p.eat('-')?;
            month = p.digits(2)?;
            p.eat('-')?;
            day = p.digits(2)?;
            p.eat('T')?;
            (h, mi, sec, frac) = hms(&mut p)?;
        }
        Kind::Date => {
            year = p.year()?;
            p.eat('-')?;
            month = p.digits(2)?;
            p.eat('-')?;
            day = p.digits(2)?;
        }
        Kind::Time => (h, mi, sec, frac) = hms(&mut p)?,
        Kind::GYearMonth => {
            year = p.year()?;
            p.eat('-')?;
            month = p.digits(2)?;
        }
        Kind::GYear => year = p.year()?,
        Kind::GMonthDay => {
            p.eat('-')?;
            p.eat('-')?;
            month = p.digits(2)?;
            p.eat('-')?;
            day = p.digits(2)?;
        }
        Kind::GDay => {
            p.eat('-')?;
            p.eat('-')?;
            p.eat('-')?;
            day = p.digits(2)?;
        }
        Kind::GMonth => {
            p.eat('-')?;
            p.eat('-')?;
            month = p.digits(2)?;
        }
    }
    if !p.0.is_empty() || !(1..=12).contains(&month) || day < 1 {
        return None;
    }
    // The only year with a 29th of February is a leap year; gMonthDay has none, so it has one
    // (2000 is its year).
    if day > days_in_month(&year, month) {
        return None;
    }
    // 24:00:00 is the end of the day, the start of the next.
    let end_of_day = h == 24 && mi == 0 && sec == 0 && frac == Number::from_int(0);
    if mi > 59 || sec > 59 || (h > 23 && !end_of_day) {
        return None;
    }
    let days = days_from_civil(&year, month, day);
    let mut total =
        Number::from_int(&days * 86400 + BigInt::from(h * 3600 + mi * 60 + sec)).add(&frac);
    if kind == Kind::Time && end_of_day {
        total = Number::from_int(0);
    }
    if let Some(offset) = zone {
        total = total.add(&Number::from_int(-offset));
    }
    let ordinal = match kind.period(&year, month, day, &days) {
        None => total.clone(),
        Some(period) => Number::from_int(match zone {
            None => period,
            // Every minute between the first and the last zoned value is one.
            Some(_) if kind.overlapping() => total.floor().div_floor(&BigInt::from(60)),
            Some(offset) => period * WINDOW + (WINDOW / 2 - BigInt::from(offset / 60)),
        }),
    };
    Some(Point {
        seconds: total,
        ordinal,
        zoned: zone.is_some(),
    })
}

/// The body of a lexical form and its time zone as an offset in seconds, if it has one.
fn split_zone(s: &str) -> Option<(&str, Option<i128>)> {
    if let Some(body) = s.strip_suffix('Z') {
        return Some((body, Some(0)));
    }
    let b = s.as_bytes();
    if b.len() >= 6 && matches!(b[b.len() - 6], b'+' | b'-') && b[b.len() - 3] == b':' {
        let (body, z) = s.split_at(s.len() - 6);
        let (hh, mm) = (z[1..3].parse::<i128>().ok()?, z[4..6].parse::<i128>().ok()?);
        if !z[1..3].bytes().all(|c| c.is_ascii_digit())
            || !z[4..6].bytes().all(|c| c.is_ascii_digit())
            || hh > 14
            || mm > 59
            || (hh == 14 && mm != 0)
        {
            return None;
        }
        let offset = (hh * 60 + mm) * 60;
        return Some((
            body,
            Some(if z.starts_with('-') { -offset } else { offset }),
        ));
    }
    Some((s, None))
}

struct Cursor<'a>(&'a str);

impl Cursor<'_> {
    fn eat(&mut self, c: char) -> Option<()> {
        self.0 = self.0.strip_prefix(c)?;
        Some(())
    }

    fn take_digits(&mut self) -> &str {
        let n = self.0.bytes().take_while(u8::is_ascii_digit).count();
        let (d, rest) = self.0.split_at(n);
        self.0 = rest;
        d
    }

    /// Exactly `n` digits.
    fn digits(&mut self, n: usize) -> Option<u32> {
        let d = self.0.get(..n)?;
        if !d.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        self.0 = &self.0[n..];
        d.parse().ok()
    }

    /// `-?` and four or more digits, no leading zeros beyond the fourth, at most
    /// [`MAX_YEAR_DIGITS`] of them.
    fn year(&mut self) -> Option<BigInt> {
        let negative = self.eat('-').is_some();
        let d = self.take_digits();
        if d.len() < 4 || d.len() > MAX_YEAR_DIGITS || (d.len() > 4 && d.starts_with('0')) {
            return None;
        }
        let y: BigInt = d.parse().ok()?;
        Some(if negative { -y } else { y })
    }
}

fn is_leap(year: &BigInt) -> bool {
    let r = |m: i64| {
        year.mod_floor(&BigInt::from(m))
            .to_i64()
            .expect("a remainder")
    };
    r(4) == 0 && (r(100) != 0 || r(400) == 0)
}

fn days_in_month(year: &BigInt, month: u32) -> u32 {
    match month {
        2 if is_leap(year) => 29,
        2 => 28,
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    }
}

/// Days since 1970-01-01 in the proleptic Gregorian calendar (year zero is 1 BC, as in XSD 1.1).
fn days_from_civil(year: &BigInt, month: u32, day: u32) -> BigInt {
    let y = if month <= 2 { year - 1 } else { year.clone() };
    let (era, yoe) = y.div_mod_floor(&BigInt::from(400));
    let yoe = yoe.to_i64().expect("a remainder of 400");
    let mp = (i64::from(month) + 9) % 12;
    let doy = (153 * mp + 2) / 5 + i64::from(day) - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146097 + BigInt::from(doe - 719468)
}

// ---- ranges ----

/// A set of points of one kind: those with a time zone and those without.
#[derive(Clone, Debug, PartialEq, Eq)]
struct TimeRange {
    primitive: DatatypeId,
    kind: Kind,
    zoned: IntervalSet,
    unzoned: IntervalSet,
}

/// The cut of a facet and its limits as an interval, if the facet bounds a time.
fn facet_interval(facet: &str, n: &Number) -> Option<Interval> {
    let bound = |closed| Bound {
        value: n.clone(),
        closed,
    };
    Some(match facet.strip_prefix(XSD)? {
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

/// Where the points of the other kind of zone have to be to be surely inside the interval: the
/// bounds move inwards by the largest time zone offset (Pellet `zoneShrink`).
fn zone_shrink(cut: &Interval) -> Interval {
    let shift = |b: &Option<Bound>, by: i64| {
        b.as_ref().map(|b| Bound {
            value: b.value.add(&Number::from(by)),
            closed: b.closed,
        })
    };
    Interval {
        lower: shift(&cut.lower, FOURTEEN_HOURS),
        upper: shift(&cut.upper, -FOURTEEN_HOURS),
    }
}

impl TimeRange {
    fn of(other: &dyn Restricted) -> &TimeRange {
        other
            .as_any()
            .downcast_ref()
            .expect("ranges of one primitive datatype are of one Rust type")
    }

    fn with(&self, zoned: IntervalSet, unzoned: IntervalSet) -> Arc<dyn Restricted> {
        Arc::new(TimeRange {
            primitive: self.primitive,
            kind: self.kind,
            zoned,
            unzoned,
        })
    }

    fn lattice(&self, zoned: bool) -> Lattice {
        Lattice {
            kind: self.kind,
            zoned,
        }
    }

    fn set(&self, zoned: bool) -> &IntervalSet {
        if zoned {
            &self.zoned
        } else {
            &self.unzoned
        }
    }

    /// The number of points, `None` if infinitely many.
    fn count(&self) -> Option<BigInt> {
        Some(self.zoned.count()? + self.unzoned.count()?)
    }
}

impl Restricted for TimeRange {
    fn primitive(&self) -> DatatypeId {
        self.primitive
    }

    fn contains(&self, value: &Value) -> bool {
        match value {
            Value::Time(m) => m.kind == self.primitive && self.set(m.zoned).contains(&m.ordinal),
            _ => false,
        }
    }

    fn contains_at_least(&self, n: usize) -> bool {
        self.count().is_none_or(|c| c >= BigInt::from(n))
    }

    fn is_finite(&self) -> bool {
        self.count().is_some()
    }

    fn is_enumerable(&self) -> bool {
        self.is_finite()
    }

    fn size(&self) -> usize {
        self.count()
            .map_or(usize::MAX, |c| usize::try_from(c).unwrap_or(usize::MAX))
    }

    fn values(&self) -> Box<dyn Iterator<Item = Value>> {
        let (primitive, kind) = (self.primitive, self.kind);
        let moments = move |set: &IntervalSet, zoned: bool| {
            let lattice = Lattice { kind, zoned };
            set.numbers().map(move |n| lattice.moment(primitive, n))
        };
        Box::new(moments(&self.zoned, true).chain(moments(&self.unzoned, false)))
    }

    fn apply_facet(
        &self,
        facet: &str,
        value: &Value,
    ) -> Result<Arc<dyn Restricted>, DatatypeError> {
        let invalid = || DatatypeError::InvalidFacet {
            facet: facet.into(),
        };
        let Value::Time(m) = value else {
            return Err(invalid());
        };
        if m.kind != self.primitive {
            return Err(invalid());
        }
        let cut = facet_interval(facet, &m.seconds).ok_or_else(invalid)?;
        let shrunk = zone_shrink(&cut);
        let (zoned_cut, unzoned_cut) = if m.zoned {
            (&cut, &shrunk)
        } else {
            (&shrunk, &cut)
        };
        Ok(self.with(
            self.zoned
                .intersect_interval(&self.lattice(true).cut(zoned_cut)),
            self.unzoned
                .intersect_interval(&self.lattice(false).cut(unzoned_cut)),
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
        self.with(by(&self.zoned, &o.zoned), by(&self.unzoned, &o.unzoned))
    }

    fn exclude(&self, values: &[Value]) -> Arc<dyn Restricted> {
        let (mut zoned, mut unzoned) = (self.zoned.clone(), self.unzoned.clone());
        for v in values {
            if let Value::Time(m) = v {
                if m.kind == self.primitive {
                    let set = if m.zoned { &mut zoned } else { &mut unzoned };
                    *set = set.without(&m.ordinal);
                }
            }
        }
        self.with(zoned, unzoned)
    }

    fn union(&self, other: &dyn Restricted) -> Arc<dyn Restricted> {
        let o = Self::of(other);
        self.with(self.zoned.union(&o.zoned), self.unzoned.union(&o.unzoned))
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn secs(kind: Kind, s: &str) -> Number {
        parse(kind, s).unwrap().seconds
    }

    #[test]
    fn lexical_forms() {
        use Kind::*;
        assert_eq!(secs(DateTime, "1970-01-01T00:00:00Z"), Number::from_int(0));
        assert_eq!(
            secs(DateTime, "1970-01-01T01:00:00+01:00"),
            Number::from_int(0)
        );
        assert_eq!(
            secs(DateTime, "1969-12-31T24:00:00"),
            secs(DateTime, "1970-01-01T00:00:00")
        );
        assert!(secs(DateTime, "2000-01-01T00:00:00.5") > secs(DateTime, "2000-01-01T00:00:00"));
        assert!(parse(DateTime, "2001-02-29T00:00:00").is_none());
        assert!(parse(DateTime, "2000-02-29T00:00:00").is_some());
        assert!(parse(DateTime, "2000-01-01").is_none());
        assert!(parse(DateTime, "2000-01-01T25:00:00").is_none());
        assert!(parse(DateTime, "2000-01-01T00:00:00+15:00").is_none());
        assert!(parse(Date, "2000-01-01Z").is_some());
        assert!(parse(Date, "200-01-01").is_none());
        assert!(parse(Time, "24:00:00").is_some());
        assert!(parse(Time, "24:00:01").is_none());
        assert!(parse(GYear, "-0044").is_some() && parse(GYear, "02000").is_none());
        assert!(parse(GMonthDay, "--02-29").is_some() && parse(GMonthDay, "--02-30").is_none());
        assert!(parse(GDay, "---31").is_some() && parse(GDay, "---32").is_none());
        assert!(parse(GMonth, "--12").is_some() && parse(GMonth, "--13").is_none());
        assert!(parse(GYearMonth, "2000-13").is_none());
        assert!(parse(GYear, "2000-05:00").unwrap().zoned);
        assert!(!parse(GYear, "-2000").unwrap().zoned);
    }

    fn moment(kind: Kind, s: &str) -> Value {
        Value::Time(parse(kind, s).unwrap().moment(DatatypeId(0)))
    }

    fn range() -> Arc<dyn Restricted> {
        TimeType {
            kind: Kind::DateTime,
            primitive: DatatypeId(0),
            name: DatatypeId(0),
            zoned_only: false,
        }
        .range()
    }

    fn min_ex(r: &Arc<dyn Restricted>, s: &str) -> Arc<dyn Restricted> {
        r.apply_facet(&format!("{XSD}minExclusive"), &moment(Kind::DateTime, s))
            .unwrap()
    }

    #[test]
    fn zoned_and_unzoned_are_apart() {
        let r = min_ex(&range(), "2000-01-01T00:00:00Z");
        assert!(r.contains(&moment(Kind::DateTime, "2000-01-01T00:00:01Z")));
        assert!(!r.contains(&moment(Kind::DateTime, "2000-01-01T00:00:00Z")));
        // An unzoned time is surely after the bound only fourteen hours later.
        assert!(!r.contains(&moment(Kind::DateTime, "2000-01-01T13:59:59")));
        assert!(!r.contains(&moment(Kind::DateTime, "2000-01-01T14:00:00")));
        assert!(r.contains(&moment(Kind::DateTime, "2000-01-01T14:00:01")));
        let r = min_ex(&range(), "2000-01-01T00:00:00");
        assert!(r.contains(&moment(Kind::DateTime, "2000-01-01T00:00:01")));
        assert!(!r.contains(&moment(Kind::DateTime, "2000-01-01T14:00:00Z")));
        assert!(r.contains(&moment(Kind::DateTime, "2000-01-01T14:00:01Z")));
        let one = moment(Kind::DateTime, "2000-01-01T00:00:00Z");
        let same = moment(Kind::DateTime, "2000-01-01T00:00:00");
        assert_ne!(one, same);
        assert_eq!(one, moment(Kind::DateTime, "2000-01-01T05:00:00+05:00"));
    }

    #[test]
    fn a_stamp_needs_a_zone_and_counting_points() {
        let stamp = TimeType {
            kind: Kind::DateTime,
            primitive: DatatypeId(0),
            name: DatatypeId(1),
            zoned_only: true,
        };
        assert!(stamp
            .value(&Literal {
                lexical: "2000-01-01T00:00:00".into(),
                lang: "".into(),
                datatype: DatatypeId(1)
            })
            .is_err());
        assert!(!stamp
            .range()
            .contains(&moment(Kind::DateTime, "2000-01-01T00:00:00")));
        let p = moment(Kind::DateTime, "2000-01-01T00:00:00Z");
        let pt = |r: Arc<dyn Restricted>, f: &str| r.apply_facet(&format!("{XSD}{f}"), &p).unwrap();
        let one = pt(pt(range(), "minInclusive"), "maxInclusive");
        assert!(one.contains(&p) && one.is_finite());
        // The unzoned values 14 hours either side of a zoned point: none, the cut is empty
        // there, and the zoned point itself is the only value.
        assert_eq!(one.size(), 1);
        assert!(!one.exclude(std::slice::from_ref(&p)).contains_at_least(1));
    }

    fn range_of(kind: Kind) -> Arc<dyn Restricted> {
        TimeType {
            kind,
            primitive: DatatypeId(0),
            name: DatatypeId(0),
            zoned_only: false,
        }
        .range()
    }

    /// The range of the kind with the two bounds (each `(lexical form, closed)`).
    fn between(kind: Kind, lower: (&str, bool), upper: (&str, bool)) -> Arc<dyn Restricted> {
        let facet =
            |closed: bool, inc: &str, exc: &str| format!("{XSD}{}", if closed { inc } else { exc });
        range_of(kind)
            .apply_facet(
                &facet(lower.1, "minInclusive", "minExclusive"),
                &moment(kind, lower.0),
            )
            .unwrap()
            .apply_facet(
                &facet(upper.1, "maxInclusive", "maxExclusive"),
                &moment(kind, upper.0),
            )
            .unwrap()
    }

    #[test]
    fn adjacent_dates_have_nothing_between() {
        use Kind::*;
        let empty = |kind, lo: &str, hi: &str| {
            !between(kind, (lo, false), (hi, false)).contains_at_least(1)
        };
        assert!(empty(Date, "2000-01-01", "2000-01-02"));
        assert!(!empty(Date, "2000-02-28", "2000-03-01")); // the 29th
        assert!(empty(Date, "2001-02-28", "2001-03-01"));
        // One minute apart, and the minute before 2000-01-01Z is the start of 2000-01-01+00:01.
        assert!(empty(Date, "2000-01-01+00:01", "2000-01-01Z"));
        assert!(!empty(Date, "2000-01-01+00:02", "2000-01-01Z"));
        assert!(empty(GYear, "2000", "2001"));
        assert!(!empty(GYear, "2000", "2002"));
        assert!(empty(GYear, "-0001", "0000"));
        assert!(empty(GYearMonth, "2000-12", "2001-01"));
        assert!(!empty(GYearMonth, "2000-11", "2001-01"));
        assert!(empty(GMonthDay, "--02-28", "--02-29") && empty(GMonthDay, "--02-29", "--03-01"));
        assert!(empty(GMonthDay, "--12-30", "--12-31"));
        assert!(empty(GDay, "---30", "---31"));
        assert!(empty(GMonth, "--11", "--12"));
        // Dense: fractions of a second and a day.
        assert!(!empty(
            DateTime,
            "2000-01-01T00:00:00",
            "2000-01-01T00:00:01"
        ));
        assert!(!empty(Time, "00:00:00", "00:00:01"));
    }

    #[test]
    fn counting_the_values_of_a_discrete_kind() {
        use Kind::*;
        let size = |r: Arc<dyn Restricted>| {
            assert!(r.is_finite());
            r.size()
        };
        // Two days; no zoned value is surely inside, as the zones span 28 hours.
        assert_eq!(
            size(between(Date, ("2000-01-01", true), ("2000-01-02", true))),
            2
        );
        // Zoned bounds: every minute of the day is a zoned value.
        assert_eq!(
            size(between(Date, ("2000-01-01Z", true), ("2000-01-02Z", true))),
            1441
        );
        // The two years and the zoned years at the very ends of their windows: 2000-14:00 is
        // fourteen hours after the start of 2000, and 2001+14:00 as many before 2001.
        assert_eq!(size(between(GYear, ("2000", true), ("2001", true))), 4);
        // The window of a year is the 1681 minutes from +14:00 to -14:00; between 2000Z and
        // 2001Z are the later half of the window of 2000 and the earlier half of that of 2001.
        assert_eq!(
            size(between(GYear, ("2000Z", true), ("2001Z", true))),
            2 * 841
        );
        assert_eq!(
            size(between(GYear, ("2000-14:00", false), ("2001+14:00", false))),
            0
        );
        // The twelve months, with zones; the 31 days, from one zone before the first.
        assert_eq!(size(range_of(GMonth)), 12 + 12 * 1681);
        assert_eq!(size(range_of(GDay)), 31 + 30 * 1440 + 1681);
        assert_eq!(size(range_of(GMonthDay)), 366 + 365 * 1440 + 1681);
        assert!(!range_of(Date).is_finite());
        assert!(!range_of(DateTime).is_finite());
    }

    #[test]
    fn ordinals_are_where_the_seconds_say() {
        use Kind::*;
        let forms = [
            (Date, "2000-02-29"),
            (Date, "1969-12-31"),
            (Date, "-0044-03-15"),
            (Date, "2000-01-02+14:00"),
            (Date, "2000-01-01-14:00"),
            (Date, "2000-01-01+05:30"),
            (GYear, "2000"),
            (GYear, "-0001"),
            (GYear, "0000"),
            (GYear, "2000+14:00"),
            (GYear, "2000-14:00"),
            (GYear, "2000Z"),
            (GYear, "123456789012345678901234567890"),
            (GYear, "-123456789012345678901234567890-05:30"),
            (GYearMonth, "2000-02"),
            (GYearMonth, "-0001-12"),
            (GYearMonth, "2000-12+01:00"),
            (GMonth, "--01"),
            (GMonth, "--12"),
            (GMonth, "--06-14:00"),
            (GMonth, "--06+14:00"),
            (GDay, "---01"),
            (GDay, "---31"),
            (GDay, "---15+14:00"),
            (GDay, "---01-14:00"),
            (GMonthDay, "--01-01"),
            (GMonthDay, "--02-29"),
            (GMonthDay, "--12-31"),
            (GMonthDay, "--12-31+14:00"),
        ];
        for (kind, text) in forms {
            let p = parse(kind, text).unwrap_or_else(|| panic!("{text}"));
            let lattice = Lattice {
                kind,
                zoned: p.zoned,
            };
            let k = p.ordinal.to_integer().unwrap().clone();
            assert_eq!(
                Number::from_int(lattice.seconds(&k)),
                p.seconds,
                "{kind:?} {text}"
            );
            // Nothing between an ordinal and the next.
            let next = lattice.seconds(&(&k + 1));
            assert!(Number::from_int(next) > p.seconds);
            assert_eq!(lattice.first(|s| *s >= p.seconds), k, "{text}");
            assert_eq!(lattice.first(|s| *s > p.seconds), k + 1, "{text}");
        }
    }

    #[test]
    fn years_are_big_integers() {
        use Kind::*;
        let big = "123456789012345678901234567890";
        let next = "123456789012345678901234567891";
        assert!(parse(GYear, big).is_some());
        assert!(parse(GYear, &"1".repeat(1000)).is_some());
        assert!(parse(GYear, &"1".repeat(1001)).is_none());
        assert!(parse(Date, &format!("{big}-02-29")).is_none()); // not a leap year
        assert!(parse(Date, &format!("{big}-02-28")).is_some());
        assert!(!between(GYear, (big, false), (next, false)).contains_at_least(1));
        assert!(between(GYear, (big, false), (next, true)).contains_at_least(1));
        assert_eq!(between(GYear, (big, true), (next, true)).size(), 4);
        // Leap years: 2400, and a big one.
        assert!(parse(Date, "2400-02-29").is_some());
        assert!(parse(Date, "123456789012345678901234567200-02-29").is_some());
        assert!(parse(DateTime, &format!("{big}-01-01T00:00:00")).is_some());
    }
}

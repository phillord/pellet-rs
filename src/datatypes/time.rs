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
//! fourteen hours inside it. As in Pellet the points of a kind are taken to be dense, so a range of
//! dates between two adjacent dates is not empty: a known approximation (docs/architecture.md,
//! 15.4).

use std::any::Any;
use std::sync::Arc;

use num_bigint::BigInt;

use super::intervals::{Bound, Interval, IntervalSet};
use super::number::Number;
use super::reasoner::Datatype;
use super::{DatatypeError, Restricted, Value};
use crate::terms::{DatatypeId, Literal};

const XSD: &str = "http://www.w3.org/2001/XMLSchema#";

/// The largest offset of a time zone, in seconds.
const FOURTEEN_HOURS: i64 = 14 * 3600;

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

/// A point of the time line: seconds (UTC if the value has a zone) and whether it has one. The
/// kind is the primitive datatype.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Moment {
    kind: DatatypeId,
    seconds: Number,
    zoned: bool,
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
            .filter(|(_, zoned)| *zoned || !self.zoned_only)
            .map(|(seconds, zoned)| {
                Value::Time(Moment {
                    kind: self.primitive,
                    seconds,
                    zoned,
                })
            })
            .ok_or_else(|| DatatypeError::InvalidLiteral {
                datatype: self.name,
                lexical: literal.lexical.clone(),
            })
    }

    fn range(&self) -> Arc<dyn Restricted> {
        Arc::new(TimeRange {
            primitive: self.primitive,
            zoned: IntervalSet::all(false),
            unzoned: if self.zoned_only {
                IntervalSet::empty(false)
            } else {
                IntervalSet::all(false)
            },
        })
    }
}

// ---- lexical forms ----

/// The value of a lexical form: its seconds on the line and whether it has a time zone.
fn parse(kind: Kind, lexical: &str) -> Option<(Number, bool)> {
    let s = lexical.trim_matches([' ', '\t', '\r', '\n']);
    let (body, zone) = split_zone(s)?;
    let mut p = Cursor(body);
    let (mut year, mut month, mut day) = (2000i128, 1u32, 1u32);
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
    // The only year with a 29th of February is a leap year; gMonthDay has none, so it has one.
    let leap_year = if kind == Kind::GMonthDay { 2000 } else { year };
    if day > days_in_month(leap_year, month) {
        return None;
    }
    // 24:00:00 is the end of the day, the start of the next.
    let end_of_day = h == 24 && mi == 0 && sec == 0 && frac == Number::from_int(0);
    if mi > 59 || sec > 59 || (h > 23 && !end_of_day) {
        return None;
    }
    let days = days_from_civil(year, month, day);
    let mut total = Number::from_int(days * 86400 + (h * 3600 + mi * 60 + sec) as i128).add(&frac);
    if kind == Kind::Time && end_of_day {
        total = Number::from_int(0);
    }
    if let Some(offset) = zone {
        total = total.add(&Number::from_int(-offset));
    }
    Some((total, zone.is_some()))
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

    /// `-?` and four or more digits, no leading zeros beyond the fourth. Years of more than
    /// fifteen digits are refused.
    fn year(&mut self) -> Option<i128> {
        let negative = self.eat('-').is_some();
        let d = self.take_digits();
        if d.len() < 4 || d.len() > 15 || (d.len() > 4 && d.starts_with('0')) {
            return None;
        }
        let y: i128 = d.parse().ok()?;
        Some(if negative { -y } else { y })
    }
}

fn is_leap(year: i128) -> bool {
    year.rem_euclid(4) == 0 && (year.rem_euclid(100) != 0 || year.rem_euclid(400) == 0)
}

fn days_in_month(year: i128, month: u32) -> u32 {
    match month {
        2 if is_leap(year) => 29,
        2 => 28,
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    }
}

/// Days since 1970-01-01 in the proleptic Gregorian calendar (year zero is 1 BC, as in XSD 1.1).
fn days_from_civil(year: i128, month: u32, day: u32) -> i128 {
    let y = if month <= 2 { year - 1 } else { year };
    let era = y.div_euclid(400);
    let yoe = y.rem_euclid(400);
    let mp = (month as i128 + 9) % 12;
    let doy = (153 * mp + 2) / 5 + day as i128 - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146097 + doe - 719468
}

// ---- ranges ----

/// A set of points of one kind: those with a time zone and those without.
#[derive(Clone, Debug, PartialEq, Eq)]
struct TimeRange {
    primitive: DatatypeId,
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
            zoned,
            unzoned,
        })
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
            Value::Time(m) => m.kind == self.primitive && self.set(m.zoned).contains(&m.seconds),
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
        let moments = |set: &IntervalSet, zoned: bool| {
            let kind = self.primitive;
            set.numbers()
                .map(move |seconds| {
                    Value::Time(Moment {
                        kind,
                        seconds,
                        zoned,
                    })
                })
                .collect::<Vec<_>>()
        };
        Box::new(
            moments(&self.zoned, true)
                .into_iter()
                .chain(moments(&self.unzoned, false)),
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
            self.zoned.intersect_interval(zoned_cut),
            self.unzoned.intersect_interval(unzoned_cut),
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
                    *set = set.without(&m.seconds);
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
        parse(kind, s).unwrap().0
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
        assert!(parse(GYear, "2000-05:00").unwrap().1);
        assert!(!parse(GYear, "-2000").unwrap().1);
    }

    fn moment(kind: Kind, s: &str) -> Value {
        let (seconds, zoned) = parse(kind, s).unwrap();
        Value::Time(Moment {
            kind: DatatypeId(0),
            seconds,
            zoned,
        })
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
}

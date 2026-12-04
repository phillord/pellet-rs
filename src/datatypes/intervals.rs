//! Sets of numbers as sorted lists of disjoint intervals (Pellet `IntegerInterval`,
//! `ContinuousRealInterval` and the list handling of `RestrictedRealDatatype`).
//!
//! Pellet keeps lists of intervals and merges and splits them case by case; here a set is kept
//! in one normal form (sorted, disjoint, nothing that touches left apart), so the set
//! operations are the plain ones. A set is either *continuous* (the numbers between its bounds)
//! or *discrete* (the integers between them, every bound a closed integer).

use std::cmp::Ordering;

use num_bigint::BigInt;
use num_traits::One;

use super::number::Number;

/// One end of an interval.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bound {
    pub value: Number,
    pub closed: bool,
}

/// An interval; no bound at an end means it is unbounded there.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Interval {
    pub lower: Option<Bound>,
    pub upper: Option<Bound>,
}

impl Interval {
    pub const ALL: Interval = Interval {
        lower: None,
        upper: None,
    };

    pub fn point(n: Number) -> Interval {
        Interval {
            lower: Some(Bound {
                value: n.clone(),
                closed: true,
            }),
            upper: Some(Bound {
                value: n,
                closed: true,
            }),
        }
    }

    pub fn is_point(&self) -> bool {
        matches!((&self.lower, &self.upper), (Some(l), Some(u))
            if l.closed && u.closed && l.value == u.value)
    }

    pub fn is_empty(&self) -> bool {
        match (&self.lower, &self.upper) {
            (Some(l), Some(u)) => match l.value.cmp(&u.value) {
                Ordering::Greater => true,
                Ordering::Equal => !(l.closed && u.closed),
                Ordering::Less => false,
            },
            _ => false,
        }
    }

    pub fn contains(&self, n: &Number) -> bool {
        let above = self.lower.as_ref().is_none_or(|l| match n.cmp(&l.value) {
            Ordering::Greater => true,
            Ordering::Equal => l.closed,
            Ordering::Less => false,
        });
        let below = self.upper.as_ref().is_none_or(|u| match n.cmp(&u.value) {
            Ordering::Less => true,
            Ordering::Equal => u.closed,
            Ordering::Greater => false,
        });
        above && below
    }

    /// Which of two lower bounds starts earlier.
    fn cmp_lower(a: &Option<Bound>, b: &Option<Bound>) -> Ordering {
        match (a, b) {
            (None, None) => Ordering::Equal,
            (None, _) => Ordering::Less,
            (_, None) => Ordering::Greater,
            (Some(a), Some(b)) => a
                .value
                .cmp(&b.value)
                // At equal values the closed bound includes the value, so starts earlier.
                .then(b.closed.cmp(&a.closed)),
        }
    }

    /// Which of two upper bounds ends earlier.
    fn cmp_upper(a: &Option<Bound>, b: &Option<Bound>) -> Ordering {
        match (a, b) {
            (None, None) => Ordering::Equal,
            (None, _) => Ordering::Greater,
            (_, None) => Ordering::Less,
            (Some(a), Some(b)) => a.value.cmp(&b.value).then(a.closed.cmp(&b.closed)),
        }
    }

    pub fn intersect(&self, other: &Interval) -> Interval {
        let lower = if Self::cmp_lower(&self.lower, &other.lower).is_ge() {
            self.lower.clone()
        } else {
            other.lower.clone()
        };
        let upper = if Self::cmp_upper(&self.upper, &other.upper).is_le() {
            self.upper.clone()
        } else {
            other.upper.clone()
        };
        Interval { lower, upper }
    }
}

/// A set of numbers: continuous or discrete, as a normalised list of intervals.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntervalSet {
    discrete: bool,
    parts: Vec<Interval>,
}

impl IntervalSet {
    pub fn empty(discrete: bool) -> IntervalSet {
        IntervalSet {
            discrete,
            parts: Vec::new(),
        }
    }

    pub fn all(discrete: bool) -> IntervalSet {
        Self::from_intervals(discrete, [Interval::ALL])
    }

    pub fn from_intervals(
        discrete: bool,
        parts: impl IntoIterator<Item = Interval>,
    ) -> IntervalSet {
        let mut parts: Vec<Interval> = parts
            .into_iter()
            .map(|p| if discrete { Self::round(p) } else { p })
            .filter(|p| !p.is_empty())
            .collect();
        parts.sort_by(|a, b| Interval::cmp_lower(&a.lower, &b.lower));
        let mut merged: Vec<Interval> = Vec::with_capacity(parts.len());
        for p in parts {
            match merged.last_mut() {
                Some(last) if Self::touches(discrete, last, &p) => {
                    if Interval::cmp_upper(&p.upper, &last.upper).is_gt() {
                        last.upper = p.upper;
                    }
                }
                _ => merged.push(p),
            }
        }
        IntervalSet {
            discrete,
            parts: merged,
        }
    }

    /// The integers in the interval, as an interval with closed integer bounds.
    fn round(i: Interval) -> Interval {
        let lower = i.lower.map(|b| {
            let n = if b.closed || !b.value.is_integer() {
                b.value.ceil()
            } else {
                b.value.ceil() + BigInt::one()
            };
            Bound {
                value: Number::from_int(n),
                closed: true,
            }
        });
        let upper = i.upper.map(|b| {
            let n = if b.closed || !b.value.is_integer() {
                b.value.floor()
            } else {
                b.value.floor() - BigInt::one()
            };
            Bound {
                value: Number::from_int(n),
                closed: true,
            }
        });
        Interval { lower, upper }
    }

    /// Whether `next`, which starts no earlier than `last`, overlaps it or leaves no number
    /// between them, so that their union is one interval.
    fn touches(discrete: bool, last: &Interval, next: &Interval) -> bool {
        let (Some(u), Some(l)) = (&last.upper, &next.lower) else {
            return true;
        };
        if discrete {
            return l.value <= Number::from_int(u.value.floor() + BigInt::one());
        }
        match l.value.cmp(&u.value) {
            Ordering::Less => true,
            Ordering::Equal => l.closed || u.closed,
            Ordering::Greater => false,
        }
    }

    pub fn parts(&self) -> &[Interval] {
        &self.parts
    }

    pub fn is_empty(&self) -> bool {
        self.parts.is_empty()
    }

    pub fn contains(&self, n: &Number) -> bool {
        self.parts.iter().any(|p| p.contains(n))
    }

    pub fn union(&self, other: &IntervalSet) -> IntervalSet {
        Self::from_intervals(
            self.discrete,
            self.parts.iter().chain(&other.parts).cloned(),
        )
    }

    pub fn intersect(&self, other: &IntervalSet) -> IntervalSet {
        Self::from_intervals(
            self.discrete,
            self.parts
                .iter()
                .flat_map(|a| other.parts.iter().map(|b| a.intersect(b))),
        )
    }

    pub fn intersect_interval(&self, interval: &Interval) -> IntervalSet {
        Self::from_intervals(
            self.discrete,
            self.parts.iter().map(|a| a.intersect(interval)),
        )
    }

    /// The numbers (integers, for a discrete set) not in the set.
    pub fn complement(&self) -> IntervalSet {
        let mut gaps = Vec::with_capacity(self.parts.len() + 1);
        let mut start: Option<Bound> = None;
        let mut open_start = true; // before the first part
        for p in &self.parts {
            if let Some(l) = &p.lower {
                gaps.push(Interval {
                    lower: if open_start { None } else { start.clone() },
                    upper: Some(Bound {
                        value: l.value.clone(),
                        closed: !l.closed,
                    }),
                });
            }
            open_start = false;
            start = p.upper.as_ref().map(|u| Bound {
                value: u.value.clone(),
                closed: !u.closed,
            });
            if p.upper.is_none() {
                // Nothing after an unbounded part.
                return Self::from_intervals(self.discrete, gaps);
            }
        }
        gaps.push(Interval {
            lower: if open_start { None } else { start },
            upper: None,
        });
        Self::from_intervals(self.discrete, gaps)
    }

    /// The numbers also in `other`, or those not in it when `negated`.
    pub fn restrict(&self, other: &IntervalSet, negated: bool) -> IntervalSet {
        if negated {
            self.difference(other)
        } else {
            self.intersect(other)
        }
    }

    pub fn difference(&self, other: &IntervalSet) -> IntervalSet {
        self.intersect(&other.complement())
    }

    pub fn without(&self, n: &Number) -> IntervalSet {
        self.difference(&Self::from_intervals(
            self.discrete,
            [Interval::point(n.clone())],
        ))
    }

    /// How many numbers the set has, `None` if infinitely many. A part of a continuous set
    /// that is not a point has infinitely many.
    pub fn count(&self) -> Option<BigInt> {
        let mut total = BigInt::from(0);
        for p in &self.parts {
            if self.discrete {
                let (l, u) = (p.lower.as_ref()?, p.upper.as_ref()?);
                total += u.value.floor() - l.value.floor() + BigInt::one();
            } else if p.is_point() {
                total += BigInt::one();
            } else {
                return None;
            }
        }
        Some(total)
    }

    /// The integers of a discrete set, or the points of a continuous set made of points. The
    /// bounds of the unbounded ends are walked from zero outwards, so the iterator is lazy
    /// enough for `take(n)`.
    pub fn numbers(&self) -> Box<dyn Iterator<Item = Number>> {
        let discrete = self.discrete;
        let parts = self.parts.clone();
        Box::new(
            parts
                .into_iter()
                .flat_map(move |p| -> Box<dyn Iterator<Item = Number>> {
                    if !discrete {
                        return Box::new(p.lower.into_iter().map(|b| b.value));
                    }
                    let lo = p.lower.map(|b| b.value.floor());
                    let hi = p.upper.map(|b| b.value.floor());
                    match (lo, hi) {
                        (Some(lo), Some(hi)) => Box::new(
                            std::iter::successors(Some(lo), |n| Some(n + BigInt::one()))
                                .take_while(move |n| *n <= hi)
                                .map(Number::from_int),
                        ),
                        (Some(lo), None) => Box::new(
                            std::iter::successors(Some(lo), |n| Some(n + BigInt::one()))
                                .map(Number::from_int),
                        ),
                        (None, Some(hi)) => Box::new(
                            std::iter::successors(Some(hi), |n| Some(n - BigInt::one()))
                                .map(Number::from_int),
                        ),
                        (None, None) => Box::new((0..).flat_map(|k: i64| {
                            let k = BigInt::from(k);
                            [k.clone(), -k - BigInt::one()]
                                .into_iter()
                                .map(Number::from_int)
                        })),
                    }
                }),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn n(i: i64) -> Number {
        Number::from(i)
    }

    fn iv(lo: Option<(i64, bool)>, hi: Option<(i64, bool)>) -> Interval {
        let b = |x: Option<(i64, bool)>| {
            x.map(|(v, closed)| Bound {
                value: n(v),
                closed,
            })
        };
        Interval {
            lower: b(lo),
            upper: b(hi),
        }
    }

    fn set(discrete: bool, parts: &[Interval]) -> IntervalSet {
        IntervalSet::from_intervals(discrete, parts.iter().cloned())
    }

    #[test]
    fn continuous_parts_merge_when_nothing_is_between_them() {
        let s = set(
            false,
            &[
                iv(Some((5, true)), Some((9, false))),
                iv(Some((0, true)), Some((5, false))),
            ],
        );
        assert_eq!(s.parts().len(), 1, "[0,5) and [5,9) are [0,9)");
        let t = set(
            false,
            &[
                iv(Some((0, true)), Some((5, false))),
                iv(Some((5, false)), Some((9, false))),
            ],
        );
        assert_eq!(t.parts().len(), 2, "5 is in neither");
        assert!(!t.contains(&n(5)) && t.contains(&n(4)) && t.contains(&n(6)));
    }

    #[test]
    fn discrete_sets_round_and_merge_neighbours() {
        let s = set(
            true,
            &[
                iv(Some((0, false)), Some((3, false))), // 1..2
                iv(Some((3, true)), Some((4, true))),
            ],
        );
        assert_eq!(s.parts().len(), 1);
        assert_eq!(s.count(), Some(BigInt::from(4)));
        assert!(!s.contains(&n(0)) && s.contains(&n(1)) && s.contains(&n(4)));
        assert!(set(true, &[iv(Some((1, false)), Some((2, false)))]).is_empty());
    }

    #[test]
    fn complement_and_difference() {
        let s = set(false, &[iv(Some((0, true)), Some((5, false)))]);
        let c = s.complement();
        assert!(
            c.contains(&n(-1)) && !c.contains(&n(0)) && !c.contains(&n(4)) && c.contains(&n(5))
        );
        assert_eq!(c.complement(), s);
        assert_eq!(
            IntervalSet::all(false).complement(),
            IntervalSet::empty(false)
        );
        assert_eq!(
            IntervalSet::empty(true).complement(),
            IntervalSet::all(true)
        );
        let d =
            IntervalSet::all(true).difference(&set(true, &[iv(Some((1, true)), Some((3, true)))]));
        assert_eq!(d.parts().len(), 2);
        assert!(d.contains(&n(0)) && !d.contains(&n(2)) && d.contains(&n(4)));
    }

    #[test]
    fn removing_a_point_splits_a_part() {
        let s = set(true, &[iv(Some((1, true)), Some((5, true)))]);
        let t = s.without(&n(3));
        assert_eq!(t.count(), Some(BigInt::from(4)));
        assert_eq!(
            t.numbers().map(|x| x.to_string()).collect::<Vec<_>>(),
            ["1", "2", "4", "5"]
        );
        let c = set(false, &[iv(Some((1, true)), Some((5, true)))]).without(&n(1));
        assert!(!c.contains(&n(1)) && c.count().is_none());
    }

    #[test]
    fn counting_and_walking_unbounded_sets() {
        let all = IntervalSet::all(true);
        assert!(all.count().is_none());
        let walked: Vec<String> = all.numbers().take(5).map(|x| x.to_string()).collect();
        assert_eq!(walked, ["0", "-1", "1", "-2", "2"]);
        let pts = set(false, &[Interval::point(n(2)), Interval::point(n(7))]);
        assert_eq!(pts.count(), Some(BigInt::from(2)));
    }

    #[test]
    fn intersection() {
        let a = set(false, &[iv(Some((0, true)), Some((10, true)))]);
        let b = set(
            false,
            &[iv(Some((5, false)), None), iv(None, Some((1, true)))],
        );
        let i = a.intersect(&b);
        assert_eq!(i.parts().len(), 2);
        assert!(i.contains(&n(1)) && !i.contains(&n(2)) && !i.contains(&n(5)) && i.contains(&n(6)));
    }
}

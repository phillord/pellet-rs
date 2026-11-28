//! Lengths and the counting that goes with the length facets (`xsd:length`, `xsd:minLength`,
//! `xsd:maxLength`) of the string, URI and binary datatypes.
//!
//! A range of such values is a set of lengths in every class of values (the string types, a
//! URI, a binary value), so complement, intersection and union of ranges are set operations on
//! the lengths. How many values a range has comes from how many values of each class there are
//! of each length, which a [`Cells`] table holds. Pellet throws `UnsupportedOperationException`
//! for these facets.

use num_traits::ToPrimitive;

use super::{DatatypeError, Value};

pub(super) const XSD: &str = "http://www.w3.org/2001/XMLSchema#";

/// No upper limit on a length. A facet that gives a bigger one is read as no limit, which only
/// matters for values of 2^64 characters.
pub(super) const INF: u64 = u64::MAX;

/// A number of values at or above this is as good as unbounded: no cardinality asks for more.
pub(super) const CAP: u128 = 1 << 64;

/// A set of lengths: sorted, disjoint intervals of consecutive lengths, both ends included.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct LengthSet(Vec<(u64, u64)>);

impl LengthSet {
    pub fn all() -> Self {
        LengthSet(vec![(0, INF)])
    }

    pub fn between(lo: u64, hi: u64) -> Self {
        LengthSet(if lo <= hi { vec![(lo, hi)] } else { vec![] })
    }

    pub fn contains(&self, n: u64) -> bool {
        self.0.iter().any(|&(lo, hi)| lo <= n && n <= hi)
    }

    /// Whether the whole of `lo..=hi` is in the set; the interval is one of a partition made by
    /// [`pieces`], so it is in the set or out of it altogether.
    pub fn contains_piece(&self, (lo, _): (u64, u64)) -> bool {
        self.contains(lo)
    }

    pub fn intervals(&self) -> &[(u64, u64)] {
        &self.0
    }

    pub fn intersect(&self, other: &LengthSet) -> LengthSet {
        let mut out = Vec::new();
        for &(a, b) in &self.0 {
            for &(c, d) in &other.0 {
                let (lo, hi) = (a.max(c), b.min(d));
                if lo <= hi {
                    out.push((lo, hi));
                }
            }
        }
        out.sort_unstable();
        LengthSet(out)
    }

    pub fn complement(&self) -> LengthSet {
        let mut out = Vec::new();
        let mut next = Some(0u64);
        for &(lo, hi) in &self.0 {
            if let Some(from) = next {
                if lo > from {
                    out.push((from, lo - 1));
                }
            }
            next = hi.checked_add(1).filter(|_| hi != INF);
        }
        if let Some(from) = next {
            out.push((from, INF));
        }
        LengthSet(out)
    }

    pub fn union(&self, other: &LengthSet) -> LengthSet {
        self.complement()
            .intersect(&other.complement())
            .complement()
    }
}

/// The lengths at which some set of a family starts or stops, as the intervals between them:
/// every set contains each interval or none of it.
pub(super) fn pieces<'a>(sets: impl Iterator<Item = &'a LengthSet>) -> Vec<(u64, u64)> {
    let mut starts = vec![0u64];
    for set in sets {
        for &(lo, hi) in set.intervals() {
            starts.push(lo);
            if hi != INF {
                starts.push(hi + 1);
            }
        }
    }
    starts.sort_unstable();
    starts.dedup();
    starts
        .iter()
        .enumerate()
        .map(|(i, &lo)| (lo, starts.get(i + 1).map_or(INF, |next| next - 1)))
        .collect()
}

/// How many values a range has.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Count {
    /// At most [`CAP`].
    Finite(u128),
    Infinite,
}

impl Count {
    pub fn at_least(self, n: usize) -> bool {
        match self {
            Count::Infinite => true,
            Count::Finite(c) => c >= n as u128,
        }
    }

    pub fn is_finite(self) -> bool {
        self != Count::Infinite
    }

    pub fn size(self) -> usize {
        match self {
            Count::Finite(c) => usize::try_from(c).unwrap_or(usize::MAX),
            Count::Infinite => usize::MAX,
        }
    }

    pub fn plus(self, other: Count) -> Count {
        match (self, other) {
            (Count::Finite(a), Count::Finite(b)) => Count::Finite((a + b).min(CAP)),
            _ => Count::Infinite,
        }
    }

    /// Without `n` of the values.
    pub fn less(self, n: usize) -> Count {
        match self {
            Count::Finite(c) => Count::Finite(c.saturating_sub(n as u128)),
            Count::Infinite => Count::Infinite,
        }
    }
}

/// How many values of one class there are of each length, up to the first length that has
/// [`CAP`] or more (and so does every longer one).
pub(super) struct Cells(Vec<u128>);

impl Cells {
    /// The table of `count`, which gives the number of values of each length and from some
    /// length on is [`CAP`] or more and does not fall again.
    pub fn build(count: impl Fn(u64) -> u128) -> Cells {
        let mut table = Vec::new();
        for n in 0.. {
            let c = count(n).min(CAP);
            table.push(c);
            if c >= CAP {
                break;
            }
            assert!(
                n < 10_000,
                "the counts of a class of values must reach the cap"
            );
        }
        Cells(table)
    }

    /// The number of values with lengths `lo..=hi`, at most [`CAP`].
    pub fn sum(&self, lo: u64, hi: u64) -> u128 {
        let mut total = 0u128;
        let mut n = lo;
        while n <= hi {
            let Some(&c) = self.0.get(n as usize) else {
                return CAP;
            };
            total += c;
            if total >= CAP {
                return CAP;
            }
            n += 1;
        }
        total
    }

    /// The values with a length in the set. A class has values of every long enough length, so
    /// an unbounded set has infinitely many.
    pub fn count(&self, lengths: &LengthSet) -> Count {
        lengths
            .intervals()
            .iter()
            .map(|&(lo, hi)| {
                if hi == INF {
                    Count::Infinite
                } else {
                    Count::Finite(self.sum(lo, hi))
                }
            })
            .fold(Count::Finite(0), Count::plus)
    }
}

/// The lengths a length facet allows, if `facet` is one. A length is a non-negative integer.
pub(super) fn length_facet(facet: &str, value: &Value) -> Result<Option<LengthSet>, DatatypeError> {
    let Some(name @ ("length" | "minLength" | "maxLength")) = facet.strip_prefix(XSD) else {
        return Ok(None);
    };
    let invalid = || DatatypeError::InvalidFacet {
        facet: facet.into(),
    };
    let Value::Real(n) = value else {
        return Err(invalid());
    };
    let n = n.to_integer().ok_or_else(invalid)?;
    if n.sign() == num_bigint::Sign::Minus {
        return Err(invalid());
    }
    let n = n.to_u64().unwrap_or(INF);
    Ok(Some(match name {
        "length" => LengthSet::between(n, n),
        "minLength" => LengthSet::between(n, INF),
        _ => LengthSet::between(0, n),
    }))
}

/// The strings of `n` characters over an alphabet, in order, as an iterator that never builds
/// them all.
pub(super) struct Strings {
    alphabet: Alphabet,
    index: Vec<usize>,
    done: bool,
}

/// Where the characters of the strings come from.
#[derive(Clone, Copy)]
pub(super) enum Alphabet {
    /// Every Unicode scalar value.
    All,
    /// The letters, digits and hyphen.
    Language,
    /// The 256 characters up to U+00FF, as octets.
    Octets,
}

impl Alphabet {
    fn len(self) -> usize {
        match self {
            Alphabet::All => 0x110000 - 0x800,
            Alphabet::Language => 63,
            Alphabet::Octets => 256,
        }
    }

    fn nth(self, i: usize) -> char {
        match self {
            Alphabet::All => {
                let scalar = if i < 0xD800 { i } else { i + 0x800 };
                char::from_u32(scalar as u32).expect("not a surrogate")
            }
            Alphabet::Octets => i as u8 as char,
            Alphabet::Language => {
                b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-"[i] as char
            }
        }
    }
}

impl Strings {
    pub fn new(alphabet: Alphabet, n: usize) -> Strings {
        Strings {
            alphabet,
            index: vec![0; n],
            done: false,
        }
    }
}

impl Iterator for Strings {
    type Item = String;

    fn next(&mut self) -> Option<String> {
        if self.done {
            return None;
        }
        let out = self.index.iter().map(|&i| self.alphabet.nth(i)).collect();
        // Count up in base `alphabet.len()`, the last character fastest.
        self.done = true;
        for digit in self.index.iter_mut().rev() {
            *digit += 1;
            if *digit < self.alphabet.len() {
                self.done = false;
                break;
            }
            *digit = 0;
        }
        Some(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn length_sets() {
        let s = LengthSet::between(2, 5);
        let c = s.complement();
        assert_eq!(c.intervals(), &[(0, 1), (6, INF)]);
        assert_eq!(c.complement(), s);
        assert_eq!(LengthSet::all().complement().intervals(), &[]);
        assert_eq!(
            s.union(&LengthSet::between(7, 7)).intervals(),
            &[(2, 5), (7, 7)]
        );
        assert_eq!(
            s.intersect(&LengthSet::between(4, INF)).intervals(),
            &[(4, 5)]
        );
        assert_eq!(
            pieces([&s, &LengthSet::between(0, 0)].into_iter()),
            vec![(0, 0), (1, 1), (2, 5), (6, INF)]
        );
    }

    #[test]
    fn strings_are_listed_in_order() {
        let all: Vec<String> = Strings::new(Alphabet::Language, 1).collect();
        assert_eq!(all.len(), 63);
        assert_eq!(Strings::new(Alphabet::Language, 0).count(), 1);
        assert_eq!(Strings::new(Alphabet::Language, 2).count(), 63 * 63);
        assert_eq!(Strings::new(Alphabet::All, 1).count(), 0x110000 - 0x800);
    }
}

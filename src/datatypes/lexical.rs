//! `xsd:anyURI`, `xsd:duration`, `xsd:hexBinary` and `xsd:base64Binary` (Pellet `XSDAnyURI`,
//! `XSDDuration`; Pellet has no binary types). A literal is the value of its lexical form,
//! written in one canonical way, so that literals of one value are equal.
//!
//! The range of a duration has no facets and is all infinite ([`InfiniteRange`]). The others have
//! the length facets (Pellet throws on them): a range is a set of lengths ([`LengthRange`]), in
//! characters for a URI and in octets for binary data, as in XSD.

use std::any::Any;
use std::collections::HashSet;
use std::sync::{Arc, OnceLock};

use super::infinite::InfiniteRange;
use super::length::{length_facet, Alphabet, Cells, Count, LengthSet, Strings, CAP};
use super::number::Number;
use super::range::{same_type, union_excluded};
use super::reasoner::Datatype;
use super::{DatatypeError, Restricted, Value};
use crate::terms::{DatatypeId, Literal};

/// The datatypes of this module, by the local name in the XSD namespace.
#[derive(Clone, Copy, Debug)]
pub(super) enum Lexical {
    AnyUri,
    Duration,
    HexBinary,
    Base64Binary,
}

impl Lexical {
    pub const ALL: [(&'static str, Lexical); 4] = [
        ("anyURI", Lexical::AnyUri),
        ("duration", Lexical::Duration),
        ("hexBinary", Lexical::HexBinary),
        ("base64Binary", Lexical::Base64Binary),
    ];

    /// The canonical form of the value of a lexical form, `None` if it is not one.
    fn canonical(self, lexical: &str) -> Option<String> {
        match self {
            Lexical::AnyUri => canonical_uri(lexical),
            Lexical::Duration => canonical_duration(lexical),
            Lexical::HexBinary => hex_bytes(lexical.trim()).map(|b| hex(&b)),
            Lexical::Base64Binary => base64_bytes(lexical).map(|b| hex(&b)),
        }
    }
}

/// A datatype of this module, a primitive one.
pub(super) struct LexicalType {
    pub kind: Lexical,
    pub id: DatatypeId,
}

impl Datatype for LexicalType {
    // Pellet has no binary types, so it finds nothing wrong with their literals.
    fn ill_typed_is_inconsistent(&self) -> bool {
        matches!(self.kind, Lexical::AnyUri | Lexical::Duration)
    }

    fn primitive(&self) -> DatatypeId {
        self.id
    }

    fn value(&self, literal: &Literal) -> Result<Value, DatatypeError> {
        self.kind
            .canonical(&literal.lexical)
            .map(|form| Value::Canonical {
                datatype: self.id,
                form: form.into(),
            })
            .ok_or_else(|| DatatypeError::InvalidLiteral {
                datatype: self.id,
                lexical: literal.lexical.clone(),
            })
    }

    fn range(&self) -> Arc<dyn Restricted> {
        match self.kind {
            Lexical::Duration => InfiniteRange::all(self.id),
            kind => Arc::new(LengthRange {
                datatype: self.id,
                kind,
                lengths: LengthSet::all(),
                excluded: HashSet::new(),
            }),
        }
    }
}

impl Lexical {
    /// The length of a value, given its canonical form: characters of a URI, octets of binary
    /// data (the form is two hex digits an octet).
    fn length(self, form: &str) -> u64 {
        match self {
            Lexical::AnyUri => form.chars().count() as u64,
            _ => form.len() as u64 / 2,
        }
    }

    /// How many values there are of each length.
    fn cells(self) -> &'static Cells {
        static URI: OnceLock<Cells> = OnceLock::new();
        static OCTETS: OnceLock<Cells> = OnceLock::new();
        match self {
            Lexical::AnyUri => URI.get_or_init(|| Cells::build(uri_count)),
            _ => OCTETS.get_or_init(|| {
                Cells::build(|n| {
                    u32::try_from(n)
                        .ok()
                        .and_then(|n| 256u128.checked_pow(n))
                        .unwrap_or(CAP)
                })
            }),
        }
    }

    /// The value of every string of `n` characters (octets) that is one, as a canonical form.
    fn forms(self, n: u64) -> Box<dyn Iterator<Item = String>> {
        let n = n as usize;
        match self {
            Lexical::AnyUri => Box::new(
                Strings::new(Alphabet::All, n).filter(|s| canonical_uri(s).as_deref() == Some(s)),
            ),
            _ => Box::new(
                Strings::new(Alphabet::Octets, n)
                    .map(|s| s.chars().map(|c| format!("{:02X}", c as u32)).collect()),
            ),
        }
    }
}

/// How many `xsd:anyURI` values have `n` characters: the strings [`canonical_uri`] takes whole.
fn uri_count(n: u64) -> u128 {
    if n == 0 {
        return 1;
    }
    // How many characters there are of the kinds it tells apart.
    let (mut plain, mut white) = (0u128, 0u128);
    for c in (0..0x110000).filter_map(char::from_u32) {
        let bad = c.is_ascii_control() || " <>\"{}|\\^`%#".contains(c);
        match (bad, c.is_whitespace()) {
            (false, false) => plain += 1,
            (false, true) => white += 1,
            _ => {}
        }
    }
    // States: the hex digits still to come (0 to 2), a `#` seen, a white space last.
    let index = |pending: usize, hash: bool, space: bool| {
        (pending * 2 + hash as usize) * 2 + space as usize
    };
    let mut now = [0u128; 12];
    now[index(0, false, false)] = plain;
    now[index(2, false, false)] = 1;
    now[index(0, true, false)] = 1;
    for _ in 1..n {
        let mut next = [0u128; 12];
        for hash in [false, true] {
            for space in [false, true] {
                let here = now[index(0, hash, space)];
                next[index(0, hash, false)] += here * plain;
                next[index(0, hash, true)] += here * white;
                next[index(2, hash, false)] += here;
                if !hash {
                    next[index(0, true, false)] += here;
                }
                next[index(1, hash, false)] += now[index(2, hash, space)] * 22;
                next[index(0, hash, false)] += now[index(1, hash, space)] * 22;
            }
        }
        now = next;
    }
    [false, true]
        .iter()
        .map(|&hash| now[index(0, hash, false)])
        .sum()
}

/// A set of the values of a URI or binary datatype by their lengths, less some excluded values.
#[derive(Clone, Debug)]
struct LengthRange {
    datatype: DatatypeId,
    kind: Lexical,
    lengths: LengthSet,
    excluded: HashSet<Value>,
}

impl LengthRange {
    fn with(&self, lengths: LengthSet, excluded: HashSet<Value>) -> Arc<dyn Restricted> {
        Arc::new(LengthRange {
            lengths,
            excluded,
            ..self.clone()
        })
    }

    fn count(&self) -> Count {
        let total = self.kind.cells().count(&self.lengths);
        total.less(self.excluded.iter().filter(|v| self.in_lengths(v)).count())
    }

    fn in_lengths(&self, value: &Value) -> bool {
        match value {
            Value::Canonical { datatype, form } => {
                *datatype == self.datatype && self.lengths.contains(self.kind.length(form))
            }
            _ => false,
        }
    }
}

impl Restricted for LengthRange {
    fn primitive(&self) -> DatatypeId {
        self.datatype
    }

    fn contains(&self, value: &Value) -> bool {
        self.in_lengths(value) && !self.excluded.contains(value)
    }

    fn contains_at_least(&self, n: usize) -> bool {
        n == 0 || self.count().at_least(n)
    }

    fn is_finite(&self) -> bool {
        self.count().is_finite()
    }

    fn is_enumerable(&self) -> bool {
        self.is_finite()
    }

    fn size(&self) -> usize {
        self.count().size()
    }

    fn values(&self) -> Box<dyn Iterator<Item = Value>> {
        assert!(self.is_finite(), "an infinite range is not enumerable");
        let (kind, datatype, excluded) = (self.kind, self.datatype, self.excluded.clone());
        // Lazily: a range with a huge `maxLength` is finite, with far too many lengths to list.
        let lengths = self.lengths.intervals().to_vec();
        Box::new(
            lengths
                .into_iter()
                .flat_map(|(lo, hi)| lo..=hi)
                .flat_map(move |n| kind.forms(n))
                .map(move |form| Value::Canonical {
                    datatype,
                    form: form.into(),
                })
                .filter(move |v| !excluded.contains(v)),
        )
    }

    fn apply_facet(
        &self,
        facet: &str,
        value: &Value,
    ) -> Result<Arc<dyn Restricted>, DatatypeError> {
        match length_facet(facet, value)? {
            Some(lengths) => Ok(self.with(self.lengths.intersect(&lengths), self.excluded.clone())),
            None => Err(DatatypeError::Unsupported(
                "a facet but a length on a URI or binary datatype",
            )),
        }
    }

    fn intersect(&self, other: &dyn Restricted, negated: bool) -> Arc<dyn Restricted> {
        let o = same_type::<Self>(other);
        debug_assert!(!negated || o.excluded.is_empty());
        let mut excluded = self.excluded.clone();
        let theirs = if negated {
            o.lengths.complement()
        } else {
            excluded.extend(o.excluded.iter().cloned());
            o.lengths.clone()
        };
        self.with(self.lengths.intersect(&theirs), excluded)
    }

    fn exclude(&self, values: &[Value]) -> Arc<dyn Restricted> {
        let mut excluded = self.excluded.clone();
        excluded.extend(values.iter().cloned());
        self.with(self.lengths.clone(), excluded)
    }

    fn union(&self, other: &dyn Restricted) -> Arc<dyn Restricted> {
        let o = same_type::<Self>(other);
        let excluded = union_excluded((self, &self.excluded), (o, &o.excluded));
        self.with(self.lengths.union(&o.lengths), excluded)
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

/// An `xsd:anyURI`: Pellet accepts what `java.net.URI` does. Here, no space, control or
/// delimiter characters that RFC 2396 excludes and well-formed `%` escapes. The value is the
/// trimmed text. Pellet also removes dot segments (`java.net.URI.normalize`); here the value is
/// the string, as in XSD (docs/architecture.md, 15.4).
fn canonical_uri(lexical: &str) -> Option<String> {
    let s = lexical.trim();
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'%' => {
                let hex2 = bytes.get(i + 1..i + 3)?;
                if !hex2.iter().all(u8::is_ascii_hexdigit) {
                    return None;
                }
                i += 3;
                continue;
            }
            b' ' | b'<' | b'>' | b'"' | b'{' | b'}' | b'|' | b'\\' | b'^' | b'`' => return None,
            b if b.is_ascii_control() => return None,
            _ => {}
        }
        i += 1;
    }
    // At most one fragment separator.
    if s.matches('#').count() > 1 {
        return None;
    }
    Some(s.to_owned())
}

/// `-?PnYnMnDTnHnMnS`: the value is the months and the seconds, which are independent
/// (`P1Y` is `P12M`, `PT60S` is `PT1M`, but `P1M` is not `P30D`).
fn canonical_duration(lexical: &str) -> Option<String> {
    let s = lexical.trim();
    let (negative, s) = match s.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, s),
    };
    let s = s.strip_prefix('P')?;
    let (date, time) = match s.split_once('T') {
        Some((_, "")) => return None,
        Some((d, t)) => (d, t),
        None => (s, ""),
    };
    let date = duration_parts(date, "YMD")?;
    let time = duration_parts(time, "HMS")?;
    if date.is_empty() && time.is_empty() {
        return None;
    }
    // Each part adds its number times the size of its unit, in months or in seconds.
    let (mut months, mut seconds) = (Number::from_int(0), Number::from_int(0));
    type Part<'a> = (&'a [(char, Number)], [(char, i64); 3], bool);
    let units: [Part; 2] = [
        (&date, [('Y', 12), ('M', 1), ('D', 86400)], true),
        (&time, [('H', 3600), ('M', 60), ('S', 1)], false),
    ];
    for (parts, scale, is_date) in units {
        for (letter, n) in parts {
            let (_, k) = scale.iter().find(|(l, _)| l == letter)?;
            let v = Number::new(n.numerator() * k, n.denominator().clone())?;
            // In the date part only `D` is seconds; `Y` and `M` are months.
            if is_date && *letter != 'D' {
                months = months.add(&v);
            } else {
                seconds = seconds.add(&v);
            }
        }
    }
    if negative {
        months = months.neg();
        seconds = seconds.neg();
    }
    Some(format!("{months}M{seconds}"))
}

/// The numbers and letters of `3Y2M`, the letters in the order of `letters` and each at most
/// once. Only the seconds may have a fraction.
fn duration_parts(mut s: &str, letters: &str) -> Option<Vec<(char, Number)>> {
    let mut out = Vec::new();
    let mut next = 0;
    while !s.is_empty() {
        let end = s.find(|c: char| c.is_ascii_alphabetic())?;
        let letter = s[end..].chars().next()?;
        let pos = letters.find(letter)?;
        let number = &s[..end];
        let plain = !number.is_empty() && number.bytes().all(|b| b.is_ascii_digit());
        let fraction = letter == 'S'
            && number.split_once('.').is_some_and(|(i, f)| {
                [i, f]
                    .iter()
                    .all(|t| !t.is_empty() && t.bytes().all(|b| b.is_ascii_digit()))
            });
        if pos < next || !(plain || fraction) {
            return None;
        }
        next = pos + 1;
        out.push((letter, Number::parse_decimal(number)?));
        s = &s[end + 1..];
    }
    Some(out)
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02X}")).collect()
}

/// `xsd:hexBinary`: an even number of hex digits.
fn hex_bytes(s: &str) -> Option<Vec<u8>> {
    // The digits are checked here: `from_str_radix` also takes a sign.
    if !s.len().is_multiple_of(2) || !s.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    s.as_bytes()
        .chunks(2)
        .map(|p| u8::from_str_radix(std::str::from_utf8(p).ok()?, 16).ok())
        .collect()
}

/// `xsd:base64Binary`: base64 in groups of four, with padding, and spaces allowed anywhere
/// between the characters. In the last group the bits the padding leaves over must be zero,
/// so that a value has one lexical form up to spaces.
fn base64_bytes(s: &str) -> Option<Vec<u8>> {
    let chars: Vec<u8> = s.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
    if !chars.len().is_multiple_of(4) {
        return None;
    }
    let sextet = |b: u8| -> Option<u32> {
        match b {
            b'A'..=b'Z' => Some((b - b'A') as u32),
            b'a'..=b'z' => Some((b - b'a') as u32 + 26),
            b'0'..=b'9' => Some((b - b'0') as u32 + 52),
            b'+' => Some(62),
            b'/' => Some(63),
            _ => None,
        }
    };
    let mut out = Vec::new();
    let groups = chars.len() / 4;
    for (i, g) in chars.chunks(4).enumerate() {
        let pad = g.iter().rev().take_while(|&&b| b == b'=').count();
        if pad > 2 || (pad > 0 && i + 1 != groups) {
            return None;
        }
        let mut bits = 0u32;
        for &b in &g[..4 - pad] {
            bits = bits << 6 | sextet(b)?;
        }
        let left_over = [0, 2, 4][pad];
        if bits & ((1 << left_over) - 1) != 0 {
            return None;
        }
        bits <<= 6 * pad as u32;
        let triple = [(bits >> 16) as u8, (bits >> 8) as u8, bits as u8];
        out.extend_from_slice(&triple[..3 - pad]);
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn same(kind: Lexical, a: &str, b: &str) -> bool {
        kind.canonical(a).unwrap() == kind.canonical(b).unwrap()
    }

    #[test]
    fn durations_are_months_and_seconds() {
        let d = Lexical::Duration;
        assert!(same(d, "P1Y", "P12M"));
        assert!(same(d, "PT60S", "PT1M"));
        assert!(same(d, "P1DT1H", "PT25H"));
        assert!(same(d, "-P0D", "PT0S"));
        assert!(same(d, "PT1.50S", "PT1.5S"));
        assert!(!same(d, "P1M", "P30D"));
        assert!(!same(d, "P1M", "PT1M"));
        assert!(!same(d, "P1D", "-P1D"));
        for bad in [
            "", "P", "PT", "P1", "1Y", "P1Y2", "P1M1Y", "P1DT", "PT1.S", "P1.5Y", "P-1Y",
        ] {
            assert!(d.canonical(bad).is_none(), "{bad}");
        }
    }

    #[test]
    fn binary_values() {
        assert!(same(Lexical::HexBinary, "0aFF", "0AFf"));
        assert!(Lexical::HexBinary.canonical("0aF").is_none());
        assert!(Lexical::HexBinary.canonical("0g").is_none());
        assert!(Lexical::HexBinary.canonical("+F").is_none());
        assert!(Lexical::HexBinary.canonical("").is_some());
        assert!(same(Lexical::Base64Binary, "SGVsbG8=", "SGVs bG8="));
        assert_eq!(
            Lexical::Base64Binary.canonical("SGVsbG8=").unwrap(),
            "48656C6C6F"
        );
        // The same bytes as hex.
        assert!(same(Lexical::Base64Binary, "SGVsbG8=", "SGVsbG8="));
        assert!(
            Lexical::Base64Binary.canonical("SGVsbG9=").is_none(),
            "stray bits"
        );
        assert!(Lexical::Base64Binary.canonical("SGVsbG8").is_none());
        assert!(Lexical::Base64Binary.canonical("=GVs").is_none());
        assert!(Lexical::Base64Binary.canonical("").is_some());
    }

    #[test]
    fn uris() {
        assert!(same(
            Lexical::AnyUri,
            " http://example.org/a ",
            "http://example.org/a"
        ));
        assert!(Lexical::AnyUri.canonical("").is_some());
        assert!(Lexical::AnyUri.canonical("a b").is_none());
        assert!(Lexical::AnyUri.canonical("http://x/%zz").is_none());
        assert!(Lexical::AnyUri.canonical("a#b#c").is_none());
    }
}

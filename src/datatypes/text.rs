//! `rdf:PlainLiteral`, `xsd:string` and the string types derived from it (Pellet `RDFPlainLiteral`,
//! `XSDString`, `XSDNormalizedString`, `XSDToken`, `XSDLanguage`, `XSDNMToken`, `XSDName`,
//! `XSDNCName`, `RestrictedTextDatatype`) and the datatypes the reasoner does not know (Pellet
//! `InfiniteNamedDatatype`).
//!
//! Pellet's ranges of text never record that a negated restriction removes values; these do.
//! Pellet throws on every facet of text; here `xsd:length`, `xsd:minLength`, `xsd:maxLength` and
//! `rdf:langRange` work and `xsd:pattern` is declined (it would need regular languages that can
//! be intersected, complemented and counted).
//!
//! The string types nest in a chain, `xsd:language` in `xsd:NCName` in `xsd:Name` in
//! `xsd:NMTOKEN` in `xsd:token` in `xsd:normalizedString` in `xsd:string`, so the untagged
//! strings fall into seven [`Level`]s, the strings of one type but not of the next smaller. Every
//! level has infinitely many strings, so a range is a set of levels, and complement and
//! intersection of the string types are set operations on them (Pellet keeps a regular
//! expression per type and never complements). With the length facets a range is a Boolean
//! combination ([`Set`]) of the levels, the lengths and the language ranges it was made from, and
//! it is counted by cutting the literals into cells that each such set contains or not: a string
//! type of one length, or the tags a range of languages cuts out of all of them.

use std::any::Any;
use std::collections::HashSet;
use std::sync::{Arc, OnceLock};

use super::length::{length_facet, pieces, Alphabet, Cells, Count, LengthSet, Strings, CAP, XSD};
use super::reasoner::Datatype;
use super::{DatatypeError, Restricted, Value};
use crate::terms::{DatatypeId, Literal};

/// How narrow a string type is: the strings that are in it and not in the next narrower one.
type Level = u8;
const STRING: Level = 0;
const NORMALIZED: Level = 1;
const TOKEN: Level = 2;
const NMTOKEN: Level = 3;
const NAME: Level = 4;
const NCNAME: Level = 5;
const LANGUAGE: Level = 6;
/// The levels of a set: bit `n` for level `n`.
const ALL_LEVELS: u8 = 0b111_1111;
const RDF_LANG_RANGE: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#langRange";

/// The set of levels of the strings of a type whose widest level is `from`.
fn levels_from(from: Level) -> u8 {
    (ALL_LEVELS >> from) << from
}

/// XML 1.0 (fifth edition) NameStartChar.
fn is_name_start(c: char) -> bool {
    matches!(c, ':' | 'A'..='Z' | '_' | 'a'..='z'
        | '\u{C0}'..='\u{D6}' | '\u{D8}'..='\u{F6}' | '\u{F8}'..='\u{2FF}'
        | '\u{370}'..='\u{37D}' | '\u{37F}'..='\u{1FFF}' | '\u{200C}'..='\u{200D}'
        | '\u{2070}'..='\u{218F}' | '\u{2C00}'..='\u{2FEF}' | '\u{3001}'..='\u{D7FF}'
        | '\u{F900}'..='\u{FDCF}' | '\u{FDF0}'..='\u{FFFD}' | '\u{10000}'..='\u{EFFFF}')
}

/// XML 1.0 (fifth edition) NameChar.
fn is_name_char(c: char) -> bool {
    is_name_start(c)
        || matches!(c, '-' | '.' | '0'..='9' | '\u{B7}' | '\u{300}'..='\u{36F}'
            | '\u{203F}'..='\u{2040}')
}

/// The widest type of the chain a string is in, as its level.
fn level_of(s: &str) -> Level {
    if s.contains(['\t', '\r', '\n']) {
        return STRING;
    }
    if s.starts_with(' ') || s.ends_with(' ') || s.contains("  ") {
        return NORMALIZED;
    }
    if s.is_empty() || !s.chars().all(is_name_char) {
        return TOKEN;
    }
    if !s.chars().next().is_some_and(is_name_start) {
        return NMTOKEN;
    }
    if s.contains(':') {
        return NAME;
    }
    if is_language(s) {
        LANGUAGE
    } else {
        NCNAME
    }
}

/// `[a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})*`.
fn is_language(s: &str) -> bool {
    let mut parts = s.split('-');
    let part = |p: &str, alnum: bool| {
        (1..=8).contains(&p.len())
            && p.bytes()
                .all(|b| b.is_ascii_alphabetic() || (alnum && b.is_ascii_digit()))
    };
    parts.next().is_some_and(|p| part(p, false)) && parts.all(|p| part(p, true))
}

/// What happens to the white space of a literal before it is a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum WhiteSpace {
    Preserve,
    /// Tabs and line ends become spaces.
    Replace,
    /// As `Replace`, and runs of spaces become one, with none at either end.
    Collapse,
}

impl WhiteSpace {
    fn apply(self, s: &str) -> String {
        match self {
            WhiteSpace::Preserve => s.to_owned(),
            WhiteSpace::Replace => s.replace(['\t', '\r', '\n'], " "),
            WhiteSpace::Collapse => s
                .split([' ', '\t', '\r', '\n'])
                .filter(|w| !w.is_empty())
                .collect::<Vec<_>>()
                .join(" "),
        }
    }
}

/// `rdf:PlainLiteral` (with language tags), `xsd:string` (without) or a string type derived from
/// `xsd:string`.
pub(super) struct PlainText {
    /// `rdf:PlainLiteral`, which is the primitive datatype of all of them.
    pub plain: DatatypeId,
    /// This datatype.
    pub name: DatatypeId,
    pub tagged: bool,
    /// The widest [`Level`] of its strings.
    from: Level,
    white_space: WhiteSpace,
}

impl PlainText {
    pub fn plain_literal(plain: DatatypeId) -> Self {
        PlainText {
            plain,
            name: plain,
            tagged: true,
            from: STRING,
            white_space: WhiteSpace::Preserve,
        }
    }

    /// `xsd:string` and the string types derived from it: the local names in the XSD namespace
    /// with their widest levels.
    pub const DERIVED: [(&'static str, Level); 7] = [
        ("string", STRING),
        ("normalizedString", NORMALIZED),
        ("token", TOKEN),
        ("NMTOKEN", NMTOKEN),
        ("Name", NAME),
        ("NCName", NCNAME),
        ("language", LANGUAGE),
    ];

    pub fn derived(plain: DatatypeId, name: DatatypeId, from: Level) -> Self {
        PlainText {
            plain,
            name,
            tagged: false,
            from,
            white_space: match from {
                STRING => WhiteSpace::Preserve,
                NORMALIZED => WhiteSpace::Replace,
                _ => WhiteSpace::Collapse,
            },
        }
    }
}

impl Datatype for PlainText {
    fn primitive(&self) -> DatatypeId {
        self.plain
    }

    fn value(&self, literal: &Literal) -> Result<Value, DatatypeError> {
        let lang = if self.tagged { &literal.lang } else { "" };
        let lexical = self.white_space.apply(&literal.lexical);
        if level_of(&lexical) < self.from {
            return Err(DatatypeError::InvalidLiteral {
                datatype: self.name,
                lexical: literal.lexical.clone(),
            });
        }
        Ok(Value::Text {
            lexical: lexical.into(),
            lang: lang.into(),
        })
    }

    fn range(&self) -> Arc<dyn Restricted> {
        let untagged = Set::Untagged(levels_from(self.from));
        let set = if self.tagged {
            Set::Or(Arc::new(untagged), Arc::new(Set::Tagged))
        } else {
            untagged
        };
        Arc::new(TextRange {
            primitive: self.plain,
            has_tags: self.tagged,
            set: Arc::new(set),
            excluded: HashSet::new(),
        })
    }
}

/// How many characters there are of each kind that decides a string's level.
struct CharKinds {
    /// All Unicode scalar values.
    all: u128,
    /// Name start characters but the colon.
    start: u128,
    /// Name characters that do not start a name.
    extra: u128,
}

fn char_kinds() -> &'static CharKinds {
    static KINDS: OnceLock<CharKinds> = OnceLock::new();
    KINDS.get_or_init(|| {
        let mut k = CharKinds {
            all: 0,
            start: 0,
            extra: 0,
        };
        for c in (0..0x110000).filter_map(char::from_u32) {
            k.all += 1;
            if is_name_start(c) && c != ':' {
                k.start += 1;
            } else if is_name_char(c) && !is_name_start(c) {
                k.extra += 1;
            }
        }
        k
    })
}

/// How many strings of `n` characters are `xsd:language` (and no other level).
fn language_count(n: u64) -> u128 {
    let n = n as usize;
    let cap = |x: u128| x.min(CAP);
    // `rest[m]`: the ways to write m characters as hyphen-separated subtags, none or more.
    let mut rest = vec![0u128; n + 1];
    rest[0] = 1;
    for m in 1..=n {
        rest[m] = cap((1..=8usize)
            .filter(|k| m > *k)
            .map(|k| 62u128.pow(k as u32) * rest[m - 1 - k])
            .sum());
    }
    cap((1..=8usize)
        .filter(|&k| k <= n)
        .map(|k| 52u128.pow(k as u32) * rest[n - k])
        .sum())
}

/// How many strings of `n` characters are in `level` and no narrower one, at most [`CAP`].
fn level_count(level: Level, n: u64) -> u128 {
    if level == LANGUAGE {
        return language_count(n);
    }
    if n == 0 {
        // The empty string is a token and no name.
        return u128::from(level == TOKEN);
    }
    // Beyond six characters every level but the last has more than 2^64 strings, and the
    // powers below no longer fit.
    let Ok(n @ 1..=6) = u32::try_from(n) else {
        return CAP;
    };
    let k = char_kinds();
    let (all, start, extra) = (k.all, k.start, k.extra);
    let (no_white, non_space, name) = (all - 3, all - 4, start + extra);
    // Strings of no tab or line end, no space at either end and no two together.
    let (mut ends_plain, mut ends_space) = (non_space, 0u128);
    for _ in 1..n {
        (ends_plain, ends_space) = ((ends_plain + ends_space) * non_space, ends_plain);
    }
    let tokens = ends_plain;
    // Names are the strings of name characters, those of `start + 1` that start a name (the
    // colon is one) and `name + 1` that continue it.
    let count = match level {
        STRING => all.pow(n) - no_white.pow(n),
        NORMALIZED => no_white.pow(n) - tokens,
        TOKEN => tokens - (name + 1).pow(n),
        NMTOKEN => extra * (name + 1).pow(n - 1),
        NAME => (start + 1) * (name + 1).pow(n - 1) - start * name.pow(n - 1),
        NCNAME => start * name.pow(n - 1) - language_count(u64::from(n)),
        _ => unreachable!("a level"),
    };
    count.min(CAP)
}

/// The counts of every level of untagged strings.
fn level_cells(level: Level) -> &'static Cells {
    static CELLS: OnceLock<Vec<Cells>> = OnceLock::new();
    &CELLS.get_or_init(|| {
        (0..=LANGUAGE)
            .map(|l| Cells::build(|n| level_count(l, n)))
            .collect()
    })[level as usize]
}

/// Whether a language tag is in a language range (RFC 4647 basic filtering). Both are in lower
/// case; the range is `*` or a tag's first subtags.
fn tag_matches(tag: &str, range: &str) -> bool {
    range == "*"
        || tag == range
        || tag
            .strip_prefix(range)
            .is_some_and(|rest| rest.starts_with('-'))
}

/// `*` or `[a-z]{1,8}(-[a-z0-9]{1,8})*` (RFC 4647 section 2.1), in lower case.
fn language_range(range: &str) -> Option<String> {
    let range = range.to_ascii_lowercase();
    (range == "*" || is_language(&range)).then_some(range)
}

/// Where a literal, or a lot of them, is among the sets of literals.
#[derive(Clone, Copy)]
enum Class<'a> {
    /// A string without a language tag, of this level.
    Untagged(Level),
    /// A string with this tag, or, to the sets it is a stand-in for, any tag that is in the same
    /// language ranges.
    Tagged(&'a str),
}

/// A set of plain literals as a Boolean combination of the things a datatype or facet says
/// about them.
#[derive(Clone, Debug)]
enum Set {
    /// The strings without a language tag in some levels.
    Untagged(u8),
    /// The literals with a language tag.
    Tagged,
    /// The literals whose string has one of the lengths.
    Length(LengthSet),
    /// The literals whose tag is in a language range.
    Lang(Box<str>),
    And(Arc<Set>, Arc<Set>),
    Or(Arc<Set>, Arc<Set>),
    Not(Arc<Set>),
}

impl Set {
    /// Whether a literal of a class and with a string of the lengths (a piece, see
    /// [`pieces`]) is in the set.
    fn holds(&self, class: Class, len: (u64, u64)) -> bool {
        match (self, class) {
            (Set::Untagged(levels), Class::Untagged(l)) => levels & (1 << l) != 0,
            (Set::Tagged, Class::Tagged(_)) => true,
            (Set::Length(set), _) => set.contains_piece(len),
            (Set::Lang(range), Class::Tagged(tag)) => tag_matches(tag, range),
            (Set::And(a, b), _) => a.holds(class, len) && b.holds(class, len),
            (Set::Or(a, b), _) => a.holds(class, len) || b.holds(class, len),
            (Set::Not(a), _) => !a.holds(class, len),
            _ => false,
        }
    }

    /// The lengths and language ranges the set is made of.
    fn parts<'a>(&'a self, lengths: &mut Vec<&'a LengthSet>, ranges: &mut Vec<&'a str>) {
        match self {
            Set::Length(set) => lengths.push(set),
            Set::Lang(range) if &**range != "*" && !ranges.contains(&&**range) => {
                ranges.push(range)
            }
            Set::And(a, b) | Set::Or(a, b) => {
                a.parts(lengths, ranges);
                b.parts(lengths, ranges);
            }
            Set::Not(a) => a.parts(lengths, ranges),
            _ => {}
        }
    }

    /// The cells that cut the plain literals so that each is in the set or out of it
    /// altogether: a string type, the tags that no language range tells apart, and the lengths
    /// that no length facet does, and which of them are in the set.
    fn cells(&self) -> Vec<(Class<'_>, (u64, u64))> {
        let (mut lengths, mut ranges) = (Vec::new(), Vec::new());
        self.parts(&mut lengths, &mut ranges);
        // The tags under a range and no deeper one; the first is the tags under none.
        let mut tags = vec![""];
        tags.extend(ranges);
        let mut cells = Vec::new();
        for piece in pieces(lengths.into_iter()) {
            let classes = (0..=LANGUAGE)
                .map(Class::Untagged)
                .chain(tags.iter().map(|t| Class::Tagged(t)));
            cells.extend(
                classes
                    .filter(|&c| self.holds(c, piece))
                    .map(|c| (c, piece)),
            );
        }
        cells
    }

    fn holds_value(&self, value: &Value) -> bool {
        let Value::Text { lexical, lang } = value else {
            return false;
        };
        let n = lexical.chars().count() as u64;
        let class = if lang.is_empty() {
            Class::Untagged(level_of(lexical))
        } else {
            Class::Tagged(lang)
        };
        self.holds(class, (n, n))
    }
}

/// A set of plain literals, less some excluded values.
#[derive(Clone, Debug)]
struct TextRange {
    primitive: DatatypeId,
    /// Whether the datatype has language tags (`rdf:PlainLiteral`), so `rdf:langRange` applies.
    has_tags: bool,
    set: Arc<Set>,
    excluded: HashSet<Value>,
}

impl TextRange {
    fn of(other: &dyn Restricted) -> &TextRange {
        other
            .as_any()
            .downcast_ref()
            .expect("ranges of one primitive datatype are of one Rust type")
    }

    fn with_set(&self, set: Set, excluded: HashSet<Value>) -> Arc<dyn Restricted> {
        Arc::new(TextRange {
            set: Arc::new(set),
            excluded,
            ..self.clone()
        })
    }

    fn restricted_by(&self, set: Set) -> Arc<dyn Restricted> {
        let both = Set::And(self.set.clone(), Arc::new(set));
        self.with_set(both, self.excluded.clone())
    }

    /// How many values the range has. A string of every length has infinitely many tags to go
    /// with it, so a tagged literal makes a range infinite and excluded values never use one up.
    fn count(&self) -> Count {
        let mut total = Count::Finite(0);
        for (class, (lo, hi)) in self.set.cells() {
            match class {
                Class::Tagged(_) => return Count::Infinite,
                Class::Untagged(level) => {
                    total = total.plus(level_cells(level).count(&LengthSet::between(lo, hi)))
                }
            }
        }
        let inside = self.excluded.iter().filter(|v| self.set.holds_value(v));
        total.less(inside.count())
    }
}

impl Restricted for TextRange {
    fn primitive(&self) -> DatatypeId {
        self.primitive
    }

    fn contains(&self, value: &Value) -> bool {
        self.set.holds_value(value) && !self.excluded.contains(value)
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
        let excluded = self.excluded.clone();
        let cells: Vec<(Level, u64, u64)> = self
            .set
            .cells()
            .into_iter()
            .map(|(class, (lo, hi))| match class {
                Class::Untagged(level) => (level, lo, hi),
                Class::Tagged(_) => unreachable!("a finite range has no tagged literals"),
            })
            .collect();
        Box::new(
            cells
                .into_iter()
                .flat_map(|(level, lo, hi)| {
                    // Only the strings of an `xsd:language` use fewer characters.
                    let alphabet = if level == LANGUAGE {
                        Alphabet::Language
                    } else {
                        Alphabet::All
                    };
                    (lo..=hi).flat_map(move |n| {
                        Strings::new(alphabet, n as usize).filter(move |s| level_of(s) == level)
                    })
                })
                .map(|s| Value::string(&s))
                .filter(move |v| !excluded.contains(v)),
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
        if let Some(lengths) = length_facet(facet, value)? {
            return Ok(self.restricted_by(Set::Length(lengths)));
        }
        match facet.strip_prefix(XSD) {
            Some("pattern") => {
                return Err(DatatypeError::Unsupported("xsd:pattern on a text datatype"))
            }
            Some(_) => return Err(invalid()),
            None => {}
        }
        if facet != RDF_LANG_RANGE || !self.has_tags {
            return Err(invalid());
        }
        let Value::Text { lexical, lang } = value else {
            return Err(invalid());
        };
        let range = language_range(lexical).filter(|_| lang.is_empty());
        Ok(self.restricted_by(Set::Lang(range.ok_or_else(invalid)?.into())))
    }

    fn intersect(&self, other: &dyn Restricted, negated: bool) -> Arc<dyn Restricted> {
        let o = Self::of(other);
        // Only ranges from `Datatype::range` are negated, and they exclude nothing.
        debug_assert!(!negated || o.excluded.is_empty());
        let theirs = if negated {
            Set::Not(o.set.clone())
        } else {
            (*o.set).clone()
        };
        let mut excluded = self.excluded.clone();
        if !negated {
            excluded.extend(o.excluded.iter().cloned());
        }
        self.with_set(Set::And(self.set.clone(), Arc::new(theirs)), excluded)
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
        self.with_set(Set::Or(self.set.clone(), o.set.clone()), excluded)
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn counts_of_strings_by_level() {
        // Strings of one character (and none).
        let one = |l| level_count(l, 1);
        assert_eq!(level_count(TOKEN, 0), 1);
        assert_eq!(one(STRING), 3);
        assert_eq!(one(NORMALIZED), 1);
        assert_eq!(one(NAME), 1);
        assert_eq!(one(LANGUAGE), 52);
        // Digits and the like: the name characters that no name starts with.
        assert_eq!(one(NMTOKEN), char_kinds().extra);
        // The levels add up to the characters there are.
        let total: u128 = (0..=LANGUAGE).map(one).sum();
        assert_eq!(total, char_kinds().all);
        // And the strings of two characters likewise.
        let a = char_kinds().all;
        assert_eq!(
            (0..=LANGUAGE).map(|l| level_count(l, 2)).sum::<u128>(),
            a * a
        );
        // Language strings: 52^2 of two letters.
        assert_eq!(language_count(2), 52 * 52);
        assert_eq!(language_count(3), 52 * 52 * 52 + 52 * 62);
    }

    #[test]
    fn counts_grow_to_the_cap_and_stay_there() {
        for level in 0..=LANGUAGE {
            let counts: Vec<u128> = (1..60).map(|n| level_count(level, n)).collect();
            assert!(counts.windows(2).all(|w| w[0] <= w[1]), "level {level}");
            assert_eq!(*counts.last().unwrap(), CAP);
        }
    }

    #[test]
    fn language_ranges() {
        assert!(tag_matches("en-us", "en") && tag_matches("en", "en") && tag_matches("en", "*"));
        assert!(!tag_matches("english", "en") && !tag_matches("en", "en-us"));
        assert_eq!(language_range("EN-us").as_deref(), Some("en-us"));
        for bad in ["", "e n", "en-", "-en", "123", "en--us", "toolongsubtag-x"] {
            assert!(language_range(bad).is_none(), "{bad}");
        }
    }
}

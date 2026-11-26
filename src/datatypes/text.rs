//! `rdf:PlainLiteral`, `xsd:string` and the string types derived from it (Pellet `RDFPlainLiteral`,
//! `XSDString`, `XSDNormalizedString`, `XSDToken`, `XSDLanguage`, `XSDNMToken`, `XSDName`,
//! `XSDNCName`, `RestrictedTextDatatype`) and the datatypes the reasoner does not know (Pellet
//! `InfiniteNamedDatatype`).
//!
//! Facets (`xsd:length`, `xsd:pattern`, ...) are not supported, as in Pellet. Pellet's ranges
//! of text never record that a negated restriction removes values; these do.
//!
//! The string types nest in a chain, `xsd:language` in `xsd:NCName` in `xsd:Name` in
//! `xsd:NMTOKEN` in `xsd:token` in `xsd:normalizedString` in `xsd:string`, so the untagged
//! strings fall into seven [`Level`]s, the strings of one type but not of the next smaller. Every
//! level has infinitely many strings, so a range is a set of levels, and complement and
//! intersection of the string types are set operations on them (Pellet keeps a regular
//! expression per type and never complements).

use std::any::Any;
use std::collections::HashSet;
use std::sync::Arc;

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

/// The set of levels of the strings of a type whose widest level is `from`.
fn levels_from(from: Level) -> u8 {
    (ALL_LEVELS >> from) << from
}

/// The widest type of the chain a string is in, as its level.
fn level_of(s: &str) -> Level {
    // XML 1.0 (fifth edition) NameStartChar and NameChar.
    let start = |c: char| {
        matches!(c, ':' | 'A'..='Z' | '_' | 'a'..='z'
            | '\u{C0}'..='\u{D6}' | '\u{D8}'..='\u{F6}' | '\u{F8}'..='\u{2FF}'
            | '\u{370}'..='\u{37D}' | '\u{37F}'..='\u{1FFF}' | '\u{200C}'..='\u{200D}'
            | '\u{2070}'..='\u{218F}' | '\u{2C00}'..='\u{2FEF}' | '\u{3001}'..='\u{D7FF}'
            | '\u{F900}'..='\u{FDCF}' | '\u{FDF0}'..='\u{FFFD}' | '\u{10000}'..='\u{EFFFF}')
    };
    let name_char = |c: char| {
        start(c)
            || matches!(c, '-' | '.' | '0'..='9' | '\u{B7}' | '\u{300}'..='\u{36F}'
                | '\u{203F}'..='\u{2040}')
    };
    if s.contains(['\t', '\r', '\n']) {
        return STRING;
    }
    if s.starts_with(' ') || s.ends_with(' ') || s.contains("  ") {
        return NORMALIZED;
    }
    if s.is_empty() || !s.chars().all(name_char) {
        return TOKEN;
    }
    if !s.chars().next().is_some_and(start) {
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
        Arc::new(TextRange {
            primitive: self.plain,
            untagged: levels_from(self.from),
            tagged: self.tagged,
            excluded: HashSet::new(),
        })
    }
}

/// A set of plain literals: the ones without a language tag in some levels of the string
/// types, those with one, or both, less some excluded values. Never finite.
#[derive(Clone, Debug)]
struct TextRange {
    primitive: DatatypeId,
    untagged: u8,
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
            Value::Text { lexical, lang } => {
                (if lang.is_empty() {
                    self.untagged & (1 << level_of(lexical)) != 0
                } else {
                    self.tagged
                }) && !self.excluded.contains(value)
            }
            _ => false,
        }
    }

    // Both kinds of text are infinite, so excluded values never use one up.
    fn contains_at_least(&self, n: usize) -> bool {
        n == 0 || self.untagged != 0 || self.tagged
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
            (!o.untagged & ALL_LEVELS, !o.tagged)
        } else {
            (o.untagged, o.tagged)
        };
        let mut excluded = self.excluded.clone();
        if !negated {
            excluded.extend(o.excluded.iter().cloned());
        }
        Arc::new(TextRange {
            primitive: self.primitive,
            untagged: self.untagged & u,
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
            untagged: self.untagged | o.untagged,
            tagged: self.tagged || o.tagged,
            excluded,
        })
    }

    fn as_any(&self) -> &dyn Any {
        self
    }
}

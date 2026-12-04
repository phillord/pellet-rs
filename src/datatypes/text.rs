//! `rdf:PlainLiteral`, `xsd:string` and the string types derived from it (Pellet `RDFPlainLiteral`,
//! `XSDString`, `XSDNormalizedString`, `XSDToken`, `XSDLanguage`, `XSDNMToken`, `XSDName`,
//! `XSDNCName`, `RestrictedTextDatatype`) and the datatypes the reasoner does not know (Pellet
//! `InfiniteNamedDatatype`).
//!
//! Pellet's ranges of text never record that a negated restriction removes values; these do.
//! Pellet throws on every facet of text; here `xsd:length`, `xsd:minLength`, `xsd:maxLength`,
//! `rdf:langRange` and `xsd:pattern` work. A pattern is an automaton ([`super::pattern`]); a
//! cell of the literals that a pattern cuts is counted by intersecting the automaton with the
//! automaton of its string type ([`level_dfa`]) instead of by the closed forms.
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
use super::pattern::{CharSet, Dfa, PatternError};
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
pub(super) fn is_name_start(c: char) -> bool {
    matches!(c, ':' | 'A'..='Z' | '_' | 'a'..='z'
        | '\u{C0}'..='\u{D6}' | '\u{D8}'..='\u{F6}' | '\u{F8}'..='\u{2FF}'
        | '\u{370}'..='\u{37D}' | '\u{37F}'..='\u{1FFF}' | '\u{200C}'..='\u{200D}'
        | '\u{2070}'..='\u{218F}' | '\u{2C00}'..='\u{2FEF}' | '\u{3001}'..='\u{D7FF}'
        | '\u{F900}'..='\u{FDCF}' | '\u{FDF0}'..='\u{FFFD}' | '\u{10000}'..='\u{EFFFF}')
}

/// XML 1.0 (fifth edition) NameChar.
pub(super) fn is_name_char(c: char) -> bool {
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

/// The kinds of character that decide a string's level.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Kind {
    Ctrl,
    Space,
    Colon,
    Letter,
    Digit,
    Hyphen,
    Dot,
    Underscore,
    /// A name start character outside ASCII.
    WideStart,
    /// A name character that starts no name, outside ASCII.
    WideExtra,
    Other,
}

const KINDS: [Kind; 11] = [
    Kind::Ctrl,
    Kind::Space,
    Kind::Colon,
    Kind::Letter,
    Kind::Digit,
    Kind::Hyphen,
    Kind::Dot,
    Kind::Underscore,
    Kind::WideStart,
    Kind::WideExtra,
    Kind::Other,
];

fn kind_of(c: char) -> Kind {
    match c {
        '\t' | '\r' | '\n' => Kind::Ctrl,
        ' ' => Kind::Space,
        ':' => Kind::Colon,
        'a'..='z' | 'A'..='Z' => Kind::Letter,
        '0'..='9' => Kind::Digit,
        '-' => Kind::Hyphen,
        '.' => Kind::Dot,
        '_' => Kind::Underscore,
        _ if is_name_start(c) => Kind::WideStart,
        _ if is_name_char(c) => Kind::WideExtra,
        _ => Kind::Other,
    }
}

/// What [`level_of`] looks at in the characters read so far.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Shape {
    empty: bool,
    ctrl: bool,
    first_space: bool,
    last_space: bool,
    double_space: bool,
    all_name: bool,
    first_start: bool,
    colon: bool,
    /// Reading `[a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})*`: in the first part or not and the length of
    /// the part, or `None` once it cannot be one.
    language: Option<(bool, u8)>,
}

impl Shape {
    const START: Shape = Shape {
        empty: true,
        ctrl: false,
        first_space: false,
        last_space: false,
        double_space: false,
        all_name: true,
        first_start: false,
        colon: false,
        language: Some((true, 0)),
    };

    fn step(self, kind: Kind) -> Shape {
        if self.ctrl || kind == Kind::Ctrl {
            // Nothing else matters to a string with a tab or line end.
            return Shape {
                empty: false,
                ctrl: true,
                language: None,
                all_name: false,
                ..Shape::START
            };
        }
        let is_space = kind == Kind::Space;
        let name = !matches!(kind, Kind::Space | Kind::Other);
        let language = self.language.and_then(|(first, len)| match kind {
            Kind::Letter if len < 8 => Some((first, len + 1)),
            Kind::Digit if !first && len < 8 => Some((first, len + 1)),
            Kind::Hyphen if len >= 1 => Some((false, 0)),
            _ => None,
        });
        Shape {
            empty: false,
            first_space: if self.empty {
                is_space
            } else {
                self.first_space
            },
            last_space: is_space,
            double_space: self.double_space || (is_space && self.last_space),
            all_name: self.all_name && name,
            first_start: if self.empty {
                matches!(
                    kind,
                    Kind::Colon | Kind::Letter | Kind::Underscore | Kind::WideStart
                )
            } else {
                self.first_start
            },
            colon: self.colon || kind == Kind::Colon,
            language,
            ..self
        }
    }

    /// The same decision as [`level_of`].
    fn level(self) -> Level {
        if self.ctrl {
            STRING
        } else if self.first_space || self.last_space || self.double_space {
            NORMALIZED
        } else if self.empty || !self.all_name {
            TOKEN
        } else if !self.first_start {
            NMTOKEN
        } else if self.colon {
            NAME
        } else if self.language.is_some_and(|(_, len)| len >= 1) {
            LANGUAGE
        } else {
            NCNAME
        }
    }
}

/// The automata of the strings of each level, by level.
fn level_dfa(level: Level) -> &'static Arc<Dfa> {
    static DFAS: OnceLock<Vec<Arc<Dfa>>> = OnceLock::new();
    &DFAS.get_or_init(|| {
        let mut sets: Vec<Vec<(u32, u32)>> = vec![Vec::new(); KINDS.len()];
        for c in (0..0x110000).filter_map(char::from_u32) {
            let k = KINDS.iter().position(|&k| k == kind_of(c)).expect("a kind");
            match sets[k].last_mut() {
                Some(last) if last.1 + 1 == c as u32 => last.1 = c as u32,
                _ => sets[k].push((c as u32, c as u32)),
            }
        }
        let sets: Vec<CharSet> = sets.into_iter().map(CharSet::from_ranges).collect();
        let mut ids = std::collections::HashMap::from([(Shape::START, 0u32)]);
        let mut shapes = vec![Shape::START];
        let mut trans: Vec<Vec<(CharSet, u32)>> = Vec::new();
        while trans.len() < shapes.len() {
            let shape = shapes[trans.len()];
            let mut row: Vec<(CharSet, u32)> = Vec::new();
            for (k, set) in KINDS.iter().zip(&sets) {
                let next = shape.step(*k);
                let fresh = u32::try_from(ids.len()).expect("few shapes");
                let id = *ids.entry(next).or_insert(fresh);
                if id == fresh {
                    shapes.push(next);
                }
                match row.iter_mut().find(|(_, t)| *t == id) {
                    Some((cs, _)) => *cs = cs.union(set),
                    None => row.push((set.clone(), id)),
                }
            }
            trans.push(row);
        }
        (0..=LANGUAGE)
            .map(|l| {
                let accept = shapes.iter().map(|s| s.level() == l).collect();
                Arc::new(Dfa::from_parts(trans.clone(), accept))
            })
            .collect()
    })[level as usize]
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

/// A set of strings that every literal of a cell of the cut has or lacks together: all of
/// them, none or those an automaton takes.
enum StringSet {
    Every,
    Nothing,
    Dfa(Arc<Dfa>),
}

impl StringSet {
    fn not(self) -> StringSet {
        match self {
            StringSet::Every => StringSet::Nothing,
            StringSet::Nothing => StringSet::Every,
            StringSet::Dfa(d) => StringSet::Dfa(Arc::new(d.complement())),
        }
    }

    fn combine(
        self,
        other: StringSet,
        op: fn(bool, bool) -> bool,
    ) -> Result<StringSet, PatternError> {
        let constant = |s: &StringSet| match s {
            StringSet::Every => Some(true),
            StringSet::Nothing => Some(false),
            StringSet::Dfa(_) => None,
        };
        Ok(match (&self, &other) {
            (StringSet::Dfa(a), StringSet::Dfa(b)) => StringSet::Dfa(Arc::new(a.product(b, op)?)),
            (StringSet::Dfa(d), c) | (c, StringSet::Dfa(d)) => {
                let c = constant(c).expect("not an automaton");
                match (op(c, true), op(c, false)) {
                    (true, true) => StringSet::Every,
                    (false, false) => StringSet::Nothing,
                    (true, false) => StringSet::Dfa(d.clone()),
                    (false, true) => StringSet::Dfa(Arc::new(d.complement())),
                }
            }
            (a, b) => {
                if op(
                    constant(a).expect("constant"),
                    constant(b).expect("constant"),
                ) {
                    StringSet::Every
                } else {
                    StringSet::Nothing
                }
            }
        })
    }

    fn and(self, other: StringSet) -> Result<StringSet, PatternError> {
        self.combine(other, |a, b| a && b)
    }

    fn or(self, other: StringSet) -> Result<StringSet, PatternError> {
        self.combine(other, |a, b| a || b)
    }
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
    /// The literals whose string is in the regular language of an `xsd:pattern`.
    Pattern(Arc<Dfa>),
    And(Arc<Set>, Arc<Set>),
    Or(Arc<Set>, Arc<Set>),
    Not(Arc<Set>),
}

impl Set {
    /// Whether a literal of a class and with a string of the lengths (a piece, see
    /// [`pieces`]) is in the set. A pattern needs the string itself.
    fn holds(&self, class: Class, len: (u64, u64), text: Option<&str>) -> bool {
        match (self, class) {
            (Set::Untagged(levels), Class::Untagged(l)) => levels & (1 << l) != 0,
            (Set::Tagged, Class::Tagged(_)) => true,
            (Set::Length(set), _) => set.contains_piece(len),
            (Set::Lang(range), Class::Tagged(tag)) => tag_matches(tag, range),
            (Set::Pattern(dfa), _) => dfa.accepts(text.expect("a pattern needs the string")),
            (Set::And(a, b), _) => a.holds(class, len, text) && b.holds(class, len, text),
            (Set::Or(a, b), _) => a.holds(class, len, text) || b.holds(class, len, text),
            (Set::Not(a), _) => !a.holds(class, len, text),
            _ => false,
        }
    }

    /// The strings that the literals of a class and length have, in the set: all, none or those
    /// of an automaton (what the patterns in the set leave).
    fn strings(&self, class: Class, len: (u64, u64)) -> Result<StringSet, PatternError> {
        Ok(match self {
            Set::Pattern(dfa) => StringSet::Dfa(dfa.clone()),
            Set::And(a, b) => a.strings(class, len)?.and(b.strings(class, len)?)?,
            Set::Or(a, b) => a.strings(class, len)?.or(b.strings(class, len)?)?,
            Set::Not(a) => a.strings(class, len)?.not(),
            leaf if leaf.holds(class, len, None) => StringSet::Every,
            _ => StringSet::Nothing,
        })
    }

    fn has_pattern(&self) -> bool {
        match self {
            Set::Pattern(_) => true,
            Set::And(a, b) | Set::Or(a, b) => a.has_pattern() || b.has_pattern(),
            Set::Not(a) => a.has_pattern(),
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
    /// that no length facet does. A pattern cuts no cell (it cuts the strings of a cell), so
    /// [`Set::strings`] says what of a cell is in the set.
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
            cells.extend(classes.map(|c| (c, piece)));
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
        self.holds(class, (n, n), Some(lexical))
    }
}

/// The error for a pattern beyond what is implemented. Combining and counting automata gives no
/// other kind, since they parse nothing.
fn unsupported_pattern(error: PatternError) -> DatatypeError {
    match error {
        PatternError::Unsupported(what) => DatatypeError::Unsupported(what),
        PatternError::Syntax => unreachable!("only parsing finds a syntax error"),
    }
}

/// The strings of a level with `lo..=hi` characters, by trying them all.
fn level_strings(level: Level, lo: u64, hi: u64) -> impl Iterator<Item = String> {
    // Only the strings of an `xsd:language` use fewer characters.
    let alphabet = if level == LANGUAGE {
        Alphabet::Language
    } else {
        Alphabet::All
    };
    (lo..=hi)
        .flat_map(move |n| Strings::new(alphabet, n as usize).filter(move |s| level_of(s) == level))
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

    /// How many untagged strings of a cell are in the set, or whether there are any tagged
    /// ones: a string of every length has infinitely many tags to go with it.
    fn cell_count(&self, class: Class, (lo, hi): (u64, u64)) -> Result<Count, PatternError> {
        let strings = self.set.strings(class, (lo, hi))?;
        Ok(match (class, strings) {
            (_, StringSet::Nothing) => Count::Finite(0),
            (Class::Untagged(level), StringSet::Every) => {
                level_cells(level).count(&LengthSet::between(lo, hi))
            }
            (Class::Untagged(level), StringSet::Dfa(d)) => {
                level_dfa(level).product(&d, |a, b| a && b)?.count(lo, hi)?
            }
            (Class::Tagged(_), StringSet::Every) => Count::Infinite,
            (Class::Tagged(_), StringSet::Dfa(d)) => match d.count(lo, hi)? {
                Count::Finite(0) => Count::Finite(0),
                _ => Count::Infinite,
            },
        })
    }

    /// How many values the range has, or why its patterns are declined. Excluded values never
    /// use up tagged literals.
    fn try_count(&self) -> Result<Count, PatternError> {
        let mut total = Count::Finite(0);
        for (class, piece) in self.set.cells() {
            total = total.plus(self.cell_count(class, piece)?);
            if total == Count::Infinite {
                return Ok(total);
            }
        }
        let inside = self.excluded.iter().filter(|v| self.set.holds_value(v));
        Ok(total.less(inside.count()))
    }

    /// [`Self::try_count`] of a range that [`Restricted::check`] has accepted.
    fn count(&self) -> Count {
        self.try_count().expect("checked when the range was made")
    }
}

impl Restricted for TextRange {
    fn primitive(&self) -> DatatypeId {
        self.primitive
    }

    fn contains(&self, value: &Value) -> bool {
        self.set.holds_value(value) && !self.excluded.contains(value)
    }

    fn check(&self) -> Result<(), DatatypeError> {
        // Only patterns can make counting too big a job.
        if !self.set.has_pattern() {
            return Ok(());
        }
        self.try_count().map(drop).map_err(unsupported_pattern)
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
        let mut cells: Vec<Box<dyn Iterator<Item = String>>> = Vec::new();
        for (class, (lo, hi)) in self.set.cells() {
            let Class::Untagged(level) = class else {
                // A tagged literal in a finite range would have made it infinite.
                continue;
            };
            let strings = self.set.strings(class, (lo, hi));
            match strings.expect("checked when the range was made") {
                StringSet::Nothing => {}
                StringSet::Every => cells.push(Box::new(level_strings(level, lo, hi))),
                StringSet::Dfa(d) => {
                    let words = level_dfa(level).product(&d, |a, b| a && b);
                    let words = Arc::new(words.expect("checked when the range was made"));
                    cells.push(Box::new(words.words(lo, hi)));
                }
            }
        }
        Box::new(
            cells
                .into_iter()
                .flatten()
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
                let Value::Text { lexical, lang } = value else {
                    return Err(invalid());
                };
                if !lang.is_empty() {
                    return Err(invalid());
                }
                return match Dfa::parse(lexical) {
                    Ok(dfa) => Ok(self.restricted_by(Set::Pattern(Arc::new(dfa)))),
                    Err(PatternError::Syntax) => Err(invalid()),
                    Err(e) => Err(unsupported_pattern(e)),
                };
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
    fn level_automata_agree_with_the_levels() {
        let alphabet = [
            'a', 'Z', '0', '-', '.', '_', ':', ' ', '\t', '\n', '\u{e9}', '\u{300}', '\u{b7}', '!',
        ];
        let mut words = vec![String::new()];
        let mut layer = words.clone();
        for _ in 0..4 {
            layer = layer
                .iter()
                .flat_map(|w| alphabet.iter().map(move |c| format!("{w}{c}")))
                .collect();
            words.extend(layer.iter().cloned());
        }
        for w in &words {
            for l in 0..=LANGUAGE {
                assert_eq!(level_dfa(l).accepts(w), level_of(w) == l, "{w:?} level {l}");
            }
        }
        // And the automata count what the closed forms do.
        for l in 0..=LANGUAGE {
            for n in 0..=4 {
                assert_eq!(
                    level_dfa(l).count(n, n),
                    Ok(Count::Finite(level_count(l, n))),
                    "level {l}, {n} characters"
                );
            }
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

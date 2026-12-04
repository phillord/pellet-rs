//! Regular languages for the `xsd:pattern` facet: sets of characters, the regular expressions of
//! XML Schema (parsed here, since their syntax is not that of any regex crate: `\i`, `\c`,
//! `\p{IsBlock}`, subtraction `[a-z-[aeiou]]`, no anchors) and symbolic deterministic automata
//! with intersection, complement, counting and enumeration of the words of a length.
//!
//! Pellet throws `UnsupportedOperationException` on this facet. An automaton here has characters
//! sets on its edges, so the 1.1 million characters never become 1.1 million edges; the sets
//! of each state partition all characters. Unicode categories (`\p{L}`) come from the tables of
//! `regex-syntax` (MIT OR Apache-2.0); the rest is written here.

use std::collections::{HashMap, HashSet, VecDeque};
use std::sync::Arc;

use super::length::{Count, CAP, INF};

const MAX_CHAR: u32 = 0x10FFFF;
/// More states than this in an automaton (or a regular expression's NFA) and the pattern is
/// declined.
const MAX_STATES: usize = 50_000;
/// More characters than this to walk, or states and edges times characters, to count the words
/// of an automaton and it is declined.
const MAX_COUNT_STEPS: u64 = 1_000_000;
const MAX_COUNT_WORK: u64 = 1 << 31;
const TOO_MANY_STATES: PatternError = PatternError::Unsupported("a pattern with too many states");
/// More NFA states than this in all the subsets of a determinisation and the pattern is
/// declined: `(a?){n}` has about n states, each a set of about n.
const MAX_SUBSET_STATES: usize = 4_000_000;
/// Nesting of parentheses or class subtractions beyond which a pattern is declined.
const MAX_DEPTH: usize = 100;

/// Why a pattern is no automaton.
#[derive(Debug, PartialEq, Eq)]
pub(super) enum PatternError {
    /// Not a regular expression of XML Schema.
    Syntax,
    /// Valid, but beyond what is implemented.
    Unsupported(&'static str),
}

type Result<T> = std::result::Result<T, PatternError>;

/// A set of Unicode scalar values: sorted, disjoint ranges, both ends included, never
/// touching.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub(super) struct CharSet(Vec<(u32, u32)>);

impl CharSet {
    pub fn empty() -> Self {
        CharSet(Vec::new())
    }

    pub fn universe() -> Self {
        CharSet(vec![(0, 0xD7FF), (0xE000, MAX_CHAR)])
    }

    pub fn from_ranges(ranges: impl IntoIterator<Item = (u32, u32)>) -> Self {
        Self::merge(ranges).intersect(&Self::universe())
    }

    pub fn single(c: char) -> Self {
        CharSet(vec![(c as u32, c as u32)])
    }

    fn merge(ranges: impl IntoIterator<Item = (u32, u32)>) -> Self {
        let mut all: Vec<(u32, u32)> = ranges.into_iter().filter(|(lo, hi)| lo <= hi).collect();
        all.sort_unstable();
        let mut out: Vec<(u32, u32)> = Vec::new();
        for (lo, hi) in all {
            match out.last_mut() {
                Some(last) if lo <= last.1.saturating_add(1) => last.1 = last.1.max(hi),
                _ => out.push((lo, hi)),
            }
        }
        CharSet(out)
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn contains(&self, c: char) -> bool {
        let c = c as u32;
        self.0
            .binary_search_by(|&(lo, hi)| {
                if hi < c {
                    std::cmp::Ordering::Less
                } else if lo > c {
                    std::cmp::Ordering::Greater
                } else {
                    std::cmp::Ordering::Equal
                }
            })
            .is_ok()
    }

    /// How many characters.
    pub fn count(&self) -> u64 {
        self.0.iter().map(|&(lo, hi)| u64::from(hi - lo) + 1).sum()
    }

    /// The `i`th character in order.
    pub fn nth(&self, mut i: u64) -> Option<char> {
        for &(lo, hi) in &self.0 {
            let size = u64::from(hi - lo) + 1;
            if i < size {
                return char::from_u32(lo + i as u32);
            }
            i -= size;
        }
        None
    }

    pub fn union(&self, other: &CharSet) -> CharSet {
        Self::merge(self.0.iter().chain(&other.0).copied())
    }

    pub fn intersect(&self, other: &CharSet) -> CharSet {
        let (mut i, mut j) = (0, 0);
        let mut out = Vec::new();
        while i < self.0.len() && j < other.0.len() {
            let (a, b) = (self.0[i], other.0[j]);
            let (lo, hi) = (a.0.max(b.0), a.1.min(b.1));
            if lo <= hi {
                out.push((lo, hi));
            }
            if a.1 < b.1 {
                i += 1;
            } else {
                j += 1;
            }
        }
        CharSet(out)
    }

    pub fn complement(&self) -> CharSet {
        let mut out = Vec::new();
        let mut next = 0u64;
        for &(lo, hi) in &self.0 {
            if u64::from(lo) > next {
                out.push((next as u32, lo - 1));
            }
            next = u64::from(hi) + 1;
        }
        if next <= u64::from(MAX_CHAR) {
            out.push((next as u32, MAX_CHAR));
        }
        CharSet(out).intersect(&Self::universe())
    }

    pub fn subtract(&self, other: &CharSet) -> CharSet {
        self.intersect(&other.complement())
    }
}

// ---- the syntax of XML Schema regular expressions ----

/// The syntax tree of a regular expression.
enum Node {
    Set(CharSet),
    Cat(Vec<Node>),
    Alt(Vec<Node>),
    Repeat(Box<Node>, u32, Option<u32>),
}

impl Node {
    /// Whether the node is written as the empty word, which an NFA needs no state for: `()`,
    /// `()()`, `(){3}`.
    fn is_stateless(&self) -> bool {
        match self {
            Node::Cat(nodes) => nodes.iter().all(Node::is_stateless),
            Node::Repeat(node, ..) => node.is_stateless(),
            Node::Set(_) | Node::Alt(_) => false,
        }
    }
}

/// The unit of an escape: one character, or a set of them.
enum Esc {
    Char(char),
    Set(CharSet),
}

struct Parser {
    s: Vec<char>,
    i: usize,
    depth: usize,
}

impl Parser {
    fn peek(&self) -> Option<char> {
        self.s.get(self.i).copied()
    }

    fn peek_at(&self, n: usize) -> Option<char> {
        self.s.get(self.i + n).copied()
    }

    fn eat(&mut self, c: char) -> bool {
        let found = self.peek() == Some(c);
        self.i += usize::from(found);
        found
    }

    fn next(&mut self) -> Result<char> {
        let c = self.peek().ok_or(PatternError::Syntax)?;
        self.i += 1;
        Ok(c)
    }

    /// Parses something inside brackets, unless they are nested too deeply.
    fn nested<T>(&mut self, parse: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return Err(PatternError::Unsupported("deeply nested brackets"));
        }
        let inner = parse(self)?;
        self.depth -= 1;
        Ok(inner)
    }

    fn alternatives(&mut self) -> Result<Node> {
        let mut branches = vec![self.branch()?];
        while self.eat('|') {
            branches.push(self.branch()?);
        }
        Ok(if branches.len() == 1 {
            branches.pop().expect("one branch")
        } else {
            Node::Alt(branches)
        })
    }

    fn branch(&mut self) -> Result<Node> {
        let mut pieces = Vec::new();
        while !matches!(self.peek(), None | Some('|' | ')')) {
            pieces.push(self.piece()?);
        }
        Ok(Node::Cat(pieces))
    }

    fn piece(&mut self) -> Result<Node> {
        let atom = self.atom()?;
        let (min, max) = match self.peek() {
            Some('?') => (0, Some(1)),
            Some('*') => (0, None),
            Some('+') => (1, None),
            Some('{') => {
                self.i += 1;
                let min = self.number()?;
                let max = if self.eat(',') {
                    if self.peek() == Some('}') {
                        None
                    } else {
                        Some(self.number()?)
                    }
                } else {
                    Some(min)
                };
                if self.peek() != Some('}') || max.is_some_and(|m| m < min) {
                    return Err(PatternError::Syntax);
                }
                (min, max)
            }
            _ => return Ok(atom),
        };
        self.i += 1;
        Ok(Node::Repeat(Box::new(atom), min, max))
    }

    fn number(&mut self) -> Result<u32> {
        let start = self.i;
        while self.peek().is_some_and(|c| c.is_ascii_digit()) {
            self.i += 1;
        }
        let digits: String = self.s[start..self.i].iter().collect();
        digits.parse().map_err(|_| {
            if digits.is_empty() {
                PatternError::Syntax
            } else {
                PatternError::Unsupported("a repetition count beyond 2^32")
            }
        })
    }

    fn atom(&mut self) -> Result<Node> {
        match self.next()? {
            '(' => {
                let inner = self.nested(Self::alternatives)?;
                if !self.eat(')') {
                    return Err(PatternError::Syntax);
                }
                Ok(inner)
            }
            '[' => Ok(Node::Set(self.class()?)),
            '.' => Ok(Node::Set(CharSet::from_ranges([
                (0, 9),
                (11, 12),
                (14, MAX_CHAR),
            ]))),
            '\\' => Ok(Node::Set(match self.escape()? {
                Esc::Char(c) => CharSet::single(c),
                Esc::Set(s) => s,
            })),
            '?' | '*' | '+' | '{' | '}' | ')' | '|' | ']' => Err(PatternError::Syntax),
            c => Ok(Node::Set(CharSet::single(c))),
        }
    }

    /// After the backslash.
    fn escape(&mut self) -> Result<Esc> {
        let c = self.next()?;
        Ok(match c {
            'n' => Esc::Char('\n'),
            'r' => Esc::Char('\r'),
            't' => Esc::Char('\t'),
            '\\' | '|' | '.' | '-' | '^' | '?' | '*' | '+' | '{' | '}' | '(' | ')' | '[' | ']' => {
                Esc::Char(c)
            }
            'p' | 'P' => {
                let set = self.category()?;
                Esc::Set(if c == 'P' { set.complement() } else { set })
            }
            's' => Esc::Set(space()),
            'S' => Esc::Set(space().complement()),
            'i' => Esc::Set(name_start()),
            'I' => Esc::Set(name_start().complement()),
            'c' => Esc::Set(name_char()),
            'C' => Esc::Set(name_char().complement()),
            'd' => Esc::Set(category("Nd")?),
            'D' => Esc::Set(category("Nd")?.complement()),
            'w' => Esc::Set(word_char()?),
            'W' => Esc::Set(word_char()?.complement()),
            _ => return Err(PatternError::Syntax),
        })
    }

    /// After `\p` or `\P`: `{L}`, `{Lu}`, `{IsGreek}`.
    fn category(&mut self) -> Result<CharSet> {
        if !self.eat('{') {
            return Err(PatternError::Syntax);
        }
        let start = self.i;
        while self.peek().is_some_and(|c| c != '}') {
            self.i += 1;
        }
        let name: String = self.s[start..self.i].iter().collect();
        if !self.eat('}') {
            return Err(PatternError::Syntax);
        }
        match name.strip_prefix("Is") {
            Some(block) => block_set(block),
            None => category(&name),
        }
    }

    /// After the `[`.
    fn class(&mut self) -> Result<CharSet> {
        let negated = self.eat('^');
        let mut set = CharSet::empty();
        let mut items = 0;
        loop {
            match self.peek().ok_or(PatternError::Syntax)? {
                ']' => {
                    self.i += 1;
                    break;
                }
                '-' if self.peek_at(1) == Some('[') => {
                    // Subtraction: what is in the group less the class that follows.
                    self.i += 2;
                    let sub = self.nested(Self::class)?;
                    if !self.eat(']') || items == 0 {
                        return Err(PatternError::Syntax);
                    }
                    let base = if negated { set.complement() } else { set };
                    return Ok(base.subtract(&sub));
                }
                '[' => return Err(PatternError::Syntax),
                _ => {}
            }
            items += 1;
            let lo = match self.class_char()? {
                Esc::Set(s) => {
                    set = set.union(&s);
                    continue;
                }
                Esc::Char(c) => c,
            };
            let is_range = self.peek() == Some('-') && !matches!(self.peek_at(1), Some('[' | ']'));
            if !is_range {
                set = set.union(&CharSet::single(lo));
                continue;
            }
            self.i += 1;
            let Esc::Char(hi) = self.class_char()? else {
                return Err(PatternError::Syntax);
            };
            if hi < lo {
                return Err(PatternError::Syntax);
            }
            set = set.union(&CharSet::from_ranges([(lo as u32, hi as u32)]));
        }
        if items == 0 {
            return Err(PatternError::Syntax);
        }
        Ok(if negated { set.complement() } else { set })
    }

    fn class_char(&mut self) -> Result<Esc> {
        match self.next()? {
            '\\' => self.escape(),
            c => Ok(Esc::Char(c)),
        }
    }
}

fn space() -> CharSet {
    CharSet::from_ranges([(9, 10), (13, 13), (32, 32)])
}

fn name_start() -> CharSet {
    from_predicate(super::text::is_name_start)
}

fn name_char() -> CharSet {
    from_predicate(super::text::is_name_char)
}

/// The characters a predicate holds for (the predicates are written as ranges and scanned once
/// per use of an escape).
fn from_predicate(p: impl Fn(char) -> bool) -> CharSet {
    let mut ranges: Vec<(u32, u32)> = Vec::new();
    for c in (0..=MAX_CHAR).filter_map(char::from_u32).filter(|&c| p(c)) {
        match ranges.last_mut() {
            Some(last) if last.1 + 1 == c as u32 => last.1 = c as u32,
            _ => ranges.push((c as u32, c as u32)),
        }
    }
    CharSet(ranges)
}

/// `\w`: everything but punctuation, separators and other (`\p{P}`, `\p{Z}`, `\p{C}`).
fn word_char() -> Result<CharSet> {
    let mut not_word = category("P")?;
    for other in ["Z", "C"] {
        not_word = not_word.union(&category(other)?);
    }
    Ok(not_word.complement())
}

/// The characters of a general category (`L`, `Lu`, `Nd`, ...) by the tables of `regex-syntax`.
fn category(name: &str) -> Result<CharSet> {
    use regex_syntax::hir::{Class, HirKind};
    if !name.chars().all(|c| c.is_ascii_alphabetic()) || name.is_empty() || name.len() > 2 {
        return Err(PatternError::Syntax);
    }
    let hir = regex_syntax::Parser::new()
        .parse(&format!(r"\p{{{name}}}"))
        .map_err(|_| PatternError::Syntax)?;
    let HirKind::Class(Class::Unicode(class)) = hir.kind() else {
        return Err(PatternError::Unsupported("a Unicode category"));
    };
    Ok(CharSet::from_ranges(
        class.iter().map(|r| (r.start() as u32, r.end() as u32)),
    ))
}

/// A Unicode block by the name XML Schema gives it (`\p{IsBasicLatin}`); the common ones.
fn block_set(name: &str) -> Result<CharSet> {
    const BLOCKS: [(&str, u32, u32); 24] = [
        ("BasicLatin", 0x0, 0x7F),
        ("Latin-1Supplement", 0x80, 0xFF),
        ("LatinExtended-A", 0x100, 0x17F),
        ("LatinExtended-B", 0x180, 0x24F),
        ("IPAExtensions", 0x250, 0x2AF),
        ("Greek", 0x370, 0x3FF),
        ("GreekandCoptic", 0x370, 0x3FF),
        ("Cyrillic", 0x400, 0x4FF),
        ("Hebrew", 0x590, 0x5FF),
        ("Arabic", 0x600, 0x6FF),
        ("Thai", 0xE00, 0xE7F),
        ("GeneralPunctuation", 0x2000, 0x206F),
        ("CurrencySymbols", 0x20A0, 0x20CF),
        ("Arrows", 0x2190, 0x21FF),
        ("MathematicalOperators", 0x2200, 0x22FF),
        ("BoxDrawing", 0x2500, 0x257F),
        ("Hiragana", 0x3040, 0x309F),
        ("Katakana", 0x30A0, 0x30FF),
        ("CJKUnifiedIdeographs", 0x4E00, 0x9FFF),
        ("HangulSyllables", 0xAC00, 0xD7AF),
        ("PrivateUse", 0xE000, 0xF8FF),
        ("PrivateUseArea", 0xE000, 0xF8FF),
        ("Specials", 0xFFF0, 0xFFFF),
        ("HalfwidthandFullwidthForms", 0xFF00, 0xFFEF),
    ];
    BLOCKS
        .iter()
        .find(|(n, _, _)| *n == name)
        .map(|&(_, lo, hi)| CharSet::from_ranges([(lo, hi)]))
        .ok_or(PatternError::Unsupported(
            "a Unicode block not in the table",
        ))
}

// ---- NFA and determinisation ----

#[derive(Default)]
struct Nfa {
    edges: Vec<Vec<(CharSet, usize)>>,
    eps: Vec<Vec<usize>>,
}

impl Nfa {
    fn state(&mut self) -> Result<usize> {
        if self.edges.len() >= MAX_STATES {
            return Err(TOO_MANY_STATES);
        }
        self.edges.push(Vec::new());
        self.eps.push(Vec::new());
        Ok(self.edges.len() - 1)
    }

    /// Adds the node's states after `from`, and gives the state where it is matched.
    fn build(&mut self, node: &Node, from: usize) -> Result<usize> {
        match node {
            Node::Set(set) => {
                let to = self.state()?;
                self.edges[from].push((set.clone(), to));
                Ok(to)
            }
            Node::Cat(nodes) => nodes.iter().try_fold(from, |at, n| self.build(n, at)),
            Node::Alt(nodes) => {
                let end = self.state()?;
                for n in nodes {
                    let start = self.state()?;
                    self.eps[from].push(start);
                    let done = self.build(n, start)?;
                    self.eps[done].push(end);
                }
                Ok(end)
            }
            // However often it is repeated: the loops below would not run out of states.
            Node::Repeat(n, ..) if n.is_stateless() => Ok(from),
            Node::Repeat(n, min, max) => {
                let mut at = from;
                for _ in 0..*min {
                    at = self.build(n, at)?;
                }
                let end = self.state()?;
                match max {
                    None => {
                        // A loop head that matches the node again or leaves.
                        let head = self.state()?;
                        self.eps[at].push(head);
                        let done = self.build(n, head)?;
                        self.eps[done].push(head);
                        self.eps[head].push(end);
                    }
                    Some(max) => {
                        for _ in *min..*max {
                            self.eps[at].push(end);
                            at = self.build(n, at)?;
                        }
                        self.eps[at].push(end);
                    }
                }
                Ok(end)
            }
        }
    }

    fn closure(&self, states: impl IntoIterator<Item = usize>) -> Vec<usize> {
        let mut seen = vec![false; self.edges.len()];
        let mut stack: Vec<usize> = states.into_iter().collect();
        let mut out = Vec::new();
        while let Some(s) = stack.pop() {
            if !std::mem::replace(&mut seen[s], true) {
                out.push(s);
                stack.extend(&self.eps[s]);
            }
        }
        out.sort_unstable();
        out
    }

    fn determinise(&self, accept: usize) -> Result<Dfa> {
        let mut ids: HashMap<Vec<usize>, u32> = HashMap::new();
        let mut subsets: Vec<Vec<usize>> = Vec::new();
        let start = self.closure([0]);
        let mut held = start.len();
        ids.insert(start.clone(), 0);
        subsets.push(start);
        let mut trans: Vec<Vec<(CharSet, u32)>> = Vec::new();
        while trans.len() < subsets.len() {
            let subset = subsets[trans.len()].clone();
            let outgoing: Vec<&(CharSet, usize)> =
                subset.iter().flat_map(|&s| &self.edges[s]).collect();
            let mut by_target: HashMap<Vec<usize>, CharSet> = HashMap::new();
            let covered = outgoing
                .iter()
                .fold(CharSet::empty(), |acc, (cs, _)| acc.union(cs));
            for part in minterms(outgoing.iter().map(|(cs, _)| cs)) {
                let probe = part.nth(0).expect("a minterm is not empty");
                let target = self.closure(
                    outgoing
                        .iter()
                        .filter(|(cs, _)| cs.contains(probe))
                        .map(|&&(_, t)| t),
                );
                let slot = by_target.entry(target).or_default();
                *slot = slot.union(&part);
            }
            by_target
                .entry(Vec::new())
                .and_modify(|s| *s = s.union(&covered.complement()))
                .or_insert_with(|| covered.complement());
            let mut row = Vec::new();
            let mut targets: Vec<_> = by_target.into_iter().collect();
            targets.sort();
            for (target, set) in targets {
                if set.is_empty() {
                    continue;
                }
                let next = u32::try_from(ids.len()).expect("few states");
                let id = *ids.entry(target.clone()).or_insert(next);
                if id == next {
                    held += target.len();
                    if subsets.len() >= MAX_STATES || held > MAX_SUBSET_STATES {
                        return Err(TOO_MANY_STATES);
                    }
                    subsets.push(target);
                }
                row.push((set, id));
            }
            trans.push(row);
        }
        let accepting = subsets.iter().map(|s| s.contains(&accept)).collect();
        Ok(Dfa {
            trans,
            accept: accepting,
        })
    }
}

/// The partition of the union of some sets into the parts that every set contains or misses
/// altogether.
fn minterms<'a>(sets: impl Iterator<Item = &'a CharSet>) -> Vec<CharSet> {
    let mut parts: Vec<CharSet> = Vec::new();
    for set in sets {
        let mut rest = set.clone();
        let mut next = Vec::new();
        for part in parts {
            let both = part.intersect(set);
            let only = part.subtract(set);
            rest = rest.subtract(&part);
            next.extend([both, only].into_iter().filter(|p| !p.is_empty()));
        }
        if !rest.is_empty() {
            next.push(rest);
        }
        parts = next;
    }
    parts
}

// ---- automata ----

/// A deterministic automaton on characters, complete: the sets on the edges of each state
/// partition all characters. State 0 starts.
#[derive(Clone, Debug)]
pub(super) struct Dfa {
    trans: Vec<Vec<(CharSet, u32)>>,
    accept: Vec<bool>,
}

impl Dfa {
    /// An automaton from a table of edges and accepting states, which must be complete.
    pub(super) fn from_parts(trans: Vec<Vec<(CharSet, u32)>>, accept: Vec<bool>) -> Dfa {
        Dfa { trans, accept }
    }

    /// The words that match an XML Schema regular expression, as a whole.
    pub fn parse(pattern: &str) -> Result<Dfa> {
        let mut parser = Parser {
            s: pattern.chars().collect(),
            i: 0,
            depth: 0,
        };
        let node = parser.alternatives()?;
        if parser.i != parser.s.len() {
            return Err(PatternError::Syntax);
        }
        let mut nfa = Nfa::default();
        let start = nfa.state()?;
        let end = nfa.build(&node, start)?;
        nfa.determinise(end)
    }

    #[cfg(test)]
    fn constant(accepts: bool) -> Dfa {
        Dfa {
            trans: vec![vec![(CharSet::universe(), 0)]],
            accept: vec![accepts],
        }
    }

    pub fn accepts(&self, word: &str) -> bool {
        let mut state = 0usize;
        for c in word.chars() {
            let Some(&(_, next)) = self.trans[state].iter().find(|(cs, _)| cs.contains(c)) else {
                return false;
            };
            state = next as usize;
        }
        self.accept[state]
    }

    pub fn complement(&self) -> Dfa {
        Dfa {
            trans: self.trans.clone(),
            accept: self.accept.iter().map(|a| !a).collect(),
        }
    }

    /// The automaton of the words for which `accepts(a, b)` holds of whether each of the two
    /// takes them. Declined if it would have too many states.
    pub fn product(&self, other: &Dfa, accepts: impl Fn(bool, bool) -> bool) -> Result<Dfa> {
        let mut ids: HashMap<(u32, u32), u32> = HashMap::from([((0, 0), 0)]);
        let mut pairs = vec![(0u32, 0u32)];
        let mut trans: Vec<Vec<(CharSet, u32)>> = Vec::new();
        while trans.len() < pairs.len() {
            let (a, b) = pairs[trans.len()];
            let mut row: HashMap<u32, CharSet> = HashMap::new();
            for (ca, ta) in &self.trans[a as usize] {
                for (cb, tb) in &other.trans[b as usize] {
                    let both = ca.intersect(cb);
                    if both.is_empty() {
                        continue;
                    }
                    let next = u32::try_from(ids.len()).expect("few states");
                    let id = *ids.entry((*ta, *tb)).or_insert(next);
                    if id == next {
                        if pairs.len() >= MAX_STATES {
                            return Err(TOO_MANY_STATES);
                        }
                        pairs.push((*ta, *tb));
                    }
                    let slot = row.entry(id).or_default();
                    *slot = slot.union(&both);
                }
            }
            let mut row: Vec<_> = row.into_iter().map(|(t, cs)| (cs, t)).collect();
            row.sort();
            trans.push(row);
        }
        let accept = pairs
            .iter()
            .map(|&(a, b)| accepts(self.accept[a as usize], other.accept[b as usize]))
            .collect();
        Ok(Dfa { trans, accept })
    }

    /// The states from which some accepting state can be reached.
    fn live(&self) -> Vec<bool> {
        self.distance_to_accept()
            .iter()
            .map(|&d| d != usize::MAX)
            .collect()
    }

    /// For each state, the fewest characters to an accepting state; `usize::MAX` if none.
    fn distance_to_accept(&self) -> Vec<usize> {
        let mut back: Vec<Vec<usize>> = vec![Vec::new(); self.trans.len()];
        for (s, row) in self.trans.iter().enumerate() {
            for &(_, t) in row {
                back[t as usize].push(s);
            }
        }
        let mut distance: Vec<usize> = self
            .accept
            .iter()
            .map(|&a| if a { 0 } else { usize::MAX })
            .collect();
        let mut queue: VecDeque<usize> = (0..distance.len()).filter(|&s| self.accept[s]).collect();
        while let Some(s) = queue.pop_front() {
            for &p in &back[s] {
                if distance[p] == usize::MAX {
                    distance[p] = distance[s] + 1;
                    queue.push_back(p);
                }
            }
        }
        distance
    }

    /// Whether the language has finitely many words: no cycle through live states.
    fn is_finite_with(&self, live: &[bool]) -> bool {
        // 0 unvisited, 1 on the stack, 2 done.
        let mut colour = vec![0u8; self.trans.len()];
        for root in (0..self.trans.len()).filter(|&s| live[s]) {
            if colour[root] != 0 {
                continue;
            }
            let mut stack = vec![(root, 0usize)];
            colour[root] = 1;
            while let Some(&mut (s, ref mut i)) = stack.last_mut() {
                if let Some(&(_, t)) = self.trans[s].get(*i) {
                    *i += 1;
                    let t = t as usize;
                    if !live[t] {
                        continue;
                    }
                    match colour[t] {
                        1 => return false,
                        0 => {
                            colour[t] = 1;
                            stack.push((t, 0));
                        }
                        _ => {}
                    }
                } else {
                    colour[s] = 2;
                    stack.pop();
                }
            }
        }
        true
    }

    /// How many words have between `lo` and `hi` characters. Declined if that takes too long.
    pub fn count(&self, lo: u64, hi: u64) -> Result<Count> {
        let live = self.live();
        if !live[0] {
            return Ok(Count::Finite(0));
        }
        let finite = self.is_finite_with(&live);
        if hi == INF && !finite {
            return Ok(Count::Infinite);
        }
        let states = self.trans.len() as u64;
        // A finite language has no word of `states` characters or more.
        let top = if finite { hi.min(states) } else { hi };
        // How long to count on for an infinite language: beyond the length of its words'
        // repeating pattern we take it that there are as many words as anyone asks.
        let window = (states * states).min(200_000) + 64;
        let (run_to, cut) = match lo.checked_add(window) {
            Some(end) if end < top => (end, true),
            _ => (top, false),
        };
        let size: usize = self.trans.iter().map(|row| 1 + row.len()).sum();
        if run_to > MAX_COUNT_STEPS || run_to.saturating_mul(size as u64) > MAX_COUNT_WORK {
            return Err(PatternError::Unsupported(
                "counting the words of a pattern at such a length",
            ));
        }
        let edges: Vec<Vec<(u128, usize)>> = self
            .trans
            .iter()
            .map(|row| {
                row.iter()
                    .map(|(cs, t)| (u128::from(cs.count()), *t as usize))
                    .collect()
            })
            .collect();
        let mut ways = vec![0u128; self.trans.len()];
        ways[0] = 1;
        let mut total = 0u128;
        let mut n = 0u64;
        loop {
            if n >= lo {
                total += (0..ways.len())
                    .filter(|&s| self.accept[s])
                    .map(|s| ways[s])
                    .sum::<u128>();
                if total >= CAP {
                    return Ok(Count::Finite(CAP));
                }
            }
            if n >= run_to {
                break;
            }
            let mut next = vec![0u128; ways.len()];
            for (s, row) in edges.iter().enumerate().filter(|(s, _)| ways[*s] > 0) {
                for &(w, t) in row.iter().filter(|(_, t)| live[*t]) {
                    next[t] = (next[t] + ways[s] * w).min(CAP);
                }
            }
            ways = next;
            n += 1;
        }
        Ok(Count::Finite(if cut { CAP } else { total }))
    }

    /// The words of `lo..=hi` characters, shortest first and then in order, where there are
    /// finitely many of them.
    pub fn words(self: &Arc<Self>, lo: u64, hi: u64) -> impl Iterator<Item = String> {
        let dfa = self.clone();
        // A finite language has no word of as many characters as the automaton has states; the
        // words of an infinite one up to a length can be longer.
        let hi = if self.is_finite_with(&self.live()) {
            hi.min(self.trans.len() as u64)
        } else {
            hi
        };
        let nearest: Arc<[usize]> = self.distance_to_accept().into();
        (lo..=hi).flat_map(move |n| Words::new(dfa.clone(), nearest.clone(), n as usize))
    }
}

/// The words of one length of an automaton, found by walking it.
struct Words {
    dfa: Arc<Dfa>,
    /// [`Dfa::distance_to_accept`].
    nearest: Arc<[usize]>,
    n: usize,
    /// The states found to have no word of a number of characters: `(state, characters)`.
    /// Only what the walk meets, as a table of all would grow with states times characters.
    dead: HashSet<(u32, usize)>,
    stack: Vec<Frame>,
    word: Vec<char>,
}

/// One depth of the walk of [`Words`].
struct Frame {
    state: u32,
    /// The next edge, and the next of its characters, to try.
    edge: usize,
    char: u64,
    /// Whether some word went through here.
    found: bool,
}

impl Frame {
    fn new(state: u32) -> Frame {
        Frame {
            state,
            edge: 0,
            char: 0,
            found: false,
        }
    }
}

impl Words {
    fn new(dfa: Arc<Dfa>, nearest: Arc<[usize]>, n: usize) -> Words {
        let stack = if nearest[0] <= n {
            vec![Frame::new(0)]
        } else {
            vec![]
        };
        Words {
            dfa,
            nearest,
            n,
            dead: HashSet::new(),
            stack,
            word: Vec::new(),
        }
    }

    /// Leave the deepest frame: its state is dead here if no word went through it.
    fn pop(&mut self) {
        let Some(frame) = self.stack.pop() else {
            return;
        };
        self.word.pop();
        if !frame.found {
            self.dead.insert((frame.state, self.n - self.stack.len()));
        } else if let Some(parent) = self.stack.last_mut() {
            parent.found = true;
        }
    }
}

impl Iterator for Words {
    type Item = String;

    fn next(&mut self) -> Option<String> {
        loop {
            let depth = self.stack.len().checked_sub(1)?;
            let frame = &mut self.stack[depth];
            if depth == self.n {
                let accepted = self.dfa.accept[frame.state as usize];
                frame.found = accepted;
                let word = accepted.then(|| self.word.iter().collect());
                self.pop();
                if word.is_some() {
                    return word;
                }
                continue;
            }
            let Some((set, target)) = self.dfa.trans[frame.state as usize].get(frame.edge) else {
                self.pop();
                continue;
            };
            let left = self.n - depth - 1;
            if frame.char >= set.count()
                || self.nearest[*target as usize] > left
                || self.dead.contains(&(*target, left))
            {
                frame.edge += 1;
                frame.char = 0;
                continue;
            }
            self.word.push(set.nth(frame.char).expect("within the set"));
            frame.char += 1;
            let target = *target;
            self.stack.push(Frame::new(target));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dfa(p: &str) -> Dfa {
        Dfa::parse(p).unwrap_or_else(|e| panic!("{p}: {e:?}"))
    }

    fn matches(p: &str, w: &str) -> bool {
        dfa(p).accepts(w)
    }

    fn count(p: &str, lo: u64, hi: u64) -> Count {
        dfa(p).count(lo, hi).unwrap()
    }

    #[test]
    fn char_sets() {
        let a = CharSet::from_ranges([(0x61, 0x7A)]);
        let b = CharSet::from_ranges([(0x78, 0x80)]);
        assert_eq!(a.intersect(&b).count(), 3);
        assert_eq!(a.union(&b).count(), 0x80 - 0x61 + 1);
        assert_eq!(a.subtract(&b).count(), 23);
        assert_eq!(a.complement().complement(), a);
        assert_eq!(CharSet::universe().count(), 0x110000 - 0x800);
        assert_eq!(a.nth(2), Some('c'));
        assert!(CharSet::empty().complement() == CharSet::universe());
        assert!(CharSet::universe().complement().is_empty());
    }

    #[test]
    fn basic_expressions() {
        assert!(matches("a(b|c)", "ab") && matches("a(b|c)", "ac"));
        assert!(!matches("a(b|c)", "a") && !matches("a(b|c)", "abc") && !matches("a(b|c)", "b"));
        assert!(matches("a*", "") && matches("a*", "aaa") && !matches("a*", "ab"));
        assert!(matches("a+b?", "aab") && !matches("a+b?", "b"));
        assert!(matches("a{2,3}", "aa") && matches("a{2,3}", "aaa"));
        assert!(!matches("a{2,3}", "a") && !matches("a{2,3}", "aaaa"));
        assert!(matches("a{2}", "aa") && !matches("a{2}", "aaa"));
        assert!(matches("a{2,}", "aaaaa") && !matches("a{2,}", "a"));
        assert!(matches("", "") && !matches("", "a"));
        assert!(matches("a|", "") && matches("a|", "a"));
        // No anchors: the caret and dollar are characters.
        assert!(matches("^a$", "^a$") && !matches("^a$", "a"));
        assert!(matches(".", "x") && !matches(".", "\n") && !matches(".", "xx"));
        assert!(matches(r"\.\|\\", ".|\\") && matches(r"\n\t", "\n\t"));
    }

    #[test]
    fn character_classes() {
        assert!(matches("[a-c]+", "abcba") && !matches("[a-c]+", "d"));
        assert!(matches("[^a-c]", "d") && !matches("[^a-c]", "a"));
        assert!(matches("[-a]", "-") && matches("[a-]", "-") && matches("[a^]", "^"));
        assert!(matches(r"[\]\[\\]", "]") && matches(r"[\-x]", "-"));
        // Subtraction, also from a negated group, and nested.
        assert!(matches("[a-z-[aeiou]]", "b") && !matches("[a-z-[aeiou]]", "e"));
        assert!(matches("[^a-c-[x]]", "d") && !matches("[^a-c-[x]]", "x"));
        assert!(!matches("[a-z-[b-y-[m]]]", "c") && matches("[a-z-[b-y-[m]]]", "m"));
        assert!(matches(r"[\d-[5]]", "4") && !matches(r"[\d-[5]]", "5"));
    }

    #[test]
    fn escapes() {
        assert!(matches(r"\d+", "0123") && matches(r"\d", "\u{663}") && !matches(r"\d", "a"));
        assert!(matches(r"\D", "a") && matches(r"\s+", " \t\n\r") && !matches(r"\s", "a"));
        assert!(
            matches(r"\S", "a")
                && matches(r"\w+", "ab1")
                && !matches(r"\w", "_")
                && !matches(r"\w", " ")
        );
        assert!(matches(r"\W", "-"));
        assert!(matches(r"\i\c*", "a:b-1.2") && !matches(r"\i", "1") && matches(r"\I", "1"));
        assert!(matches(r"\c", "-") && !matches(r"\c", " ") && matches(r"\C", " "));
        assert!(matches(r"\p{L}+", "abc\u{e9}") && !matches(r"\p{L}", "1"));
        assert!(matches(r"\p{Lu}\p{Ll}", "Ab") && !matches(r"\p{Lu}", "a"));
        assert!(matches(r"\P{L}", "1") && matches(r"[\p{Nd}\p{Zs}]+", "1 2"));
        assert!(matches(r"\p{IsBasicLatin}+", "abc") && !matches(r"\p{IsBasicLatin}", "\u{e9}"));
        assert!(matches(r"[\p{IsGreek}-[\p{Lu}]]", "\u{3b1}"));
        assert!(!matches(r"[\p{IsGreek}-[\p{Lu}]]", "\u{391}"));
    }

    #[test]
    fn bad_patterns() {
        for bad in [
            "(", ")", "a)", "[", "[]", "[a", "a{", "a{x}", "a{3,2}", "*", "a**", r"\q", "[z-a]",
            r"\p{L", "a{,3}", "[a-z-[b]", "[[a]]", r"\p{}",
        ] {
            assert_eq!(Dfa::parse(bad).err(), Some(PatternError::Syntax), "{bad}");
        }
        assert!(matches!(
            Dfa::parse(r"\p{IsNoSuchBlock}"),
            Err(PatternError::Unsupported(_))
        ));
        assert!(matches!(
            Dfa::parse("(a{1000}){1000}"),
            Err(PatternError::Unsupported(_))
        ));
    }

    /// Patterns that once ran out of memory or stack (TASK-267).
    #[test]
    fn hostile_patterns() {
        // Repeating what adds no state costs nothing, however often.
        assert!(matches("a(){0,4000000000}", "a") && matches("((){4000000000}){4000000000}", ""));
        let subtractions = format!("{}a{}", "[a-".repeat(100_000), "]".repeat(100_000));
        assert!(matches!(
            Dfa::parse(&subtractions),
            Err(PatternError::Unsupported(_))
        ));
        // The sets of NFA states behind the DFA states grow with the square of the count.
        assert!(matches!(
            Dfa::parse("(a?){20000}"),
            Err(PatternError::Unsupported(_))
        ));
    }

    #[test]
    fn boolean_operations() {
        let ab = dfa("a(b|c)");
        let any_b = dfa(".*b.*");
        let both = ab.product(&any_b, |x, y| x && y).unwrap();
        assert!(both.accepts("ab") && !both.accepts("ac"));
        let not_ab = ab.complement();
        assert!(!not_ab.accepts("ab") && not_ab.accepts("") && not_ab.accepts("abc"));
        let either = ab.product(&any_b, |x, y| x || y).unwrap();
        assert!(either.accepts("ac") && either.accepts("xbx") && !either.accepts("xyz"));
        assert!(Dfa::constant(true).accepts("anything") && !Dfa::constant(false).accepts(""));
    }

    #[test]
    fn counting() {
        assert_eq!(count("a(b|c)", 0, INF), Count::Finite(2));
        assert_eq!(count("a(b|c)", 3, INF), Count::Finite(0));
        assert_eq!(count("a*", 0, INF), Count::Infinite);
        assert_eq!(count("a*", 0, 5), Count::Finite(6));
        assert_eq!(count("a*", 2, 4), Count::Finite(3));
        assert_eq!(count("[a-c]{2}", 0, INF), Count::Finite(9));
        assert_eq!(count("[a-c]{0,2}", 0, INF), Count::Finite(13));
        assert_eq!(count("(aa)*", 1, 1), Count::Finite(0));
        assert_eq!(count("(aa)*", 0, 6), Count::Finite(4));
        assert_eq!(count(".", 0, INF), Count::Finite(0x110000 - 0x800 - 2));
        assert_eq!(count("a{1000}", 0, INF), Count::Finite(1));
        assert_eq!(count("[^a]{10}", 0, INF), Count::Finite(CAP));
        let none = dfa("a").product(&dfa("b"), |x, y| x && y).unwrap();
        assert_eq!(none.count(0, INF), Ok(Count::Finite(0)));
        // A finite language of the complement's complement.
        assert_eq!(dfa("ab?").complement().count(0, INF), Ok(Count::Infinite));
    }

    #[test]
    fn listing_words() {
        let all = |p: &str, lo, hi| -> Vec<String> { Arc::new(dfa(p)).words(lo, hi).collect() };
        assert_eq!(all("a(b|c)", 0, INF), ["ab", "ac"]);
        assert_eq!(all("[ab]{0,2}", 0, INF).len(), 7);
        assert_eq!(all("[ab]{0,2}", 2, 2), ["aa", "ab", "ba", "bb"]);
        assert_eq!(all("", 0, INF), [""]);
        assert!(all("a(b|c)", 3, 4).is_empty());
        // Words longer than the automaton of an infinite language has states.
        assert_eq!(all("a*", 9, 9), ["aaaaaaaaa"]);
        assert!(all("a", 0, INF).iter().all(|w| dfa("a").accepts(w)));
    }
}

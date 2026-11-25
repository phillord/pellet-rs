//! Hash-consed concept terms, replacing Pellet's ATerm library.
//!
//! Terms live in a [`Terms`] arena and are named by `Copy` [`TermId`]s; two
//! structurally equal terms always get the same id, so equality of ids is
//! equality of terms. The arena is independent of horned-owl: classes, roles
//! and individuals are `u32` ids assigned by the caller (the loader interns
//! IRIs into them).
//!
//! Data restrictions and data ranges follow Pellet, which builds them from the same functions as
//! class expressions (`ATermUtils`): `DataSomeValuesFrom`, `DataAllValuesFrom` and the data
//! cardinalities are [`Term::Some`], [`Term::All`], [`Term::Min`] and [`Term::Max`] over a data
//! role, with a data range as filler; `DataHasValue` is `some(p, value(literal))`
//! ([`Terms::data_has_value`]); `DataIntersectionOf`, `DataUnionOf` and `DataComplementOf` are
//! `And`, `Or` and `Not` over data ranges; `DataOneOf` is an `Or` of [`Term::DataValue`]s. Only
//! the data range leaves are new: [`Term::Datatype`], [`Term::DataValue`] and
//! [`Term::RestrictedDatatype`]. Which roles are data roles is not recorded here (the knowledge
//! base keeps that set). No satisfiability semantics live in this module.
//!
//! `Top` and `Bottom` are explicit variants (Java Pellet encodes bottom as
//! `not(TOP)`). The `and` and `or` operands are kept deduplicated and in Pellet's order (see
//! [`pellet_hash`]), so `and(a, b)` and `and(b, a)` are the same term. Adding variants appends
//! to the enum and does not change existing ids.

pub(crate) mod pellet_hash;

use rustc_hash::FxHashMap as HashMap;

/// Id of a named class, assigned by the caller.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ClassId(pub u32);

/// Id of a named object property, assigned by the caller.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct RoleId(pub u32);

/// Id of a named individual, assigned by the caller.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct IndividualId(pub u32);

/// Id of a named datatype (including `rdfs:Literal` and `rdf:PlainLiteral`), assigned by the
/// caller.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct DatatypeId(pub u32);

/// A literal as Pellet's `literal(value, lang, datatype)` term: lexical form, language tag
/// (empty for none) and datatype (`rdf:PlainLiteral` for a plain literal).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Literal {
    pub lexical: Box<str>,
    pub lang: Box<str>,
    pub datatype: DatatypeId,
}

/// One facet restriction of a restricted datatype: Pellet's `facet(name, literal)`, the facet
/// named by its IRI (e.g. `xsd:minInclusive`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Facet {
    pub iri: Box<str>,
    pub value: Literal,
}

/// An object property expression: a named role or its inverse.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum RoleExpr {
    Named(RoleId),
    Inverse(RoleId),
}

impl RoleExpr {
    /// The inverse expression; `r.inverse().inverse() == r`.
    pub fn inverse(self) -> RoleExpr {
        match self {
            RoleExpr::Named(r) => RoleExpr::Inverse(r),
            RoleExpr::Inverse(r) => RoleExpr::Named(r),
        }
    }

    /// Whether this is an inverse expression.
    pub fn is_inverse(self) -> bool {
        matches!(self, RoleExpr::Inverse(_))
    }

    /// The underlying named role.
    pub fn role(self) -> RoleId {
        match self {
            RoleExpr::Named(r) | RoleExpr::Inverse(r) => r,
        }
    }
}

/// Record the hash code of the name of id `id`, growing the table with zeros (no name).
fn set_name(names: &mut Vec<i32>, id: u32, name: &str) {
    let i = id as usize;
    if names.len() <= i {
        names.resize(i + 1, 0);
    }
    names[i] = pellet_hash::name(name);
}

/// Handle to a term in a [`Terms`] arena. Only meaningful for the arena that
/// made it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TermId(u32);

impl TermId {
    /// The position in the arena, for hashing into small summaries.
    pub(crate) fn index(self) -> u32 {
        self.0
    }
}

/// The shape of a term; children are [`TermId`]s into the same arena.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Term {
    Top,
    Bottom,
    Class(ClassId),
    Nominal(IndividualId),
    Not(TermId),
    /// Sorted, deduplicated, at least two operands (see [`Terms::and`]).
    And(Box<[TermId]>),
    /// Sorted, deduplicated, at least two operands (see [`Terms::or`]).
    Or(Box<[TermId]>),
    Some(RoleExpr, TermId),
    All(RoleExpr, TermId),
    /// `all(r1 o r2 o ..., C)`: Pellet's universal restriction over a list of roles, what a
    /// node gets from `all(s, C)` when a role chain `r1 o r2 o ... <= s` has its first edge.
    /// At least two roles (a list of one is [`Term::All`]). Never in an axiom, only derived
    /// by the all-values rule.
    AllChain(Box<[RoleExpr]>, TermId),
    Min(u32, RoleExpr, TermId),
    Max(u32, RoleExpr, TermId),
    /// `ObjectHasSelf`.
    SelfRestriction(RoleExpr),
    /// A named datatype, as a data range.
    Datatype(DatatypeId),
    /// `value(literal)`: a one-element `DataOneOf`, and what `DataHasValue` is filled with.
    DataValue(Literal),
    /// `restrictedDatatype(base, [facet(..), ..])`: the facets in the given order (Pellet keeps
    /// the list as written), at least one.
    RestrictedDatatype(DatatypeId, Box<[Facet]>),
}

/// Arena of hash-consed terms.
#[derive(Debug)]
pub struct Terms {
    terms: Vec<Term>,
    index: HashMap<Term, TermId>,
    /// The negation normal form of the complement of a compound term, once asked for, both ways.
    complements: HashMap<TermId, TermId>,
    /// How many terms [`Terms::intern_filler_complements`] has already looked at.
    fillers_scanned: usize,
    /// How many terms [`Terms::intern_guess_terms`] has already looked at.
    guesses_scanned: usize,
    /// Pellet's hash codes of each term, parallel to `terms`.
    keys: Vec<Keys>,
    /// The hash code of the name of each class, role and individual, by id; ids whose name was
    /// not given get a stand-in.
    class_names: Vec<i32>,
    role_names: Vec<i32>,
    individual_names: Vec<i32>,
    datatype_names: Vec<i32>,
    /// What the arena holds, kept as terms are interned so asking is not a scan.
    summary: Summary,
}

/// Facts about the terms of an arena (see [`Terms::has_inverse_roles`],
/// [`Terms::number_restrictions`]).
#[derive(Clone, Copy, Debug, Default)]
struct Summary {
    inverse_restriction: bool,
    number_restriction: bool,
    qualified_number_restriction: bool,
    nominal: bool,
}

impl Summary {
    fn note(&mut self, term: &Term) {
        match term {
            Term::Some(r, _) | Term::All(r, _) | Term::SelfRestriction(r) => {
                self.inverse_restriction |= r.is_inverse();
            }
            Term::AllChain(chain, _) => {
                self.inverse_restriction |= chain.iter().any(|r| r.is_inverse());
            }
            Term::Min(_, r, f) | Term::Max(_, r, f) => {
                self.inverse_restriction |= r.is_inverse();
                self.number_restriction = true;
                self.qualified_number_restriction |= *f != Terms::TOP;
            }
            Term::Nominal(_) => self.nominal = true,
            _ => {}
        }
    }
}

/// The hash codes Pellet would give the normalised form of a term and of its negation: the
/// order of the operands of an `and` is that of the first, of an `or` that of the second (Pellet
/// builds `or` as `not(and(negations))` and sorts the list of negations).
#[derive(Clone, Copy, Debug)]
struct Keys {
    term: i32,
    negation: i32,
}

impl Default for Terms {
    fn default() -> Self {
        Self::new()
    }
}

impl Terms {
    /// `Top` is always the first term of an arena.
    pub const TOP: TermId = TermId(0);
    /// `Bottom` is always the second term of an arena.
    pub const BOTTOM: TermId = TermId(1);

    pub fn new() -> Self {
        let mut t = Terms {
            terms: Vec::new(),
            index: HashMap::default(),
            complements: HashMap::default(),
            fillers_scanned: 0,
            guesses_scanned: 0,
            keys: Vec::new(),
            class_names: Vec::new(),
            role_names: Vec::new(),
            individual_names: Vec::new(),
            datatype_names: Vec::new(),
            summary: Summary::default(),
        };
        let top = t.intern(Term::Top);
        let bottom = t.intern(Term::Bottom);
        debug_assert_eq!((top, bottom), (Self::TOP, Self::BOTTOM));
        t
    }

    /// Number of distinct terms.
    pub fn len(&self) -> usize {
        self.terms.len()
    }

    /// Whether some existential restriction is over the named role `r`.
    pub fn has_some_over(&self, r: RoleId) -> bool {
        self.terms
            .iter()
            .any(|t| matches!(t, Term::Some(RoleExpr::Named(p), _) if *p == r))
    }

    /// The roles of the number restrictions and `ObjectHasSelf` restrictions: ones that must be
    /// simple in OWL 2 DL.
    pub fn restricted_roles(&self) -> impl Iterator<Item = RoleId> + '_ {
        self.terms.iter().filter_map(|t| match t {
            Term::Min(_, r, _) | Term::Max(_, r, _) | Term::SelfRestriction(r) => Some(r.role()),
            _ => None,
        })
    }

    /// Whether some restriction is over an inverse role.
    pub fn has_inverse_roles(&self) -> bool {
        self.summary.inverse_restriction
    }

    /// Always false: `Top` and `Bottom` exist from the start.
    pub fn is_empty(&self) -> bool {
        self.terms.is_empty()
    }

    /// The shape of `id`.
    pub fn get(&self, id: TermId) -> &Term {
        &self.terms[id.0 as usize]
    }

    fn intern(&mut self, term: Term) -> TermId {
        if let Some(&id) = self.index.get(&term) {
            return id;
        }
        let id = TermId(u32::try_from(self.terms.len()).expect("term arena exceeds u32 ids"));
        let keys = self.keys_of(&term);
        self.keys.push(keys);
        self.summary.note(&term);
        self.terms.push(term.clone());
        self.index.insert(term, id);
        id
    }

    /// Give class `c` the name Pellet would know it by (its IRI); call before any term mentions it.
    pub fn set_class_name(&mut self, c: ClassId, iri: &str) {
        set_name(&mut self.class_names, c.0, iri);
    }

    /// As [`Terms::set_class_name`] for a role; Pellet names the built-in properties
    /// `_TOP_OBJECT_PROPERTY_` and `_BOTTOM_OBJECT_PROPERTY_`.
    pub fn set_role_name(&mut self, r: RoleId, iri: &str) {
        set_name(&mut self.role_names, r.0, iri);
    }

    /// As [`Terms::set_class_name`] for an individual.
    pub fn set_individual_name(&mut self, i: IndividualId, name: &str) {
        set_name(&mut self.individual_names, i.0, name);
    }

    /// As [`Terms::set_class_name`] for a datatype.
    pub fn set_datatype_name(&mut self, d: DatatypeId, iri: &str) {
        set_name(&mut self.datatype_names, d.0, iri);
    }

    fn literal_hash(&self, l: &Literal) -> i32 {
        use pellet_hash::{afun, appl, name};
        let dt = Self::name_hash(&self.datatype_names, l.datatype.0, "datatype");
        appl(afun("literal", 3), &[name(&l.lexical), name(&l.lang), dt])
    }

    fn name_hash(names: &[i32], id: u32, kind: &str) -> i32 {
        names
            .get(id as usize)
            .copied()
            .filter(|&h| h != 0)
            .unwrap_or_else(|| pellet_hash::name(&format!("{kind}{id}")))
    }

    fn role_hash(&self, r: RoleExpr) -> i32 {
        let name = Self::name_hash(&self.role_names, r.role().0, "role");
        match r {
            RoleExpr::Named(_) => name,
            RoleExpr::Inverse(_) => pellet_hash::appl(pellet_hash::afun("inv", 1), &[name]),
        }
    }

    /// The Pellet hash codes of `term`'s normal form and of its negation, from those of its
    /// operands (Pellet normalises `or`, `some` and `max` to `not(and(..))`, `not(all(..))` and
    /// `not(min(..))`).
    fn keys_of(&self, term: &Term) -> Keys {
        use pellet_hash::{afun, appl, list};
        let not = |x: i32| appl(afun("not", 1), &[x]);
        let positive = |h: i32| Keys {
            term: h,
            negation: not(h),
        };
        let negative = |h: i32| Keys {
            term: not(h),
            negation: h,
        };
        let key = |t: &TermId| self.keys[t.0 as usize];
        match term {
            Term::Top => positive(pellet_hash::name("_TOP_")),
            Term::Bottom => negative(pellet_hash::name("_TOP_")),
            Term::Class(c) => positive(Self::name_hash(&self.class_names, c.0, "class")),
            Term::Nominal(i) => {
                let name = Self::name_hash(&self.individual_names, i.0, "individual");
                positive(appl(afun("value", 1), &[name]))
            }
            Term::SelfRestriction(r) => positive(appl(afun("self", 1), &[self.role_hash(*r)])),
            Term::Datatype(d) => positive(Self::name_hash(&self.datatype_names, d.0, "datatype")),
            Term::DataValue(l) => positive(appl(afun("value", 1), &[self.literal_hash(l)])),
            Term::RestrictedDatatype(base, facets) => {
                let facets: Vec<i32> = facets
                    .iter()
                    .map(|f| {
                        appl(
                            afun("facet", 2),
                            &[pellet_hash::name(&f.iri), self.literal_hash(&f.value)],
                        )
                    })
                    .collect();
                let base = Self::name_hash(&self.datatype_names, base.0, "datatype");
                positive(appl(afun("restrictedDatatype", 2), &[base, list(&facets)]))
            }
            Term::Not(x) => Keys {
                term: key(x).negation,
                negation: key(x).term,
            },
            Term::And(ops) => {
                let hashes: Vec<i32> = self
                    .in_order(ops, true)
                    .iter()
                    .map(|o| key(o).term)
                    .collect();
                positive(appl(afun("and", 1), &[list(&hashes)]))
            }
            Term::Or(ops) => {
                let hashes: Vec<i32> = self
                    .in_order(ops, false)
                    .iter()
                    .map(|o| key(o).negation)
                    .collect();
                negative(appl(afun("and", 1), &[list(&hashes)]))
            }
            Term::All(r, f) => positive(appl(afun("all", 2), &[self.role_hash(*r), key(f).term])),
            Term::AllChain(chain, f) => {
                let roles: Vec<i32> = chain.iter().map(|&r| self.role_hash(r)).collect();
                positive(appl(afun("all", 2), &[list(&roles), key(f).term]))
            }
            Term::Some(r, f) => {
                negative(appl(afun("all", 2), &[self.role_hash(*r), key(f).negation]))
            }
            Term::Min(n, r, f) => positive(self.min_hash(*n, *r, f)),
            Term::Max(n, r, f) => negative(self.min_hash(n + 1, *r, f)),
        }
    }

    fn min_hash(&self, n: u32, r: RoleExpr, f: &TermId) -> i32 {
        pellet_hash::appl(
            pellet_hash::afun("min", 3),
            &[
                self.role_hash(r),
                pellet_hash::int(n as i32),
                self.keys[f.0 as usize].term,
            ],
        )
    }

    /// Sort `terms` as `PelletVisitor` sorts the operands of an equivalence or disjointness axiom
    /// (`ATermUtils.toSet`): by the hash code of the term. Equal terms stay (and are adjacent): the
    /// caller decides what a repeated operand means. For a compound term the code is that of its
    /// normal form, which is not the raw one the visitor sorts by.
    pub fn sort_as_pellet(&self, terms: &mut [TermId]) {
        terms.sort_by_key(|t| (self.keys[t.0 as usize].term, *t));
    }

    /// The hash code Pellet gives the normalised term (the order of `Comparators.termComparator`).
    pub(crate) fn pellet_key(&self, t: TermId) -> i32 {
        self.keys[t.0 as usize].term
    }

    /// `operands` in Pellet's order (`ATermUtils.toSet`): by signed hash code of the normalised
    /// operand for `and`, of its negation for `or`; ties by id.
    fn in_order(&self, operands: &[TermId], is_and: bool) -> Vec<TermId> {
        let mut v = operands.to_vec();
        v.sort_by_key(|t| {
            let k = self.keys[t.0 as usize];
            (if is_and { k.term } else { k.negation }, *t)
        });
        v
    }

    pub fn top(&self) -> TermId {
        Self::TOP
    }

    pub fn bottom(&self) -> TermId {
        Self::BOTTOM
    }

    pub fn class(&mut self, c: ClassId) -> TermId {
        self.intern(Term::Class(c))
    }

    /// The term of named class `c`, if one was interned.
    pub fn find_class(&self, c: ClassId) -> Option<TermId> {
        self.index.get(&Term::Class(c)).copied()
    }

    pub fn nominal(&mut self, i: IndividualId) -> TermId {
        self.intern(Term::Nominal(i))
    }

    /// The term `{i}` if it was interned; never interns.
    pub fn find_nominal(&self, i: IndividualId) -> Option<TermId> {
        self.index.get(&Term::Nominal(i)).copied()
    }

    /// The term `min(n, r, filler)` if it was interned; never interns.
    pub fn find_min(&self, n: u32, r: RoleExpr, filler: TermId) -> Option<TermId> {
        self.index.get(&Term::Min(n, r, filler)).copied()
    }

    /// The term `max(n, r, filler)` if it was interned; never interns.
    pub fn find_max(&self, n: u32, r: RoleExpr, filler: TermId) -> Option<TermId> {
        self.index.get(&Term::Max(n, r, filler)).copied()
    }

    /// Negation; `not(Top)` is `Bottom`, `not(Bottom)` is `Top`, and a double
    /// negation is removed.
    pub fn not(&mut self, t: TermId) -> TermId {
        match *self.get(t) {
            Term::Top => Self::BOTTOM,
            Term::Bottom => Self::TOP,
            Term::Not(inner) => inner,
            _ => self.intern(Term::Not(t)),
        }
    }

    /// The negation of `t` if it already exists in the arena (it is then the only thing
    /// that can be in a label as the complement of `t`); never interns.
    pub fn find_not(&self, t: TermId) -> Option<TermId> {
        match *self.get(t) {
            Term::Top => Some(Self::BOTTOM),
            Term::Bottom => Some(Self::TOP),
            Term::Not(inner) => Some(inner),
            _ => self.index.get(&Term::Not(t)).copied(),
        }
    }

    /// The complement of `t` in negation normal form. Unlike [`Terms::not`] it is the term that
    /// can be in a label next to `t`: `not(some(r, C))` is `all(r, not C)`. Remembered, so that
    /// [`Terms::find_complement`] can answer later without interning.
    pub fn complement(&mut self, t: TermId) -> TermId {
        if let Some(c) = self.find_complement(t) {
            return c;
        }
        let c = self.nnf_polarity(t, false);
        self.complements.insert(t, c);
        self.complements.entry(c).or_insert(t);
        c
    }

    /// The complement of `t` if [`Terms::complement`] has made it; never interns.
    pub fn find_complement(&self, t: TermId) -> Option<TermId> {
        match self.get(t) {
            Term::Top
            | Term::Bottom
            | Term::Class(_)
            | Term::Nominal(_)
            | Term::SelfRestriction(_)
            | Term::Datatype(_)
            | Term::DataValue(_)
            | Term::RestrictedDatatype(..)
            | Term::Not(_) => self.find_not(t),
            _ => self.complements.get(&t).copied(),
        }
    }

    /// Intern the complement of the filler of every existential and number restriction, until
    /// nothing is new (a complement can hold a restriction of its own). Terms are only ever
    /// added, so each call looks at the terms added since the last one.
    pub fn intern_filler_complements(&mut self) {
        while self.fillers_scanned < self.terms.len() {
            let fillers: Vec<TermId> = self.terms[self.fillers_scanned..]
                .iter()
                .filter_map(|t| match *t {
                    Term::Some(_, f) | Term::Min(_, _, f) | Term::Max(_, _, f) => Some(f),
                    _ => None,
                })
                .collect();
            self.fillers_scanned = self.terms.len();
            for filler in fillers {
                self.complement(filler);
            }
        }
    }

    /// Intern the restrictions the guess rule adds to a nominal: `min(m, r, C)` and `max(m, r, C)`
    /// for each `max(n, r, C)` in the arena and each `m` from 1 to `n` (the tableau shares the
    /// arena read-only, so it cannot make them as it goes). Each call looks at the terms added
    /// since the last one.
    pub fn intern_guess_terms(&mut self) {
        let maxima: Vec<(u32, RoleExpr, TermId)> = self.terms[self.guesses_scanned..]
            .iter()
            .filter_map(|t| match *t {
                Term::Max(n, r, f) if n > 0 => Some((n, r, f)),
                _ => None,
            })
            .collect();
        for (n, r, f) in maxima {
            for m in 1..=n {
                self.min(m, r, f);
                self.max(m, r, f);
            }
        }
        self.guesses_scanned = self.terms.len();
    }

    /// Whether an individual is named in a class expression, as a nominal (`ObjectOneOf`,
    /// `ObjectHasValue`).
    pub fn has_nominals(&self) -> bool {
        self.summary.nominal
    }

    /// Does `t` name an individual anywhere in it?
    pub fn mentions_nominal(&self, t: TermId) -> bool {
        match self.get(t) {
            Term::Nominal(_) => true,
            Term::Not(c)
            | Term::Some(_, c)
            | Term::All(_, c)
            | Term::AllChain(_, c)
            | Term::Min(_, _, c)
            | Term::Max(_, _, c) => self.mentions_nominal(*c),
            Term::And(cs) | Term::Or(cs) => cs.iter().any(|&c| self.mentions_nominal(c)),
            _ => false,
        }
    }

    /// Whether some number restriction is in the arena, and whether one has a filler other than
    /// `Top` (Pellet's `hasCardinality` and `hasCardinalityQ`).
    pub fn number_restrictions(&self) -> (bool, bool) {
        (
            self.summary.number_restriction,
            self.summary.qualified_number_restriction,
        )
    }

    /// The roles and filler of every universal restriction (plain or over a chain) among the
    /// terms from index `start` on.
    pub fn universals_from(&self, start: usize) -> Vec<(Vec<RoleExpr>, TermId)> {
        self.terms[start..]
            .iter()
            .filter_map(|t| match t {
                Term::All(r, filler) => Some((vec![*r], *filler)),
                Term::AllChain(chain, filler) => Some((chain.to_vec(), *filler)),
                _ => None,
            })
            .collect()
    }

    /// The roles and filler of a universal restriction, plain or over a chain: `all(r, C)` is
    /// `([r], C)`.
    pub fn universal(&self, t: TermId) -> Option<(&[RoleExpr], TermId)> {
        match self.get(t) {
            Term::All(r, f) => Some((std::slice::from_ref(r), *f)),
            Term::AllChain(chain, f) => Some((chain, *f)),
            _ => None,
        }
    }

    /// Whether `t` is a universal restriction over one role or a chain.
    pub fn is_universal(&self, t: TermId) -> bool {
        matches!(self.get(t), Term::All(..) | Term::AllChain(..))
    }

    /// The restriction `self(r)` if it already exists in the arena; never interns.
    pub fn find_self(&self, r: RoleExpr) -> Option<TermId> {
        self.index.get(&Term::SelfRestriction(r)).copied()
    }

    /// `all(roles, filler)` if it already exists in the arena; never interns.
    pub fn find_universal(&self, roles: &[RoleExpr], filler: TermId) -> Option<TermId> {
        match roles {
            [] => Some(filler),
            [r] => self.find_all(*r, filler),
            _ => self
                .index
                .get(&Term::AllChain(roles.into(), filler))
                .copied(),
        }
    }

    /// The universal restriction `all(r, filler)` if it already exists in the arena; never
    /// interns.
    pub fn find_all(&self, r: RoleExpr, filler: TermId) -> Option<TermId> {
        self.index.get(&Term::All(r, filler)).copied()
    }

    /// Simplified conjunction: nested `And`s are flattened, `Top` operands and
    /// duplicates dropped, operands sorted. Any `Bottom` operand (or a
    /// complementary pair `x`, `not x`) gives `Bottom`; no operands give
    /// `Top`; a single operand is returned as is.
    pub fn and(&mut self, operands: impl IntoIterator<Item = TermId>) -> TermId {
        self.nary(operands, Self::TOP, Self::BOTTOM, Term::And)
    }

    /// The conjunction of `operands` (at least two, none itself a conjunction, `Top` or
    /// `Bottom`) if the arena has it; never interns.
    pub fn find_and(&self, operands: &[TermId]) -> Option<TermId> {
        let mut flat = operands.to_vec();
        flat.sort_unstable();
        flat.dedup();
        let ordered = self.in_order(&flat, true);
        self.index
            .get(&Term::And(ordered.into_boxed_slice()))
            .copied()
    }

    /// Dual of [`Terms::and`]: `Top` absorbs, `Bottom` is dropped, empty is
    /// `Bottom`.
    pub fn or(&mut self, operands: impl IntoIterator<Item = TermId>) -> TermId {
        self.nary(operands, Self::BOTTOM, Self::TOP, Term::Or)
    }

    /// Shared body of `and`/`or`: `unit` is dropped, `zero` absorbs.
    fn nary(
        &mut self,
        operands: impl IntoIterator<Item = TermId>,
        unit: TermId,
        zero: TermId,
        make: fn(Box<[TermId]>) -> Term,
    ) -> TermId {
        let is_and = unit == Self::TOP;
        let mut flat: Vec<TermId> = Vec::new();
        for op in operands {
            match self.get(op) {
                Term::And(inner) if is_and => flat.extend(inner.iter().copied()),
                Term::Or(inner) if !is_and => flat.extend(inner.iter().copied()),
                _ => flat.push(op),
            }
        }
        flat.retain(|&t| t != unit);
        if flat.contains(&zero) {
            return zero;
        }
        flat.sort_unstable();
        flat.dedup();
        let clash = flat
            .iter()
            .any(|&t| matches!(self.get(t), &Term::Not(n) if flat.contains(&n)));
        if clash {
            return zero;
        }
        match flat.len() {
            0 => unit,
            1 => flat[0],
            _ => {
                let ordered = self.in_order(&flat, is_and);
                self.intern(make(ordered.into_boxed_slice()))
            }
        }
    }

    pub fn some(&mut self, r: RoleExpr, filler: TermId) -> TermId {
        self.intern(Term::Some(r, filler))
    }

    pub fn all(&mut self, r: RoleExpr, filler: TermId) -> TermId {
        self.intern(Term::All(r, filler))
    }

    /// `all(roles, filler)`: the filler itself for no roles, [`Term::All`] for one.
    pub fn all_chain(&mut self, roles: &[RoleExpr], filler: TermId) -> TermId {
        match roles {
            [] => filler,
            [r] => self.all(*r, filler),
            _ => self.intern(Term::AllChain(roles.into(), filler)),
        }
    }

    pub fn min(&mut self, n: u32, r: RoleExpr, filler: TermId) -> TermId {
        self.intern(Term::Min(n, r, filler))
    }

    pub fn max(&mut self, n: u32, r: RoleExpr, filler: TermId) -> TermId {
        self.intern(Term::Max(n, r, filler))
    }

    pub fn self_restriction(&mut self, r: RoleExpr) -> TermId {
        self.intern(Term::SelfRestriction(r))
    }

    /// The named datatype `d` as a data range.
    pub fn datatype(&mut self, d: DatatypeId) -> TermId {
        self.intern(Term::Datatype(d))
    }

    /// `value(literal)`, also a one-element `DataOneOf`.
    pub fn data_value(&mut self, literal: Literal) -> TermId {
        self.intern(Term::DataValue(literal))
    }

    /// `DataOneOf`: Pellet's `or` of `value(literal)` terms, so none is `Bottom` and one is the
    /// value itself. (Pellet takes the order of the literals from the OWL API set it iterates;
    /// here, as for every `or`, the operands are in the order of their hash codes.)
    pub fn data_one_of(&mut self, literals: impl IntoIterator<Item = Literal>) -> TermId {
        let values: Vec<TermId> = literals.into_iter().map(|l| self.data_value(l)).collect();
        self.or(values)
    }

    /// `DataHasValue(p, literal)`: `some(p, value(literal))`.
    pub fn data_has_value(&mut self, p: RoleExpr, literal: Literal) -> TermId {
        let v = self.data_value(literal);
        self.some(p, v)
    }

    /// `DatatypeRestriction(base, facets...)`. With no facets Pellet warns and keeps the
    /// unrestricted base, which is what this returns.
    pub fn restricted_datatype(&mut self, base: DatatypeId, facets: Vec<Facet>) -> TermId {
        if facets.is_empty() {
            return self.datatype(base);
        }
        self.intern(Term::RestrictedDatatype(base, facets.into_boxed_slice()))
    }

    /// True for a named class (Pellet's `isPrimitive`).
    pub fn is_class(&self, t: TermId) -> bool {
        matches!(self.get(t), Term::Class(_))
    }

    /// Negation normal form: negation only in front of classes, nominals and
    /// self restrictions.
    pub fn nnf(&mut self, t: TermId) -> TermId {
        self.nnf_polarity(t, true)
    }

    /// NNF of `t` if `positive`, else of `not t`.
    fn nnf_polarity(&mut self, t: TermId, positive: bool) -> TermId {
        let term = self.get(t).clone();
        match (term, positive) {
            (Term::Top, true) | (Term::Bottom, false) => Self::TOP,
            (Term::Bottom, true) | (Term::Top, false) => Self::BOTTOM,
            (
                Term::Class(_)
                | Term::Nominal(_)
                | Term::SelfRestriction(_)
                | Term::Datatype(_)
                | Term::DataValue(_)
                | Term::RestrictedDatatype(..),
                true,
            ) => t,
            (
                Term::Class(_)
                | Term::Nominal(_)
                | Term::SelfRestriction(_)
                | Term::Datatype(_)
                | Term::DataValue(_)
                | Term::RestrictedDatatype(..),
                false,
            ) => self.intern(Term::Not(t)),
            (Term::Not(inner), p) => self.nnf_polarity(inner, !p),
            (Term::AllChain(..), true) => t,
            (Term::AllChain(..), false) => {
                unreachable!("a chain restriction is derived by the tableau and never negated")
            }
            (Term::And(ops), true) | (Term::Or(ops), false) => {
                let ops: Vec<_> = ops
                    .iter()
                    .map(|&o| self.nnf_polarity(o, positive))
                    .collect();
                self.and(ops)
            }
            (Term::Or(ops), true) | (Term::And(ops), false) => {
                let ops: Vec<_> = ops
                    .iter()
                    .map(|&o| self.nnf_polarity(o, positive))
                    .collect();
                self.or(ops)
            }
            (Term::Some(r, f), true) | (Term::All(r, f), false) => {
                let f = self.nnf_polarity(f, positive);
                self.some(r, f)
            }
            (Term::All(r, f), true) | (Term::Some(r, f), false) => {
                let f = self.nnf_polarity(f, positive);
                self.all(r, f)
            }
            (Term::Min(n, r, f), true) => {
                let f = self.nnf_polarity(f, true);
                self.min(n, r, f)
            }
            (Term::Max(n, r, f), true) => {
                let f = self.nnf_polarity(f, true);
                self.max(n, r, f)
            }
            // not (>= 0 r.C) is unsatisfiable; otherwise <= n-1.
            (Term::Min(0, ..), false) => Self::BOTTOM,
            (Term::Min(n, r, f), false) => {
                let f = self.nnf_polarity(f, true);
                self.max(n - 1, r, f)
            }
            (Term::Max(n, r, f), false) => {
                let f = self.nnf_polarity(f, true);
                self.min(n + 1, r, f)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const R: RoleExpr = RoleExpr::Named(RoleId(0));

    fn setup() -> (Terms, TermId, TermId, TermId) {
        let mut t = Terms::new();
        let a = t.class(ClassId(0));
        let b = t.class(ClassId(1));
        let c = t.class(ClassId(2));
        (t, a, b, c)
    }

    #[test]
    fn hash_consing_shares_ids() {
        let (mut t, a, b, _) = setup();
        assert_eq!(a, t.class(ClassId(0)));
        assert_ne!(a, b);
        let n = t.len();
        let s1 = t.some(R, a);
        let s2 = t.some(R, a);
        assert_eq!(s1, s2);
        assert_eq!(t.len(), n + 1);
        assert_ne!(s1, t.all(R, a));
        assert_ne!(s1, t.some(R.inverse(), a));
    }

    #[test]
    fn top_and_bottom_are_fixed() {
        let t = Terms::new();
        assert_eq!(t.get(t.top()), &Term::Top);
        assert_eq!(t.get(t.bottom()), &Term::Bottom);
        assert!(!t.is_empty());
    }

    #[test]
    fn inverse_is_involutive() {
        assert_eq!(R.inverse().inverse(), R);
        assert_eq!(R.inverse().role(), RoleId(0));
    }

    #[test]
    fn and_is_order_insensitive_and_flattens() {
        let (mut t, a, b, c) = setup();
        let ab = t.and([a, b]);
        assert_eq!(ab, t.and([b, a, a]));
        let abc = t.and([a, b, c]);
        let bc = t.and([b, c]);
        assert_eq!(abc, t.and([a, bc]));
        assert_eq!(abc, t.and([ab, c]));
    }

    #[test]
    fn and_simplifies() {
        let (mut t, a, ..) = setup();
        let (top, bot) = (t.top(), t.bottom());
        assert_eq!(t.and([]), top);
        assert_eq!(t.and([a]), a);
        assert_eq!(t.and([a, top]), a);
        assert_eq!(t.and([a, bot]), bot);
        let na = t.not(a);
        assert_eq!(t.and([a, na]), bot);
    }

    #[test]
    fn or_simplifies() {
        let (mut t, a, b, _) = setup();
        let (top, bot) = (t.top(), t.bottom());
        assert_eq!(t.or([]), bot);
        assert_eq!(t.or([a, bot]), a);
        assert_eq!(t.or([a, top]), top);
        let na = t.not(a);
        assert_eq!(t.or([a, na]), top);
        assert_eq!(t.or([a, b]), t.or([b, a]));
        assert_ne!(t.or([a, b]), t.and([a, b]));
    }

    #[test]
    fn not_simplifies() {
        let (mut t, a, ..) = setup();
        let (top, bot) = (t.top(), t.bottom());
        assert_eq!(t.not(top), bot);
        assert_eq!(t.not(bot), top);
        let na = t.not(a);
        assert_eq!(t.not(na), a);
    }

    #[test]
    fn nnf_pushes_negation_inward() {
        let (mut t, a, b, _) = setup();
        let nom = t.nominal(IndividualId(0));
        let (na, nb) = (t.not(a), t.not(b));

        let ab = t.and([a, b]);
        let n = t.not(ab);
        let expect = t.or([na, nb]);
        assert_eq!(t.nnf(n), expect);

        let s = t.some(R, ab);
        let n = t.not(s);
        let inner = t.or([na, nb]);
        let expect = t.all(R, inner);
        assert_eq!(t.nnf(n), expect);

        let al = t.all(R, a);
        let n = t.not(al);
        let expect = t.some(R, na);
        assert_eq!(t.nnf(n), expect);

        let n = t.not(nom);
        assert_eq!(t.nnf(n), n);
        let slf = t.self_restriction(R);
        let n = t.not(slf);
        assert_eq!(t.nnf(n), n);
    }

    #[test]
    fn nnf_cardinalities() {
        let (mut t, a, ..) = setup();
        let na = t.not(a);
        let min2 = t.min(2, R, a);
        let max1 = t.max(1, R, a);
        let n = t.not(min2);
        assert_eq!(t.nnf(n), max1);
        let n = t.not(max1);
        assert_eq!(t.nnf(n), min2);
        let min0 = t.min(0, R, a);
        let n = t.not(min0);
        assert_eq!(t.nnf(n), t.bottom());
        // negation inside a filler is normalised too
        let nn = t.not(na);
        let m = t.min(1, R, nn);
        assert_eq!(t.nnf(m), t.min(1, R, a));
    }

    #[test]
    fn complements_are_remembered_both_ways_and_found_without_interning() {
        let (mut t, a, b, _) = setup();
        let some = t.some(R, a);
        assert_eq!(t.find_complement(some), None, "not asked for yet");
        let comp = t.complement(some);
        let na = t.not(a);
        assert_eq!(comp, t.all(R, na));
        assert_eq!(t.find_complement(some), Some(comp));
        assert_eq!(t.find_complement(comp), Some(some));
        assert_eq!(t.complement(some), comp);
        // A literal's complement needs no memory.
        let nb = t.not(b);
        assert_eq!(t.find_complement(nb), Some(b));
        assert_eq!(t.find_complement(Terms::TOP), Some(Terms::BOTTOM));
        let max1 = t.max(1, R, a);
        assert_eq!(t.complement(max1), t.min(2, R, a));
    }

    #[test]
    fn number_restrictions_are_counted_by_qualification() {
        let (mut t, a, ..) = setup();
        assert_eq!(t.number_restrictions(), (false, false));
        t.max(1, R, Terms::TOP);
        assert_eq!(t.number_restrictions(), (true, false));
        t.min(2, R, a);
        assert_eq!(t.number_restrictions(), (true, true));
    }

    #[test]
    fn nnf_is_idempotent_and_fixes_nnf_terms() {
        let (mut t, a, b, _) = setup();
        let nb = t.not(b);
        let all = t.all(R, nb);
        let some = t.some(R, a);
        let ors = t.or([all, some]);
        let x = t.not(ors);
        let once = t.nnf(x);
        assert_eq!(t.nnf(once), once);
        assert_eq!(t.nnf(a), a);
        let top = t.top();
        assert_eq!(t.nnf(top), top);
    }

    fn lit(v: &str) -> Literal {
        Literal {
            lexical: v.into(),
            lang: "".into(),
            datatype: DatatypeId(1),
        }
    }

    fn facet(iri: &str, v: &str) -> Facet {
        Facet {
            iri: iri.into(),
            value: lit(v),
        }
    }

    #[test]
    fn data_terms_are_hash_consed() {
        let mut t = Terms::new();
        let (int, string) = (t.datatype(DatatypeId(0)), t.datatype(DatatypeId(1)));
        assert_eq!(int, t.datatype(DatatypeId(0)));
        assert_ne!(int, string);
        assert_eq!(t.data_value(lit("1")), t.data_value(lit("1")));
        assert_ne!(t.data_value(lit("1")), t.data_value(lit("2")));
        let r = t.restricted_datatype(DatatypeId(0), vec![facet("min", "1"), facet("max", "5")]);
        assert_eq!(
            r,
            t.restricted_datatype(DatatypeId(0), vec![facet("min", "1"), facet("max", "5")])
        );
        // The facet list keeps its order, as Pellet's does.
        assert_ne!(
            r,
            t.restricted_datatype(DatatypeId(0), vec![facet("max", "5"), facet("min", "1")])
        );
        // No facets: the base datatype.
        assert_eq!(t.restricted_datatype(DatatypeId(0), vec![]), int);
    }

    #[test]
    fn data_ranges_combine_with_the_boolean_constructors() {
        let mut t = Terms::new();
        let (int, string) = (t.datatype(DatatypeId(0)), t.datatype(DatatypeId(1)));
        assert_eq!(t.and([int, string]), t.and([string, int]));
        assert_ne!(t.and([int, string]), t.or([int, string]));
        let n = t.not(int);
        assert_eq!(t.and([int, n]), Terms::BOTTOM);
        assert_eq!(t.or([int, n]), Terms::TOP);
        // The complement of a data range is the negation, found without interning.
        assert_eq!(t.complement(int), n);
        let v = t.data_value(lit("1"));
        let r = t.restricted_datatype(DatatypeId(0), vec![facet("min", "1")]);
        for x in [v, r] {
            let nx = t.not(x);
            assert_eq!(t.nnf(nx), nx);
            assert_eq!(t.find_complement(x), Some(nx));
            assert_eq!(t.nnf(x), x);
        }
    }

    #[test]
    fn data_one_of_is_a_union_of_values() {
        let mut t = Terms::new();
        assert_eq!(t.data_one_of([]), Terms::BOTTOM);
        let one = t.data_value(lit("1"));
        assert_eq!(t.data_one_of([lit("1")]), one);
        let two = t.data_value(lit("2"));
        let any = t.data_one_of([lit("1"), lit("2")]);
        assert_eq!(any, t.or([one, two]));
        assert_eq!(any, t.data_one_of([lit("2"), lit("1"), lit("1")]));
        // not(oneOf) is the conjunction of the negated values.
        let n = t.not(any);
        let (n1, n2) = (t.not(one), t.not(two));
        assert_eq!(t.nnf(n), t.and([n1, n2]));
    }

    #[test]
    fn data_restrictions_are_restrictions_over_data_ranges() {
        let mut t = Terms::new();
        let int = t.datatype(DatatypeId(0));
        let v = t.data_value(lit("1"));
        assert_eq!(t.data_has_value(R, lit("1")), t.some(R, v));
        // Same normal form as the object restrictions.
        let some = t.some(R, int);
        let n = t.not(some);
        let not_int = t.not(int);
        assert_eq!(t.nnf(n), t.all(R, not_int));
        let max = t.max(2, R, int);
        let n = t.not(max);
        assert_eq!(t.nnf(n), t.min(3, R, int));
        assert_eq!(t.number_restrictions(), (true, true));
    }

    #[test]
    fn data_terms_leave_existing_ids_alone() {
        let mut t = Terms::new();
        let a = t.class(ClassId(0));
        t.datatype(DatatypeId(0));
        assert_eq!((t.top(), t.bottom(), a), (TermId(0), TermId(1), TermId(2)));
    }

    #[test]
    fn data_value_hashes_like_a_nominal_over_a_literal() {
        use pellet_hash::{afun, appl, name};
        let mut t = Terms::new();
        t.set_datatype_name(DatatypeId(1), "http://www.w3.org/2001/XMLSchema#string");
        let v = t.data_value(lit("abc"));
        let literal = appl(
            afun("literal", 3),
            &[
                name("abc"),
                name(""),
                name("http://www.w3.org/2001/XMLSchema#string"),
            ],
        );
        assert_eq!(
            t.keys[v.0 as usize].term,
            appl(afun("value", 1), &[literal])
        );
    }

    #[test]
    fn is_class_only_for_named() {
        let (mut t, a, ..) = setup();
        assert!(t.is_class(a));
        let s = t.some(R, a);
        assert!(!t.is_class(s));
        assert!(!t.is_class(t.top()));
    }
}

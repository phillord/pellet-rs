//! The datatype map and the satisfiability algorithm (Pellet `DatatypeReasonerImpl`).
//!
//! The question is: given literal nodes, each with a conjunction-of-disjunctions of data
//! ranges it must be in, some already holding a value (constants) and some not
//! (variables), and pairs of nodes that must differ, is there an assignment of values?
//! Each node's ranges are put in DNF and each conjunction is evaluated to a [`Range`]
//! ([`DatatypeReasoner::normalize`]); an infinite range always has a value to spare, so only
//! finite ranges and constants constrain anything. A variable whose range is larger
//! than the number of nodes it must differ from is dropped; a one-value range makes
//! a constant; what is left is matched (when all must differ) or searched.

use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;
use std::sync::Arc;

use num_bigint::BigInt;

use super::boolean::XsdBoolean;
use super::float::{FloatType, Width};
use super::inequalities::Inequalities;
use super::infinite::Undefined;
use super::length::XSD;
use super::lexical::{Lexical, LexicalType};
use super::matching::{greedy_clique, hall_violator};
use super::real::{self, NumericType, Shape};
use super::text::PlainText;
use super::time::{Kind, TimeType};
use super::xml_literal::XmlLiteral;
use super::{DataExpr, DatatypeError, Range, Restricted, UndefinedDatatypeHandling, Value};
use crate::options::{Interruption, Watch};
use crate::terms::{DatatypeId, Literal};

pub const RDFS_LITERAL: &str = "http://www.w3.org/2000/01/rdf-schema#Literal";
pub const RDF_PLAIN_LITERAL: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral";
pub const XSD_STRING: &str = "http://www.w3.org/2001/XMLSchema#string";
pub const RDF_XML_LITERAL: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral";
pub const XSD_BOOLEAN: &str = "http://www.w3.org/2001/XMLSchema#boolean";

/// A built-in datatype (Pellet `Datatype`).
pub trait Datatype: Send + Sync {
    /// The primitive datatype whose value space contains this one's.
    fn primitive(&self) -> DatatypeId;
    /// The value of a literal of this datatype.
    fn value(&self, literal: &Literal) -> Result<Value, DatatypeError>;
    /// The whole value space of the datatype.
    fn range(&self) -> Arc<dyn Restricted>;
    /// Whether a data assertion with a literal outside the lexical space makes the ontology
    /// inconsistent: so for the datatypes whose ill typed literals Pellet finds inconsistent.
    /// For the others it is declined.
    fn ill_typed_is_inconsistent(&self) -> bool {
        false
    }
}

/// A literal node of the completion graph, as the reasoner sees it (Pellet `Literal`).
#[derive(Clone, Debug, Default)]
pub struct DataNode {
    /// The value of a node that is a constant.
    pub value: Option<Value>,
    /// The data ranges the node is in; all of them.
    pub types: Vec<DataExpr>,
}

enum Entry {
    /// `rdfs:Literal`.
    Top,
    Core(Arc<dyn Datatype>),
    Defined(DataExpr),
    /// Named in the ontology without a definition.
    Declared,
}

/// The datatype map and the reasoner (Pellet `DatatypeReasonerImpl`).
pub struct DatatypeReasoner {
    iris: Vec<Box<str>>,
    entries: Vec<Entry>,
    by_iri: HashMap<Box<str>, DatatypeId>,
    undefined: UndefinedDatatypeHandling,
}

impl std::fmt::Debug for DatatypeReasoner {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DatatypeReasoner")
            .field("datatypes", &self.iris)
            .finish()
    }
}

impl Default for DatatypeReasoner {
    fn default() -> Self {
        Self::new()
    }
}

impl DatatypeReasoner {
    /// A reasoner knowing the core datatypes.
    pub fn new() -> Self {
        let mut r = DatatypeReasoner {
            iris: Vec::new(),
            entries: Vec::new(),
            by_iri: HashMap::new(),
            undefined: UndefinedDatatypeHandling::default(),
        };
        r.add(RDFS_LITERAL, Entry::Top);
        let plain = r.add_core(RDF_PLAIN_LITERAL, PlainText::plain_literal);
        r.add_strings(plain);
        r.add_core(XSD_BOOLEAN, XsdBoolean);
        r.add_numbers();
        r.add_times();
        for (local, width) in [("float", Width::Float), ("double", Width::Double)] {
            r.add_core(&format!("{XSD}{local}"), |id| FloatType { id, width });
        }
        for (local, kind) in Lexical::ALL {
            r.add_core(&format!("{XSD}{local}"), |id| LexicalType { kind, id });
        }
        r.add_core(RDF_XML_LITERAL, XmlLiteral);
        r
    }

    /// `xsd:string` and the string types derived from it, which share the primitive datatype
    /// `rdf:PlainLiteral`.
    fn add_strings(&mut self, plain: DatatypeId) {
        for (local, from) in PlainText::DERIVED {
            self.add_core(&format!("{XSD}{local}"), |name| {
                PlainText::derived(plain, name, from)
            });
        }
    }

    /// The date and time datatypes, each a primitive datatype but for `xsd:dateTimeStamp`, a
    /// subtype of `xsd:dateTime`.
    fn add_times(&mut self) {
        for (local, kind) in Kind::ALL {
            let time = self.add_core(&format!("{XSD}{local}"), |id| TimeType {
                kind,
                primitive: id,
                name: id,
                zoned_only: false,
            });
            if kind == Kind::DateTime {
                self.add_core(&format!("{XSD}dateTimeStamp"), |name| TimeType {
                    kind,
                    primitive: time,
                    name,
                    zoned_only: true,
                });
            }
        }
    }

    /// The numeric datatypes, which share the primitive datatype `owl:real`.
    fn add_numbers(&mut self) {
        let primitive = self.next_id();
        let number = |r: &mut Self, iri: &str, shape: Shape| {
            r.add_core(iri, |name| NumericType {
                primitive,
                name,
                shape,
            });
        };
        number(self, real::OWL_REAL, Shape::Real);
        number(self, real::OWL_RATIONAL, Shape::Rational);
        number(self, real::XSD_DECIMAL, Shape::Decimal);
        number(self, real::XSD_INTEGER, Shape::Integer(None, None));
        for (local, lo, hi) in real::DERIVED_INTEGERS {
            let shape = Shape::Integer(lo.map(BigInt::from), hi.map(BigInt::from));
            number(self, &format!("{XSD}{local}"), shape);
        }
    }

    pub fn with_undefined_handling(mut self, handling: UndefinedDatatypeHandling) -> Self {
        self.undefined = handling;
        self
    }

    /// The id the next datatype added gets.
    fn next_id(&self) -> DatatypeId {
        DatatypeId(self.entries.len() as u32)
    }

    /// Add the core datatype that `make` builds, given its id.
    fn add_core<T: Datatype + 'static>(
        &mut self,
        iri: &str,
        make: impl FnOnce(DatatypeId) -> T,
    ) -> DatatypeId {
        let datatype = make(self.next_id());
        self.add(iri, Entry::Core(Arc::new(datatype)))
    }

    fn add(&mut self, iri: &str, entry: Entry) -> DatatypeId {
        let id = self.next_id();
        self.iris.push(iri.into());
        self.entries.push(entry);
        self.by_iri.insert(iri.into(), id);
        id
    }

    /// The id of a datatype by IRI.
    pub fn lookup(&self, iri: &str) -> Option<DatatypeId> {
        self.by_iri.get(iri).copied()
    }

    /// The id of the datatype with this IRI, naming it as an undefined datatype if it is new
    /// (Pellet `declare`).
    pub fn declare(&mut self, iri: &str) -> DatatypeId {
        match self.lookup(iri) {
            Some(id) => id,
            None => self.add(iri, Entry::Declared),
        }
    }

    pub fn iri(&self, id: DatatypeId) -> Option<&str> {
        self.iris.get(id.0 as usize).map(|s| &**s)
    }

    /// Whether the datatype has a definition: it is a core datatype or defined by an axiom.
    pub fn is_defined(&self, id: DatatypeId) -> bool {
        !matches!(self.entry(id), Entry::Declared)
    }

    /// Give a declared datatype a definition (`DatatypeDefinition`). False if it is already
    /// defined, core or `rdfs:Literal`. The definition may use other defined datatypes,
    /// but not the datatype itself, directly or not: that is an error when it is evaluated.
    pub fn define(&mut self, id: DatatypeId, definition: DataExpr) -> bool {
        assert_ne!(
            definition,
            DataExpr::Named(id),
            "a datatype defined as itself"
        );
        match self.entries.get_mut(id.0 as usize) {
            Some(e @ Entry::Declared) => {
                *e = Entry::Defined(definition);
                true
            }
            _ => false,
        }
    }

    /// The definition of a datatype defined by an axiom.
    pub fn definition(&self, id: DatatypeId) -> Option<&DataExpr> {
        match self.entry(id) {
            Entry::Defined(d) => Some(d),
            _ => None,
        }
    }

    fn entry(&self, id: DatatypeId) -> &Entry {
        self.entries.get(id.0 as usize).unwrap_or(&Entry::Declared)
    }

    // ---- values ----

    /// The value of a literal (Pellet `getValue`).
    ///
    /// A literal of a datatype defined as another datatype, or as a restriction of one, is
    /// read as a literal of that datatype and must be in the defined range. Pellet does so for
    /// a restriction (`NamedDatatype`); a plain synonym it takes for an unknown datatype, whose
    /// literals are in no range, not even the one the synonym names (a deviation).
    /// A literal of any other defined datatype (a union, an intersection, a complement, an
    /// enumeration) is read as one of an unknown datatype, as Pellet does.
    pub fn value(&self, literal: &Literal) -> Result<Value, DatatypeError> {
        let id = literal.datatype;
        match self.entry(id) {
            Entry::Core(dt) => dt.value(literal),
            Entry::Defined(def) => {
                // This is also where a cyclic definition is found, so the recursion below ends.
                let range = match self.range(def, &mut vec![id]) {
                    // A union or an intersection is not the range of one datatype.
                    Err(DatatypeError::NotADataRange) => return self.undefined_value(literal),
                    range => range?,
                };
                let (
                    Range::Restricted(range),
                    DataExpr::Named(base) | DataExpr::Restricted(base, _),
                ) = (range, def)
                else {
                    return self.undefined_value(literal);
                };
                let value = self.value(&Literal {
                    datatype: *base,
                    ..literal.clone()
                });
                match value {
                    Ok(value) if range.contains(&value) => Ok(value),
                    Ok(_) | Err(DatatypeError::InvalidLiteral { .. }) => {
                        Err(DatatypeError::InvalidLiteral {
                            datatype: id,
                            lexical: literal.lexical.clone(),
                        })
                    }
                    Err(e) => Err(e),
                }
            }
            Entry::Top | Entry::Declared => self.undefined_value(literal),
        }
    }

    fn undefined_value(&self, literal: &Literal) -> Result<Value, DatatypeError> {
        match self.undefined {
            UndefinedDatatypeHandling::InfiniteString => {
                Ok(Undefined(literal.datatype).value(literal))
            }
            UndefinedDatatypeHandling::Empty => Err(DatatypeError::InvalidLiteral {
                datatype: literal.datatype,
                lexical: literal.lexical.clone(),
            }),
            UndefinedDatatypeHandling::Exception => {
                Err(DatatypeError::UnrecognizedDatatype(literal.datatype))
            }
        }
    }

    /// Whether a data assertion with this literal can hold in no model: it is outside the
    /// lexical space of a built-in datatype which [refutes](Datatype::ill_typed_is_inconsistent)
    /// such assertions.
    pub fn is_refuted_literal(&self, literal: &Literal) -> bool {
        match self.entry(literal.datatype) {
            Entry::Core(dt) => {
                dt.ill_typed_is_inconsistent()
                    && matches!(dt.value(literal), Err(DatatypeError::InvalidLiteral { .. }))
            }
            _ => false,
        }
    }

    /// Whether the literal is in the lexical space of its datatype (Pellet `validLiteral`).
    pub fn is_valid_literal(&self, literal: &Literal) -> Result<bool, DatatypeError> {
        match self.value(literal) {
            Ok(_) => Ok(true),
            Err(DatatypeError::InvalidLiteral { .. }) => Ok(false),
            Err(e) => Err(e),
        }
    }

    // ---- data ranges ----

    /// Replace each defined datatype by its definition, recursively.
    fn expand(&self, e: DataExpr, active: &mut Vec<DatatypeId>) -> Result<DataExpr, DatatypeError> {
        let all = |ops: Vec<DataExpr>, active: &mut Vec<DatatypeId>| {
            ops.into_iter()
                .map(|o| self.expand(o, active))
                .collect::<Result<Vec<_>, _>>()
        };
        Ok(match e {
            DataExpr::Named(id) => match self.entry(id) {
                Entry::Defined(def) => {
                    if active.contains(&id) {
                        return Err(DatatypeError::CyclicDefinition(id));
                    }
                    active.push(id);
                    let expanded = self.expand(def.clone(), active)?;
                    active.pop();
                    expanded
                }
                _ => DataExpr::Named(id),
            },
            DataExpr::Not(x) => DataExpr::Not(Box::new(self.expand(*x, active)?)),
            DataExpr::And(ops) => DataExpr::And(all(ops, active)?),
            DataExpr::Or(ops) => DataExpr::Or(all(ops, active)?),
            e => e,
        })
    }

    /// The range of one data range expression that is not a conjunction or a disjunction
    /// (Pellet `getDataRange`). `active` guards the definitions being evaluated.
    fn range(&self, e: &DataExpr, active: &mut Vec<DatatypeId>) -> Result<Range, DatatypeError> {
        match e {
            DataExpr::Top => Ok(Range::Trivial),
            DataExpr::Bottom => Ok(Range::Empty),
            DataExpr::Named(id) => match self.entry(*id) {
                Entry::Top => Ok(Range::Trivial),
                Entry::Core(dt) => Ok(Range::Restricted(dt.range())),
                Entry::Defined(def) => {
                    if active.contains(id) {
                        return Err(DatatypeError::CyclicDefinition(*id));
                    }
                    active.push(*id);
                    let r = self.range(def, active);
                    active.pop();
                    r
                }
                Entry::Declared => match self.undefined {
                    UndefinedDatatypeHandling::InfiniteString => {
                        Ok(Range::Restricted(Undefined(*id).range()))
                    }
                    UndefinedDatatypeHandling::Empty => Ok(Range::Empty),
                    UndefinedDatatypeHandling::Exception => {
                        Err(DatatypeError::UnrecognizedDatatype(*id))
                    }
                },
            },
            DataExpr::Restricted(base, facets) => {
                let Range::Restricted(mut range) = self.range(&DataExpr::Named(*base), active)?
                else {
                    return Err(DatatypeError::InvalidFacet {
                        facet: facets.first().map_or("", |f| &*f.iri).into(),
                    });
                };
                for f in facets {
                    let value = self
                        .value(&f.value)
                        .map_err(|_| DatatypeError::InvalidFacet {
                            facet: f.iri.clone(),
                        })?;
                    range = range.apply_facet(&f.iri, &value)?;
                }
                Range::Restricted(range).checked()
            }
            DataExpr::Not(x) => Ok(Range::Negated(Box::new(self.range(x, active)?))),
            DataExpr::Value(l) => Ok(Range::Enumeration(vec![self.value(l)?])),
            DataExpr::And(_) | DataExpr::Or(_) => Err(DatatypeError::NotADataRange),
        }
    }

    fn atom_range(&self, e: &DataExpr) -> Result<Range, DatatypeError> {
        self.range(e, &mut Vec::new())
    }

    /// The DNF of the conjunction of the ranges, with defined datatypes expanded.
    fn dnf(&self, ranges: &[DataExpr]) -> Result<Vec<DataExpr>, DatatypeError> {
        let and = DataExpr::and(ranges.to_vec());
        Ok(self.expand(and, &mut Vec::new())?.dnf())
    }

    /// The values common to the operands of a conjunction, as a range (Pellet
    /// `normalizeVarRanges`). An infinite result is [`Range::Trivial`]: it has values to spare
    /// for any number of inequalities. One that is not provably infinite is exact.
    fn normalize(&self, conjunction: &DataExpr) -> Result<Range, DatatypeError> {
        let ret = match conjunction {
            DataExpr::And(ops) => {
                let mut ranges = Vec::with_capacity(ops.len());
                for op in ops {
                    let r = self.atom_range(op)?;
                    if r.is_empty() {
                        return Ok(Range::Empty);
                    }
                    ranges.push(r);
                }
                self.intersect_all(&ranges).checked()?
            }
            e => self.atom_range(e)?,
        };
        Ok(if ret.is_empty() {
            Range::Empty
        } else if !ret.is_finite() {
            Range::Trivial
        } else {
            ret
        })
    }

    fn intersect_all(&self, ranges: &[Range]) -> Range {
        let mut pos_enums: Vec<(usize, &[Value])> = Vec::new();
        let mut neg_enums: Vec<&[Value]> = Vec::new();
        let mut pos_restrictions: Vec<&Arc<dyn Restricted>> = Vec::new();
        let mut neg_restrictions: Vec<&Arc<dyn Restricted>> = Vec::new();
        for (i, r) in ranges.iter().enumerate() {
            match r {
                Range::Enumeration(vs) => pos_enums.push((i, vs)),
                Range::Restricted(x) => pos_restrictions.push(x),
                Range::Negated(inner) => match &**inner {
                    Range::Enumeration(vs) => neg_enums.push(vs),
                    Range::Restricted(x) => neg_restrictions.push(x),
                    _ => {}
                },
                _ => {}
            }
        }

        // An enumeration is tested value by value against the other conjuncts.
        if let Some(&(smallest, values)) = pos_enums.iter().min_by_key(|(_, vs)| vs.len()) {
            let kept: Vec<Value> = values
                .iter()
                .filter(|v| {
                    ranges
                        .iter()
                        .enumerate()
                        .all(|(i, r)| i == smallest || r.contains(v))
                })
                .cloned()
                .collect();
            return Range::enumeration(kept);
        }

        // Only negative restrictions leave infinitely many values, as the domain is infinite.
        let Some((first, rest)) = pos_restrictions.split_first() else {
            return Range::Trivial;
        };
        // The primitive datatypes are disjoint.
        let primitive = first.primitive();
        if rest.iter().any(|r| r.primitive() != primitive) {
            return Range::Empty;
        }
        let mut rd = rest.iter().fold(Arc::clone(first), |rd, other| {
            rd.intersect(&***other, false)
        });
        for other in neg_restrictions {
            if !other.is_empty() && other.primitive() == primitive {
                rd = rd.intersect(&**other, true);
            }
        }
        if !neg_enums.is_empty() {
            let excluded: Vec<Value> = neg_enums.concat();
            rd = rd.exclude(&excluded);
        }
        Range::Restricted(rd)
    }

    /// The union of normalised disjuncts (Pellet `getDisjunction`): restricted ranges of one
    /// primitive datatype merged, enumerated values left out when a range has them.
    fn disjunction(mut ranges: Vec<Range>) -> Range {
        if ranges.len() == 1 {
            return ranges.remove(0);
        }
        if ranges.iter().any(|r| matches!(r, Range::Trivial)) {
            return Range::Trivial;
        }
        let mut by_primitive: Vec<Arc<dyn Restricted>> = Vec::new();
        let mut one_of: Vec<Value> = Vec::new();
        for r in ranges {
            match r {
                Range::Restricted(rd) => {
                    match by_primitive
                        .iter_mut()
                        .find(|m| m.primitive() == rd.primitive())
                    {
                        Some(m) => *m = m.union(&*rd),
                        None => by_primitive.push(rd),
                    }
                }
                Range::Enumeration(vs) => {
                    for v in vs {
                        if !one_of.contains(&v) {
                            one_of.push(v);
                        }
                    }
                }
                _ => {}
            }
        }
        one_of.retain(|v| !by_primitive.iter().any(|rd| rd.contains(v)));
        Range::Union {
            ranges: by_primitive,
            values: one_of,
        }
    }

    /// The range of the conjunction of the data ranges, or [`Range::Empty`].
    fn conjunction_range(&self, ranges: &[DataExpr]) -> Result<Range, DatatypeError> {
        self.union_range(&self.dnf(ranges)?)
    }

    /// The range of a disjunction of conjunctions, or [`Range::Empty`].
    fn union_range(&self, dnf: &[DataExpr]) -> Result<Range, DatatypeError> {
        let mut disjuncts = Vec::new();
        for d in dnf {
            let r = self.normalize(d)?;
            if matches!(r, Range::Trivial) {
                return Ok(Range::Trivial);
            }
            if !r.is_empty() {
                disjuncts.push(r);
            }
        }
        if disjuncts.is_empty() {
            Ok(Range::Empty)
        } else {
            Self::disjunction(disjuncts).checked()
        }
    }

    /// Whether at least `n` values are in all the ranges (Pellet `containsAtLeast`).
    pub fn contains_at_least(&self, n: usize, ranges: &[DataExpr]) -> Result<bool, DatatypeError> {
        Ok(self.conjunction_range(ranges)?.contains_at_least(n))
    }

    /// The values in all the ranges (Pellet `valueIterator`).
    ///
    /// Errors with [`DatatypeError::Unsupported`] if the ranges hold infinitely many values
    /// that cannot be listed, or are not known to be finite.
    pub fn values(
        &self,
        ranges: &[DataExpr],
    ) -> Result<Box<dyn Iterator<Item = Value>>, DatatypeError> {
        let r = self.conjunction_range(ranges)?;
        if r.is_enumerable() {
            Ok(r.values())
        } else {
            Err(DatatypeError::Unsupported(
                "listing the values of an infinite range",
            ))
        }
    }

    /// The values in all the ranges, if at most `max`.
    pub(crate) fn values_if_few(
        &self,
        ranges: &[DataExpr],
        max: usize,
    ) -> Result<Option<Vec<Value>>, DatatypeError> {
        let r = self.conjunction_range(ranges)?;
        Ok((!r.contains_at_least(max + 1) && r.is_enumerable()).then(|| r.values().collect()))
    }

    // ---- satisfiability ----

    /// Whether some value is in all the ranges (Pellet `isSatisfiable(Collection)`).
    pub fn is_satisfiable(&self, ranges: &[DataExpr]) -> Result<bool, DatatypeError> {
        self.is_satisfiable_nodes(
            &[DataNode {
                value: None,
                types: ranges.to_vec(),
            }],
            &[],
        )
    }

    /// Whether `value` is in all the ranges (Pellet `isSatisfiable(Collection, Object)`).
    pub fn is_satisfiable_with(
        &self,
        ranges: &[DataExpr],
        value: &Value,
    ) -> Result<bool, DatatypeError> {
        self.is_satisfiable_nodes(
            &[DataNode {
                value: Some(value.clone()),
                types: ranges.to_vec(),
            }],
            &[],
        )
    }

    /// Whether the nodes can take values in their ranges, the nodes of each pair in `neqs`
    /// (indices into `nodes`) taking different values (Pellet
    /// `isSatisfiable(Set<Literal>, Map<Literal, Set<Literal>>)`).
    pub fn is_satisfiable_nodes(
        &self,
        nodes: &[DataNode],
        neqs: &[(usize, usize)],
    ) -> Result<bool, DatatypeError> {
        let mut watch = Watch::default();
        let ne = Inequalities::from_pairs(nodes.len(), neqs, &mut watch)?;
        self.is_satisfiable_nodes_watched(nodes, ne, &mut watch)
    }

    /// [`Self::is_satisfiable_nodes`] for inequalities held as sets ([`Inequalities`]), and a
    /// run that may be stopped: the answer is then [`DatatypeError::Interrupted`].
    pub(crate) fn is_satisfiable_nodes_watched(
        &self,
        nodes: &[DataNode],
        ne: Inequalities,
        watch: &mut Watch,
    ) -> Result<bool, DatatypeError> {
        if ne.has_clash() {
            return Ok(false);
        }
        // Nodes with the same ranges share their normal form.
        let mut shared: HashMap<&[DataExpr], Rc<[DataExpr]>> = HashMap::new();
        let mut dnfs = Vec::with_capacity(nodes.len());
        for node in nodes {
            watch.now()?;
            if let Some(dnf) = shared.get(&node.types[..]) {
                dnfs.push(dnf.clone());
                continue;
            }
            let mut dnf = self.dnf(&node.types)?;
            dnf.retain(|d| *d != DataExpr::Bottom);
            let dnf: Rc<[DataExpr]> = dnf.into();
            shared.insert(&node.types, dnf.clone());
            dnfs.push(dnf);
        }
        let values: Vec<Option<Value>> = nodes.iter().map(|n| n.value.clone()).collect();
        self.solve(dnfs, values, ne, watch)
    }

    /// Pellet's private `isSatisfiable(consts, vars, dnfTypes, constValues, ne)`: `values[i]`
    /// is the value of constant `i` and `None` for a variable.
    fn solve(
        &self,
        dnfs: Vec<Rc<[DataExpr]>>,
        mut values: Vec<Option<Value>>,
        mut ne: Inequalities,
        watch: &mut Watch,
    ) -> Result<bool, DatatypeError> {
        let n = dnfs.len();

        // 1. Obvious unsatisfiability: a node with no disjunct left.
        if dnfs.iter().any(|drs| drs.is_empty()) {
            return Ok(false);
        }

        // 2. The range of each variable; a constant must be in one of its node's disjuncts.
        // Nodes with the same disjuncts share their range.
        let trivial = Rc::new(Range::Trivial);
        let mut ranges: HashMap<*const DataExpr, Rc<Range>> = HashMap::new();
        let mut normalized: Vec<Rc<Range>> = Vec::with_capacity(n);
        for i in 0..n {
            watch.now()?;
            if let Some(value) = &values[i] {
                if !self.contained_in_any(value, &dnfs[i])? {
                    return Ok(false);
                }
                normalized.push(trivial.clone());
            } else if let Some(range) = ranges.get(&dnfs[i].as_ptr()) {
                normalized.push(range.clone());
            } else {
                let range = self.union_range(&dnfs[i])?;
                if matches!(range, Range::Empty) {
                    return Ok(false);
                }
                let range = Rc::new(range);
                ranges.insert(dnfs[i].as_ptr(), range.clone());
                normalized.push(range);
            }
        }

        let mut vars: BTreeSet<usize> = (0..n).filter(|&i| values[i].is_none()).collect();

        // A variable with a range bigger than its inequalities can always be given a value
        // last, so it and its inequalities go; one with a single value is a constant.
        for i in vars.clone() {
            watch.now()?;
            let dr = &normalized[i];
            if matches!(**dr, Range::Trivial) || dr.contains_at_least(ne.degree(i) + 1) {
                vars.remove(&i);
                ne.remove(i);
            } else if dr.is_empty() {
                return Ok(false);
            } else if dr.is_finite() && dr.is_enumerable() && !dr.contains_at_least(2) {
                values[i] = dr.values().next();
                vars.remove(&i);
                normalized[i] = trivial.clone();
            }
        }

        // Constants differ from the constants they must differ from.
        for i in (0..n).filter(|&i| values[i].is_some()) {
            for j in ne.neighbours(i) {
                watch.step()?;
                if values[j].is_some() && values[i] == values[j] {
                    return Ok(false);
                }
            }
        }

        // The sizes may have changed with the constants taken out.
        for i in vars.clone() {
            watch.now()?;
            if normalized[i].contains_at_least(ne.degree(i) + 1) {
                vars.remove(&i);
                ne.remove(i);
            }
        }

        // What is left are finite ranges, tied together by inequalities. Each connected group
        // is matched or searched.
        let is_constant = |i: usize| values[i].is_some();
        let constants = ne.constants_of_blocks(is_constant);
        let mut remaining = vars;
        while let Some(&first) = remaining.iter().next() {
            let group = ne.component(first, &mut remaining, watch)?;
            if !assignable(&group, &normalized, &ne, (&values, &constants), watch)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn contained_in_any(
        &self,
        value: &Value,
        disjuncts: &[DataExpr],
    ) -> Result<bool, DatatypeError> {
        for d in disjuncts {
            let mut all = true;
            for op in d.conjuncts() {
                if !self.atom_range(op)?.contains(value) {
                    all = false;
                    break;
                }
            }
            if all {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

/// Whether the variables of one connected `group` can take values from their finite ranges
/// that differ from those of their neighbours, which are variables of the group or constants
/// (`consts`: the values, and the constants of each block of `ne`).
///
/// Values are numbered and each domain loses the values of its constant neighbours. When
/// every pair of variables must differ (the usual case: `min n` over a finite range) this is
/// a bipartite matching, solved exactly by augmenting paths, so `min 53` over 52 values is
/// refused at once. Otherwise a greedy clique of the group is matched, which is necessary,
/// and the rest is searched with the smallest domain first and forward checking.
///
/// Nothing here is quadratic in the group while its inequalities are cliques and bipartite
/// blocks that cover it: variables with the same range and no constant neighbour share a
/// domain, and the adjacency lists the search needs are only made if it is reached.
fn assignable(
    group: &[usize],
    normalized: &[Rc<Range>],
    ne: &Inequalities,
    consts: (&[Option<Value>], &[[Vec<usize>; 2]]),
    watch: &mut Watch,
) -> Result<bool, Interruption> {
    let (values, block_constants) = consts;
    let is_constant = |j: usize| values[j].is_some();
    let mut numbers: HashMap<Value, usize> = HashMap::new();
    let mut shared: HashMap<*const Range, Rc<BTreeSet<usize>>> = HashMap::new();
    let mut domains: Vec<Rc<BTreeSet<usize>>> = Vec::with_capacity(group.len());
    for &i in group {
        let forbidden: Vec<&Value> = ne
            .constant_neighbours(i, is_constant, block_constants)
            .filter_map(|j| values[j].as_ref())
            .collect();
        let range = &normalized[i];
        if forbidden.is_empty() {
            if let Some(domain) = shared.get(&Rc::as_ptr(range)) {
                domains.push(domain.clone());
                continue;
            }
        }
        let mut domain = BTreeSet::new();
        for v in range.values() {
            watch.step()?;
            if !forbidden.contains(&&v) {
                let next = numbers.len();
                domain.insert(*numbers.entry(v).or_insert(next));
            }
        }
        if domain.is_empty() {
            return Ok(false);
        }
        let domain = Rc::new(domain);
        if forbidden.is_empty() {
            shared.insert(Rc::as_ptr(range), domain.clone());
        }
        domains.push(domain);
    }
    let position: HashMap<usize, usize> = group.iter().enumerate().map(|(p, &i)| (i, p)).collect();
    // Each of the group is a variable, and so are its neighbours that are in the group.
    let adjacent = |a: usize, b: usize| ne.adjacent(group[a], group[b]);
    let degree = |a: usize| ne.degree(group[a]);
    let clique = greedy_clique(group.len(), degree, adjacent, watch)?;
    if clique.len() > numbers.len() || hall_violator(&clique, &domains, watch)?.is_some() {
        return Ok(false);
    }
    if clique.len() == group.len() {
        return Ok(true);
    }
    let adjacent: Vec<Vec<usize>> = group
        .iter()
        .map(|&i| {
            watch.now()?;
            let mut others: Vec<usize> = ne
                .neighbours(i)
                .filter_map(|j| position.get(&j).copied())
                .collect();
            others.sort_unstable();
            others.dedup();
            Ok(others)
        })
        .collect::<Result<_, Interruption>>()?;
    let domains = domains.iter().map(|d| (**d).clone()).collect();
    search(&adjacent, domains, &mut vec![false; group.len()], watch)
}

/// Backtracking over the vertices not `done`: take the one with the fewest values left, try
/// each, and take the value from its neighbours' domains.
fn search(
    adjacent: &[Vec<usize>],
    domains: Vec<BTreeSet<usize>>,
    done: &mut Vec<bool>,
    watch: &mut Watch,
) -> Result<bool, Interruption> {
    let Some(v) = (0..domains.len())
        .filter(|&v| !done[v])
        .min_by_key(|&v| domains[v].len())
    else {
        return Ok(true);
    };
    done[v] = true;
    for &value in &domains[v] {
        watch.now()?;
        let mut next = domains.clone();
        let fits = adjacent[v].iter().all(|&w| {
            done[w] || {
                next[w].remove(&value);
                !next[w].is_empty()
            }
        });
        if fits && search(adjacent, next, done, watch)? {
            done[v] = false;
            return Ok(true);
        }
    }
    done[v] = false;
    Ok(false)
}

mod few;
pub use few::{MAX_MATCHED_RANGE_VALUES, MAX_RANGE_VALUES};
#[cfg(test)]
mod tests;

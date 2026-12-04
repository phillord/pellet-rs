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
use std::sync::Arc;

use num_bigint::BigInt;

use super::boolean::XsdBoolean;
use super::float::{FloatType, Width};
use super::infinite::Undefined;
use super::length::XSD;
use super::lexical::{Lexical, LexicalType};
use super::real::{self, NumericType, Shape};
use super::text::PlainText;
use super::time::{Kind, TimeType};
use super::xml_literal::XmlLiteral;
use super::{DataExpr, DatatypeError, Range, Restricted, UndefinedDatatypeHandling, Value};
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
        let plain = DatatypeId(r.entries.len() as u32);
        r.add(
            RDF_PLAIN_LITERAL,
            Entry::Core(Arc::new(PlainText::plain_literal(plain))),
        );
        r.add_strings(plain);
        let boolean = DatatypeId(r.entries.len() as u32);
        r.add(XSD_BOOLEAN, Entry::Core(Arc::new(XsdBoolean(boolean))));
        r.add_numbers();
        r.add_times();
        for (local, width) in [("float", Width::Float), ("double", Width::Double)] {
            let id = DatatypeId(r.entries.len() as u32);
            r.add(
                &format!("{XSD}{local}"),
                Entry::Core(Arc::new(FloatType { id, width })),
            );
        }
        for (local, kind) in Lexical::ALL {
            let id = DatatypeId(r.entries.len() as u32);
            r.add(
                &format!("{XSD}{local}"),
                Entry::Core(Arc::new(LexicalType { kind, id })),
            );
        }
        let xml = DatatypeId(r.entries.len() as u32);
        r.add(RDF_XML_LITERAL, Entry::Core(Arc::new(XmlLiteral(xml))));
        r
    }

    /// `xsd:string` and the string types derived from it, which share the primitive datatype
    /// `rdf:PlainLiteral`.
    fn add_strings(&mut self, plain: DatatypeId) {
        for (local, from) in PlainText::DERIVED {
            let name = DatatypeId(self.entries.len() as u32);
            let ty = PlainText::derived(plain, name, from);
            self.add(&format!("{XSD}{local}"), Entry::Core(Arc::new(ty)));
        }
    }

    /// The date and time datatypes, each a primitive datatype but for `xsd:dateTimeStamp`, a
    /// subtype of `xsd:dateTime`.
    fn add_times(&mut self) {
        for (local, kind) in Kind::ALL {
            let id = DatatypeId(self.entries.len() as u32);
            let ty = TimeType {
                kind,
                primitive: id,
                name: id,
                zoned_only: false,
            };
            self.add(&format!("{XSD}{local}"), Entry::Core(Arc::new(ty)));
            if kind == Kind::DateTime {
                let stamp = TimeType {
                    kind,
                    primitive: id,
                    name: DatatypeId(id.0 + 1),
                    zoned_only: true,
                };
                self.add(&format!("{XSD}dateTimeStamp"), Entry::Core(Arc::new(stamp)));
            }
        }
    }

    /// The numeric datatypes, which share the primitive datatype `owl:real`.
    fn add_numbers(&mut self) {
        let primitive = DatatypeId(self.entries.len() as u32);
        let number = |r: &mut Self, iri: &str, shape: Shape| {
            let name = DatatypeId(r.entries.len() as u32);
            let ty = NumericType {
                primitive,
                name,
                shape,
            };
            r.add(iri, Entry::Core(Arc::new(ty)));
        };
        number(self, real::OWL_REAL, Shape::Real);
        number(self, real::OWL_RATIONAL, Shape::Rational);
        number(self, real::XSD_DECIMAL, Shape::Decimal);
        number(self, real::XSD_INTEGER, Shape::Integer(None, None));
        for (local, lo, hi) in real::DERIVED_INTEGERS {
            let shape = Shape::Integer(lo.map(BigInt::from), hi.map(BigInt::from));
            number(
                self,
                &format!("http://www.w3.org/2001/XMLSchema#{local}"),
                shape,
            );
        }
    }

    pub fn with_undefined_handling(mut self, handling: UndefinedDatatypeHandling) -> Self {
        self.undefined = handling;
        self
    }

    fn add(&mut self, iri: &str, entry: Entry) -> DatatypeId {
        let id = DatatypeId(self.entries.len() as u32);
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
    pub fn value(&self, literal: &Literal) -> Result<Value, DatatypeError> {
        let id = literal.datatype;
        match self.entry(id) {
            Entry::Core(dt) => dt.value(literal),
            Entry::Defined(def) => {
                // This is also where a cyclic definition is found, so the recursion below ends.
                let range = self.range(def, &mut vec![id])?;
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
        let n = nodes.len();
        let mut ne: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
        for &(a, b) in neqs {
            if a == b {
                return Ok(false);
            }
            ne[a].insert(b);
            ne[b].insert(a);
        }
        let mut dnfs = Vec::with_capacity(n);
        for node in nodes {
            dnfs.push(self.dnf(&node.types)?);
        }
        let values: Vec<Option<Value>> = nodes.iter().map(|n| n.value.clone()).collect();
        self.solve(dnfs, values, ne)
    }

    /// Whether `node` is a variable with more values in its ranges than the `differences` it
    /// takes part in. It can then be given a value after all the nodes it must differ from, so
    /// [`Self::is_satisfiable_nodes`] answers the same with its pairs left out of `neqs`, which
    /// saves listing the pairs of a large set of values.
    pub fn has_value_to_spare(
        &self,
        node: &DataNode,
        differences: usize,
    ) -> Result<bool, DatatypeError> {
        if node.value.is_some() {
            return Ok(false);
        }
        let mut disjuncts = self.dnf(&node.types)?;
        disjuncts.retain(|d| *d != DataExpr::Bottom);
        if disjuncts.is_empty() {
            return Ok(false);
        }
        Ok(self
            .union_range(&disjuncts)?
            .contains_at_least(differences + 1))
    }

    /// Pellet's private `isSatisfiable(consts, vars, dnfTypes, constValues, ne)`: `values[i]`
    /// is the value of constant `i` and `None` for a variable.
    fn solve(
        &self,
        mut dnfs: Vec<Vec<DataExpr>>,
        mut values: Vec<Option<Value>>,
        mut ne: Vec<BTreeSet<usize>>,
    ) -> Result<bool, DatatypeError> {
        let n = dnfs.len();

        // 1. Obvious unsatisfiability: a node with no disjunct left.
        for drs in &mut dnfs {
            drs.retain(|d| *d != DataExpr::Bottom);
            if drs.is_empty() {
                return Ok(false);
            }
        }

        // 2. The range of each variable; a constant must be in one of its node's disjuncts.
        let mut normalized: Vec<Range> = Vec::with_capacity(n);
        for i in 0..n {
            if let Some(value) = &values[i] {
                if !self.contained_in_any(value, &dnfs[i])? {
                    return Ok(false);
                }
                normalized.push(Range::Trivial);
            } else {
                let range = self.union_range(&dnfs[i])?;
                if matches!(range, Range::Empty) {
                    return Ok(false);
                }
                normalized.push(range);
            }
        }

        let mut vars: BTreeSet<usize> = (0..n).filter(|&i| values[i].is_none()).collect();

        // A variable with a range bigger than its inequalities can always be given a value
        // last, so it and its inequalities go; one with a single value is a constant.
        for i in vars.clone() {
            let dr = &normalized[i];
            if matches!(dr, Range::Trivial) || dr.contains_at_least(ne[i].len() + 1) {
                vars.remove(&i);
                remove_inequalities(&mut ne, i);
            } else if dr.is_empty() {
                return Ok(false);
            } else if dr.is_finite() && dr.is_enumerable() && !dr.contains_at_least(2) {
                values[i] = dr.values().next();
                vars.remove(&i);
                normalized[i] = Range::Trivial;
            }
        }

        // Constants differ from the constants they must differ from.
        for i in 0..n {
            if values[i].is_none() {
                continue;
            }
            for j in ne[i].clone() {
                if values[j].is_some() {
                    if values[i] == values[j] {
                        return Ok(false);
                    }
                    ne[i].remove(&j);
                    ne[j].remove(&i);
                }
            }
        }

        // The sizes may have changed with the constants taken out.
        for i in vars.clone() {
            if normalized[i].contains_at_least(ne[i].len() + 1) {
                vars.remove(&i);
                remove_inequalities(&mut ne, i);
            }
        }

        // What is left are finite ranges, tied together by inequalities. Each connected group
        // is matched or searched.
        let mut remaining = vars;
        while let Some(&first) = remaining.iter().next() {
            let mut group = vec![first];
            remaining.remove(&first);
            let mut next = 0;
            while next < group.len() {
                for &j in &ne[group[next]] {
                    if remaining.remove(&j) {
                        group.push(j);
                    }
                }
                next += 1;
            }
            if !assignable(&group, &normalized, &ne, &values) {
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

/// Take variable `x` out of the inequalities of the others (the inequalities are symmetric).
fn remove_inequalities(ne: &mut [BTreeSet<usize>], x: usize) {
    for y in std::mem::take(&mut ne[x]) {
        ne[y].remove(&x);
    }
}

/// Whether the variables of one connected `group` can take values from their finite ranges
/// that differ from those of their neighbours, which are variables of the group or constants.
///
/// Values are numbered and each domain loses the values of its constant neighbours. When
/// every pair of variables must differ (the usual case: `min n` over a finite range) this is
/// a bipartite matching, solved exactly by augmenting paths, so `min 53` over 52 values is
/// refused at once. Otherwise a greedy clique of the group is matched, which is necessary,
/// and the rest is searched with the smallest domain first and forward checking.
fn assignable(
    group: &[usize],
    normalized: &[Range],
    ne: &[BTreeSet<usize>],
    consts: &[Option<Value>],
) -> bool {
    let mut numbers: HashMap<Value, usize> = HashMap::new();
    let mut domains: Vec<BTreeSet<usize>> = Vec::with_capacity(group.len());
    for &i in group {
        let forbidden: Vec<&Value> = ne[i].iter().filter_map(|&j| consts[j].as_ref()).collect();
        let mut domain = BTreeSet::new();
        for v in normalized[i].values() {
            if !forbidden.contains(&&v) {
                let next = numbers.len();
                domain.insert(*numbers.entry(v).or_insert(next));
            }
        }
        if domain.is_empty() {
            return false;
        }
        domains.push(domain);
    }
    let position: HashMap<usize, usize> = group.iter().enumerate().map(|(p, &i)| (i, p)).collect();
    let adjacent: Vec<Vec<usize>> = group
        .iter()
        .map(|&i| {
            let mut others: Vec<usize> = ne[i]
                .iter()
                .filter_map(|j| position.get(j).copied())
                .collect();
            others.sort_unstable();
            others
        })
        .collect();
    let clique = greedy_clique(&adjacent);
    if clique.len() > numbers.len() || !matchable(&clique, &domains) {
        return false;
    }
    clique.len() == group.len() || search(&adjacent, domains, &mut vec![false; group.len()])
}

/// A set of pairwise adjacent vertices, grown from the vertex of highest degree. Each list of
/// `adjacent` is in ascending order.
fn greedy_clique(adjacent: &[Vec<usize>]) -> Vec<usize> {
    let mut order: Vec<usize> = (0..adjacent.len()).collect();
    order.sort_by_key(|&v| std::cmp::Reverse(adjacent[v].len()));
    let mut clique: Vec<usize> = Vec::new();
    for v in order {
        if clique.iter().all(|c| adjacent[v].binary_search(c).is_ok()) {
            clique.push(v);
        }
    }
    clique
}

/// Whether each of `vertices` can be given its own value from its domain (Hall's condition,
/// by Kuhn's augmenting paths).
fn matchable(vertices: &[usize], domains: &[BTreeSet<usize>]) -> bool {
    fn augment(
        v: usize,
        domains: &[BTreeSet<usize>],
        owner: &mut HashMap<usize, usize>,
        seen: &mut BTreeSet<usize>,
    ) -> bool {
        for &value in &domains[v] {
            if !seen.insert(value) {
                continue;
            }
            let free = match owner.get(&value) {
                None => true,
                Some(&other) => augment(other, domains, owner, seen),
            };
            if free {
                owner.insert(value, v);
                return true;
            }
        }
        false
    }
    let mut owner = HashMap::new();
    vertices
        .iter()
        .all(|&v| augment(v, domains, &mut owner, &mut BTreeSet::new()))
}

/// Backtracking over the vertices not `done`: take the one with the fewest values left, try
/// each, and take the value from its neighbours' domains.
fn search(adjacent: &[Vec<usize>], domains: Vec<BTreeSet<usize>>, done: &mut Vec<bool>) -> bool {
    let Some(v) = (0..domains.len())
        .filter(|&v| !done[v])
        .min_by_key(|&v| domains[v].len())
    else {
        return true;
    };
    done[v] = true;
    for &value in &domains[v] {
        let mut next = domains.clone();
        let fits = adjacent[v].iter().all(|&w| {
            done[w] || {
                next[w].remove(&value);
                !next[w].is_empty()
            }
        });
        if fits && search(adjacent, next, done) {
            done[v] = false;
            return true;
        }
    }
    done[v] = false;
    false
}

mod few;
#[cfg(test)]
mod tests;

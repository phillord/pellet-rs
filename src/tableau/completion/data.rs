//! Literal nodes and the data rules (Pellet `Literal`, `DataSatisfiabilityRule` and
//! `DataCardinalityRule`).
//!
//! A data property is a role whose successors are literal nodes. The label of a literal is
//! `Top` (`rdfs:Literal`) and the data ranges it must be in; a literal may have a value (one made
//! for a data value, `DataHasValue` or a data assertion) and then it is a nominal, one node for
//! each value. Whatever is added to a literal is checked at once, as Pellet's `Literal.addType`
//! does: the datatype reasoner must find a value in all its ranges ([`Completion::check_literal`]).
//! The rules run on the individuals: [`apply`] checks the literals of an individual together
//! when some must differ (Pellet `DataSatisfiabilityRule`), and a minimum cardinality against the
//! data ranges the individual has for the role (`DataCardinalityRule`).
//!
//! Not ported: a variable literal whose ranges leave a single value is merged into the literal
//! of that value in Pellet (`Literal.checkClash`); here it stays a variable, which the
//! checks above see the same way (two such literals that must differ are found unsatisfiable by
//! the reasoner). Pellet's merge misses an unsatisfiability there, so it is not copied
//! (docs/deviations.md, TASK-168).

use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

use crate::datatypes::{DataExpr, DataNode, DatatypeError, DatatypeReasoner};
use crate::reasoner::Unsupported;
use crate::tableau::clash::{Clash, ClashKind};
use crate::tableau::completion::strategy::Completion;
use crate::tableau::depset::DepSet;
use crate::tableau::graph::NodeId;
use crate::tableau::label::Bucket;
use crate::terms::{RoleExpr, Term, TermId};

/// The datatype reasoner of a test that was not given one: the core datatypes.
pub(super) fn default_reasoner() -> &'static DatatypeReasoner {
    static CORE: OnceLock<DatatypeReasoner> = OnceLock::new();
    CORE.get_or_init(DatatypeReasoner::new)
}

impl<'a> Completion<'a> {
    pub fn datatypes(&self) -> &'a DatatypeReasoner {
        self.datatypes
    }

    /// The datatype reasoner could not answer: the test cannot go on, so end this branch and
    /// remember why (the run reports it as unsupported).
    fn data_failure(&mut self, node: NodeId, error: DatatypeError) {
        self.refuse(
            node,
            DepSet::independent(),
            format!("datatype reasoning: {error}"),
        );
    }

    /// Decline to go on: end this branch and remember why (the run reports it as unsupported).
    pub(super) fn refuse(&mut self, node: NodeId, ds: DepSet, why: String) {
        self.failure.get_or_insert_with(|| Unsupported::new(why));
        self.graph_mut().set_clash(Clash::unexplained(node, ds));
    }

    /// A new literal with no value, an `rdfs:Literal` so far (Pellet `ABox.addLiteral(ds)`).
    pub fn add_fresh_literal(&mut self, ds: DepSet) -> NodeId {
        self.graph.add_literal(self.terms, None, ds)
    }

    /// The literal node for the value of `value` (a `DataValue` term): the one there is, or a
    /// new one (Pellet `ABox.addLiteral(literal)`). Literals of different values are different
    /// without it being recorded ([`crate::tableau::graph::Graph::difference_dependency`]). `None` if the datatype reasoner
    /// cannot give the literal a value (the run is then ended, see `data_failure`).
    pub fn valued_literal(&mut self, value: TermId, node: NodeId) -> Option<NodeId> {
        let Term::DataValue(literal) = self.terms.get(value) else {
            unreachable!("a data value term")
        };
        let v = match self.datatypes().value(literal) {
            Ok(v) => v,
            Err(e) => {
                self.data_failure(node, e);
                return None;
            }
        };
        let found = self.graph.literal_of(&v);
        if found.is_some() {
            return found;
        }
        let ds = DepSet::independent();
        let y = self.graph.add_literal(self.terms, Some(v), ds.clone());
        self.add_type(y, value, ds);
        Some(y)
    }

    /// The data ranges of a literal and the dependency set of all of them: the label less `Top`.
    fn literal_ranges(&self, n: NodeId) -> (Vec<DataExpr>, DepSet) {
        let label = self.graph.node(n).label();
        let mut types: Vec<TermId> = label.types().filter(|&t| t != self.terms.top()).collect();
        types.sort();
        let mut ds = DepSet::empty();
        let mut ranges = Vec::with_capacity(types.len());
        for t in types {
            // Only data ranges are ever added to a literal.
            if let Ok(e) = DataExpr::from_term(self.terms, t) {
                ranges.push(e);
                ds = ds.union(label.depends(t).expect("in the label"));
            }
        }
        (ranges, ds)
    }

    /// Whether `class` is `some(p, value)` over a data property and the model of the graph can
    /// do without it at `x`: no `p`-successor has that value, and none is a variable literal
    /// that may have to take it. A variable literal can avoid a value when it has no ranges, or
    /// they exclude it, or they hold more values than there are nodes to differ from. Only to be
    /// asked of a complete graph (as rules are), which has the successors of every existential.
    pub(super) fn does_without_data_value(&self, x: NodeId, class: TermId) -> bool {
        let Term::Some(role, filler) = *self.terms.get(class) else {
            return false;
        };
        let Term::DataValue(literal) = self.terms.get(filler) else {
            return false;
        };
        let Ok(value) = self.datatypes().value(literal) else {
            return false;
        };
        if self.graph.node(x).has_type(class) {
            return false;
        }
        !self
            .graph
            .r_neighbors(self.roles, x, role)
            .into_iter()
            .any(|y| {
                let y = self.graph.same(y);
                let node = self.graph.node(y);
                if node.is_pruned() {
                    return false;
                }
                if let Some(v) = node.value() {
                    return *v == value;
                }
                let (ranges, _) = self.literal_ranges(y);
                // An error leaves the question to the tableau.
                !ranges.is_empty()
                    && self
                        .datatypes()
                        .is_satisfiable_with(&ranges, &value)
                        .unwrap_or(true)
                    && !self
                        .datatypes()
                        .contains_at_least(self.graph.node_ids().count() + 1, &ranges)
                        .unwrap_or(false)
            })
    }

    /// A literal got a new data range: clash if no value is in all its ranges and its value
    /// (Pellet `Literal.checkClash`).
    pub(super) fn check_literal(&mut self, n: NodeId) {
        let (ranges, ds) = self.literal_ranges(n);
        if ranges.is_empty() {
            return;
        }
        let value = self.graph.node(n).value();
        let answer = match value {
            Some(v) => self.datatypes().is_satisfiable_with(&ranges, v),
            None => self.datatypes().is_satisfiable(&ranges),
        };
        match answer {
            Ok(true) => {}
            Ok(false) => {
                let kind = if value.is_some() {
                    ClashKind::ValueDatatype
                } else {
                    ClashKind::EmptyDatatype
                };
                self.graph_mut().set_clash(Clash::new(n, kind, ds));
            }
            Err(e) => self.data_failure(n, e),
        }
    }
}

/// The data rules at `x`, in Pellet's order: the cardinality rule when it is on, then the
/// satisfiability rule.
pub fn apply(c: &mut Completion<'_>, x: NodeId) {
    if c.data_cardinality {
        cardinality(c, x);
        if c.is_closed() {
            return;
        }
    }
    satisfiability(c, x);
}

/// The satisfiability rule at every node whose literals have to differ, for a graph that looks
/// complete. A literal can get a range after its node was last expanded (a rule that negates
/// `some(p, value)` adds a universal restriction, which makes no work for any rule), and each
/// literal is then only checked on its own.
pub(super) fn recheck(c: &mut Completion<'_>) {
    let nodes: Vec<NodeId> = c.graph().node_ids().collect();
    for x in nodes {
        let graph = c.graph();
        let node = graph.node(x);
        let constrained = node.is_live()
            && node.out_edges().iter().any(|&e| {
                let e = graph.edge(e);
                c.roles().is_data(e.role)
                    && (graph.differents(e.to).next().is_some()
                        || !c.roles().disjoint_roles(e.role).is_empty())
            });
        if constrained && !c.is_dead_or_blocked(x) {
            satisfiability(c, x);
            if c.is_closed() {
                return;
            }
        }
    }
}

/// `DataSatisfiabilityRule`: the literals `x` is related to over data roles, with the pairs
/// that must differ (literals made different, and those related by disjoint roles), have values
/// in their ranges.
fn satisfiability(c: &mut Completion<'_>, x: NodeId) {
    let graph = c.graph();
    let mut pending: Vec<NodeId> = Vec::new();
    let mut ds = DepSet::empty();
    let mut ne: BTreeMap<NodeId, BTreeSet<NodeId>> = BTreeMap::new();
    let data_edges: Vec<_> = graph
        .node(x)
        .out_edges()
        .iter()
        .map(|&e| graph.edge(e))
        .filter(|e| c.roles().is_data(e.role) && !graph.node(e.to).is_pruned())
        .collect();
    for e in &data_edges {
        ds = ds.union(&e.ds);
        pending.push(e.to);
        let disjoint = c.roles().disjoint_roles(e.role);
        if disjoint.is_empty() {
            continue;
        }
        for f in &data_edges {
            if disjoint.contains(&f.role) {
                ds = ds.union(&c.roles().why_disjoint(e.role, f.role));
                ne.entry(e.to).or_default().insert(f.to);
            }
        }
    }
    let mut nodes: BTreeSet<NodeId> = BTreeSet::new();
    while let Some(l) = pending.pop() {
        if !nodes.insert(l) {
            continue;
        }
        for (other, difference) in graph.differents(l) {
            if graph.node(other).is_literal() {
                pending.push(other);
                ne.entry(l).or_default().insert(other);
                ds = ds.union(difference);
            }
        }
    }
    // The check only matters when two literals must differ; otherwise it repeats the check
    // each literal had when it got its last range.
    if ne.is_empty() {
        return;
    }
    let nodes: Vec<NodeId> = nodes.into_iter().collect();
    let index = |n: NodeId| nodes.binary_search(&n).ok();
    let mut data_nodes = Vec::with_capacity(nodes.len());
    for &n in &nodes {
        let (types, type_ds) = c.literal_ranges(n);
        ds = ds.union(&type_ds);
        data_nodes.push(DataNode {
            value: graph.node(n).value().cloned(),
            types,
        });
    }
    let neqs: Vec<(usize, usize)> = ne
        .iter()
        .flat_map(|(&a, bs)| bs.iter().map(move |&b| (a, b)))
        .filter_map(|(a, b)| Some((index(a)?, index(b)?)))
        .collect();
    match c.datatypes().is_satisfiable_nodes(&data_nodes, &neqs) {
        Ok(true) => {}
        Ok(false) => c.graph_mut().set_clash(Clash::unexplained(x, ds)),
        Err(e) => c.data_failure(x, e),
    }
}

/// `DataCardinalityRule`: a minimum cardinality over a data role needs that many values in the
/// ranges the node has for the role (its universal restrictions, and the role's ranges, also
/// those of its super roles).
fn cardinality(c: &mut Completion<'_>, x: NodeId) {
    let (terms, roles) = (c.terms(), c.roles());
    let node = c.graph().node(x);
    let mut ranges: BTreeMap<RoleExpr, (Vec<TermId>, DepSet)> = BTreeMap::new();
    for &t in node.label().bucket(Bucket::All) {
        if let Term::All(r, filler) = *terms.get(t) {
            if roles.is_data(r) {
                let (list, ds) = ranges.entry(r).or_default();
                list.push(filler);
                *ds = ds.union(&node.dependency(t));
            }
        }
    }
    let mins: Vec<(TermId, u32, RoleExpr)> = node
        .label()
        .bucket(Bucket::Min)
        .iter()
        .filter_map(|&t| match *terms.get(t) {
            Term::Min(n, r, _) if roles.is_data(r) => Some((t, n, r)),
            _ => None,
        })
        .collect();
    for &(_, _, r) in &mins {
        // The ranges of the role box and of the TBox, and the axioms behind them.
        let mut declared: Vec<TermId> = roles.ranges(r).to_vec();
        let mut why = DepSet::empty();
        for &class in &declared {
            why = why.union(&roles.why_domain(r.inverse(), class));
        }
        for (i, &(range_role, class)) in c.ranges.iter().enumerate() {
            if roles.is_sub_role_of(r, range_role) {
                declared.push(class);
                why = why
                    .union(&c.unfolder().range_why(i))
                    .union(&roles.why_sub(r, range_role));
            }
        }
        if !declared.is_empty() {
            let (list, ds) = ranges.entry(r).or_default();
            list.extend(declared);
            *ds = ds.union(&why);
        }
    }
    for (t, n, r) in mins {
        let mut drs: Vec<TermId> = Vec::new();
        let mut ds = node.dependency(t);
        for s in std::iter::once(r).chain(roles.super_roles(r).iter().copied()) {
            if let Some((list, range_ds)) = ranges.get(&s) {
                drs.extend(list);
                // The restrictions over `s` apply to `r` because it is below `s`.
                ds = ds.union(range_ds).union(&roles.why_sub(r, s));
            }
        }
        if drs.is_empty() {
            continue;
        }
        drs.sort();
        drs.dedup();
        let exprs: Result<Vec<DataExpr>, _> =
            drs.iter().map(|&d| DataExpr::from_term(terms, d)).collect();
        let answer = exprs.and_then(|e| c.datatypes().contains_at_least(n as usize, &e));
        match answer {
            Ok(true) => {}
            Ok(false) => {
                c.graph_mut()
                    .set_clash(Clash::new(x, ClashKind::MinMax, ds));
                return;
            }
            Err(e) => {
                c.data_failure(x, e);
                return;
            }
        }
    }
}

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
use crate::options::{Ticker, Watch};
use crate::reasoner::Unsupported;
use crate::tableau::clash::{Clash, ClashKind};
use crate::tableau::completion::strategy::Completion;
use crate::tableau::depset::DepSet;
use crate::tableau::graph::{Graph, GroupId, NodeId};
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
    /// remember why (the run reports it as unsupported, or as interrupted).
    fn data_failure(&mut self, node: NodeId, error: DatatypeError) {
        if let DatatypeError::Interrupted(why) = error {
            return self.interrupt(node, why);
        }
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
    pub(super) fn literal_ranges(&self, n: NodeId) -> (Vec<DataExpr>, DepSet) {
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
        // Counting the nodes walks them all, so once and not for each neighbour.
        let mut nodes = None;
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
                        .contains_at_least(
                            *nodes.get_or_insert_with(|| self.graph.node_ids().count()) + 1,
                            &ranges,
                        )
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

/// The literals of a satisfiability check and which of them must differ. The pairs are not
/// listed here: the successors of a large minimum are a difference group, and the targets of
/// disjoint roles all differ from each other, so there may be quadratically many.
struct Unequal {
    /// In ascending order; the check refers to a literal by its position here.
    nodes: Vec<NodeId>,
    /// How many members of each difference group are literals.
    groups: BTreeMap<GroupId, usize>,
    /// The targets of `x` over each data role that has a disjoint role among them, and the
    /// roles (those with targets) disjoint with it.
    disjoint: BTreeMap<RoleExpr, (BTreeSet<NodeId>, BTreeSet<RoleExpr>)>,
    /// Whether any two literals must differ.
    any: bool,
    /// The edges, differences and disjointness axioms behind it all.
    ds: DepSet,
}

impl Unequal {
    /// The literals `x` is related to over data roles, and those that must differ from them.
    fn of(c: &Completion<'_>, x: NodeId) -> Unequal {
        let graph = c.graph();
        let mut pending: Vec<NodeId> = Vec::new();
        let mut ds = DepSet::empty();
        let mut targets: BTreeMap<RoleExpr, BTreeSet<NodeId>> = BTreeMap::new();
        for e in graph.node(x).out_edges().iter().map(|&e| graph.edge(e)) {
            if c.roles().is_data(e.role) && !graph.node(e.to).is_pruned() {
                ds = ds.union(&e.ds);
                pending.push(e.to);
                targets.entry(e.role).or_default().insert(e.to);
            }
        }
        let mut disjoint: BTreeMap<_, (BTreeSet<NodeId>, BTreeSet<RoleExpr>)> = BTreeMap::new();
        for &r in targets.keys() {
            for &s in c.roles().disjoint_roles(r) {
                if !targets.contains_key(&s) {
                    continue;
                }
                ds = ds.union(&c.roles().why_disjoint(r, s));
                for (a, b) in [(r, s), (s, r)] {
                    let entry = disjoint
                        .entry(a)
                        .or_insert_with(|| (targets[&a].clone(), BTreeSet::new()));
                    entry.1.insert(b);
                }
            }
        }
        let mut any = !disjoint.is_empty();
        let mut nodes: BTreeSet<NodeId> = BTreeSet::new();
        let mut groups: BTreeMap<GroupId, usize> = BTreeMap::new();
        while let Some(l) = pending.pop() {
            if !nodes.insert(l) {
                continue;
            }
            for (other, difference) in graph.paired_differents(l) {
                if graph.node(other).is_literal() {
                    pending.push(other);
                    any = true;
                    ds = ds.union(difference);
                }
            }
            // A group is looked at once, not once for each of its members.
            let Some((group, members, why)) = graph.difference_group(l) else {
                continue;
            };
            groups.entry(group).or_insert_with(|| {
                let before = pending.len();
                pending.extend(members.iter().filter(|&&m| graph.node(m).is_literal()));
                let literals = pending.len() - before;
                if literals > 1 {
                    any = true;
                    ds = ds.union(why);
                }
                literals
            });
        }
        Unequal {
            nodes: nodes.into_iter().collect(),
            groups,
            disjoint,
            any,
            ds,
        }
    }

    /// The roles whose targets must differ from the targets `n` is among.
    fn disjoint_from(&self, n: NodeId) -> impl Iterator<Item = RoleExpr> + '_ {
        self.disjoint
            .values()
            .filter(move |(targets, _)| targets.contains(&n))
            .flat_map(|(_, others)| others.iter().copied())
    }

    /// The literals `n` must differ from, `n` itself if it is the target of two disjoint
    /// roles. One may be given more than once.
    fn others<'a>(&'a self, graph: &'a Graph, n: NodeId) -> impl Iterator<Item = NodeId> + 'a {
        let grouped = graph
            .difference_group(n)
            .into_iter()
            .flat_map(move |(_, members, _)| members.iter().copied().filter(move |&m| m != n));
        graph
            .paired_differents(n)
            .map(|(m, _)| m)
            .chain(grouped)
            .chain(
                self.disjoint_from(n)
                    .flat_map(|r| self.disjoint[&r].0.iter().copied()),
            )
    }

    /// At least as many as the different literals [`Unequal::others`] gives for `n`.
    fn degree(&self, graph: &Graph, n: NodeId) -> usize {
        let grouped = graph
            .difference_group(n)
            .map_or(0, |(group, _, _)| self.groups[&group] - 1);
        let disjoint: usize = self
            .disjoint_from(n)
            .map(|r| self.disjoint[&r].0.len())
            .sum();
        graph.paired_differents(n).count() + grouped + disjoint
    }

    fn position(&self, n: NodeId) -> Option<usize> {
        self.nodes.binary_search(&n).ok()
    }
}

/// `DataSatisfiabilityRule`: the literals `x` is related to over data roles, with the pairs
/// that must differ (literals made different, and those related by disjoint roles), have values
/// in their ranges.
fn satisfiability(c: &mut Completion<'_>, x: NodeId) {
    let unequal = Unequal::of(c, x);
    // The check only matters when two literals must differ; otherwise it repeats the check
    // each literal had when it got its last range.
    if !unequal.any {
        return;
    }
    let mut ds = unequal.ds.clone();
    let mut ticker = Ticker::default();
    let mut data_nodes = Vec::with_capacity(unequal.nodes.len());
    // The literals whose pairs the check can do without.
    let mut spare = Vec::with_capacity(unequal.nodes.len());
    for &n in &unequal.nodes {
        if c.is_interrupted(x, &mut ticker) {
            return;
        }
        let (types, type_ds) = c.literal_ranges(n);
        ds = ds.union(&type_ds);
        let node = DataNode {
            value: c.graph().node(n).value().cloned(),
            types,
        };
        let degree = unequal.degree(c.graph(), n);
        match c.datatypes().has_value_to_spare(&node, degree) {
            Ok(answer) => spare.push(answer),
            Err(e) => return c.data_failure(x, e),
        }
        data_nodes.push(node);
    }
    let mut neqs: Vec<(usize, usize)> = Vec::new();
    for (i, &n) in unequal.nodes.iter().enumerate() {
        if c.is_interrupted(x, &mut ticker) {
            return;
        }
        // No value can differ from itself.
        if unequal
            .disjoint_from(n)
            .any(|r| unequal.disjoint[&r].0.contains(&n))
        {
            neqs.push((i, i));
        }
        if spare[i] {
            continue;
        }
        // Each pair from its first literal.
        neqs.extend(
            unequal
                .others(c.graph(), n)
                .filter_map(|m| unequal.position(m))
                .filter(|&j| j > i && !spare[j])
                .map(|j| (i, j)),
        );
    }
    let mut watch = Watch::new(c.control());
    match c
        .datatypes()
        .is_satisfiable_nodes_watched(&data_nodes, &neqs, &mut watch)
    {
        Ok(true) => {}
        Ok(false) => c.graph_mut().set_clash(Clash::unexplained(x, ds)),
        Err(e) => c.data_failure(x, e),
    }
}

/// `DataCardinalityRule`: a minimum cardinality over a data role needs that many values in its
/// filler and in the ranges the node has for the role (its universal restrictions, and the
/// role's ranges, also those of its super roles). Pellet leaves the filler to the
/// satisfiability rule, which has to list every pair of successors to see the same.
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
    let mins: Vec<(TermId, u32, RoleExpr, TermId)> = node
        .label()
        .bucket(Bucket::Min)
        .iter()
        .filter_map(|&t| match *terms.get(t) {
            Term::Min(n, r, filler) if roles.is_data(r) => Some((t, n, r, filler)),
            _ => None,
        })
        .collect();
    for &(_, _, r, _) in &mins {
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
    for (t, n, r, filler) in mins {
        let mut drs: Vec<TermId> = Vec::new();
        if filler != terms.top() {
            drs.push(filler);
        }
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

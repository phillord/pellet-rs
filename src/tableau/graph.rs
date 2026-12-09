//! The completion graph (Pellet `ABox` working graph, `Node`, `Individual`, `Literal`, `Edge`,
//! `EdgeList`).
//!
//! Nodes and edges live in arenas addressed by [`NodeId`] and [`EdgeId`], so there are no
//! reference cycles. Ids are allocation order, which is what lets undoing node creation be a
//! `pop`.
//!
//! Every mutation goes through a `Graph` method that pushes an undo record on a trail. A
//! [`Restore::mark`] remembers the trail length and [`Restore::restore`] pops back to it. This
//! is the design chosen by the backtracking spike (`examples/backtracking_spike.rs`): it
//! replaces Pellet's per-fact branch stamps and the restore scan over all nodes. The fields of
//! [`Node`] are private so a mutation cannot skip the trail.
//!
//! Roles on edges are [`RoleExpr`]s stored as given. Pellet's edge queries match by
//! `isSubRoleOf`, so queries here take a [`RoleHierarchy`].
//!
//! Not here, because they need the TBox and belong with the strategy: `mergeTo` (copying a
//! merged node's types and edges, in `completion::merge`) and the clash for a negated self
//! restriction (`completion::rule::role_properties`). Top and bottom roles get no special case in
//! `add_edge`: the top role is a real, reflexive super-role of every role, and the bottom role has
//! range `Nothing`, so its edge clashes (`KnowledgeBase::built_in_role_axioms`). Pellet's
//! `hasObviousType` has no caller yet (instance checks). A literal is a node of the data rules
//! (`completion::data`): `Top` stands for `rdfs:Literal`, and the rest of its label is data ranges.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::collections::{btree_map, BTreeMap};

use crate::datatypes::Value;
use crate::options::{Control, Interruption, Ticker};
use crate::tableau::clash::{Clash, ClashKind};
use crate::tableau::depset::DepSet;
use crate::tableau::label::{Bucket, Label};
use crate::terms::{IndividualId, RoleExpr, Term, TermId, Terms};

/// Handle to a node of a [`Graph`]; allocation order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct NodeId(pub u32);

/// Handle to an edge of a [`Graph`]; allocation order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct EdgeId(pub u32);

/// Nominal level of a node that is not a nominal (Pellet `Node.BLOCKABLE`).
pub const BLOCKABLE: u32 = u32::MAX;
/// Nominal level of an asserted individual (Pellet `Node.NOMINAL`).
pub const NOMINAL: u32 = 0;

/// Something that can be undone to an earlier state.
pub trait Restore {
    type Mark: Copy;
    /// Remember the present state.
    fn mark(&self) -> Self::Mark;
    /// Return to the state at `mark`; later marks become invalid.
    fn restore(&mut self, mark: Self::Mark);
}

/// The role hierarchy as the graph queries need it.
pub trait RoleHierarchy {
    /// Whether every pair related by `sub` is also related by `sup` (reflexive).
    fn is_sub_role_of(&self, sub: RoleExpr, sup: RoleExpr) -> bool;
    /// Whether the role has at most one successor.
    fn is_functional(&self, role: RoleExpr) -> bool;
    /// The role axioms behind `is_sub_role_of(sub, sup)`, when the hierarchy traces them (see
    /// [`crate::kb::rbox::RoleBox::with_tracing`]); the empty set otherwise.
    fn why_sub(&self, _sub: RoleExpr, _sup: RoleExpr) -> DepSet {
        DepSet::empty()
    }
    /// The role axioms behind `is_functional(role)`, as [`RoleHierarchy::why_sub`].
    fn why_functional(&self, _role: RoleExpr) -> DepSet {
        DepSet::empty()
    }
}

/// A hierarchy with no sub-roles: a role is only a sub-role of itself.
#[derive(Clone, Copy, Debug, Default)]
pub struct NoHierarchy;

impl RoleHierarchy for NoHierarchy {
    fn is_sub_role_of(&self, sub: RoleExpr, sup: RoleExpr) -> bool {
        sub == sup
    }

    fn is_functional(&self, _: RoleExpr) -> bool {
        false
    }
}

/// A directed, labelled edge with the facts it depends on (Pellet `DefaultEdge`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edge {
    pub from: NodeId,
    pub to: NodeId,
    pub role: RoleExpr,
    pub ds: DepSet,
}

impl Edge {
    /// The other end of the edge as seen from `node`, or `None` if `node` is not an end.
    pub fn neighbor(&self, node: NodeId) -> Option<NodeId> {
        if self.from == node {
            Some(self.to)
        } else if self.to == node {
            Some(self.from)
        } else {
            None
        }
    }
}

/// What distinguishes an individual from a literal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NodeKind {
    Individual {
        /// The creating node; `None` for a nominal.
        parent: Option<NodeId>,
        nominal_level: u32,
        depth: u32,
        blocked: bool,
    },
    Literal {
        /// The data value, when known. A literal with a value is a nominal.
        value: Option<Value>,
    },
}

/// The differences of one node, asked about one other node after another, as the loops over
/// pairs of successors do: asking in increasing order of node walks the differences recorded
/// rather than searching them every time.
pub struct Differences<'a> {
    graph: &'a Graph,
    node: NodeId,
    /// The pair-by-pair differences from `next` on.
    rest: btree_map::Range<'a, NodeId, DepSet>,
    next: Option<(&'a NodeId, &'a DepSet)>,
    last: NodeId,
}

impl<'a> Differences<'a> {
    /// How far to walk towards a node before searching for it instead.
    const STEPS: usize = 8;

    /// [`Graph::asserted_difference`] of the node and `other`.
    pub fn asserted(&mut self, other: NodeId) -> Option<&'a DepSet> {
        if other < self.last {
            self.seek(other);
        }
        self.last = other;
        let mut steps = 0;
        while self.next.is_some_and(|(&m, _)| m < other) {
            if steps == Self::STEPS {
                self.seek(other);
                break;
            }
            self.next = self.rest.next();
            steps += 1;
        }
        match self.next {
            Some((&m, ds)) if m == other => Some(ds),
            _ => self.graph.group_difference(self.node, other),
        }
    }

    /// [`Graph::is_different`] of the node and `other`.
    pub fn is_different(&mut self, other: NodeId) -> bool {
        self.asserted(other).is_some() || self.graph.values_differ(self.node, other)
    }

    fn seek(&mut self, other: NodeId) {
        self.rest = self.graph.node(self.node).differents.range(other..);
        self.next = self.rest.next();
    }
}

/// A node of the completion graph.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Node {
    name: Option<IndividualId>,
    kind: NodeKind,
    label: Label,
    /// Next unprocessed position in each label bucket (Pellet `applyNext`).
    apply_next: [u32; Bucket::COUNT],
    /// The differences asserted pair by pair; [`Graph::differents`] adds those of the group.
    differents: BTreeMap<NodeId, DepSet>,
    /// The index of the difference group the node is in ([`Graph::join_difference_group`]).
    group: Option<u32>,
    merged_to: Option<NodeId>,
    merge_deps: DepSet,
    merged: Vec<NodeId>,
    pruned: Option<DepSet>,
    out: Vec<EdgeId>,
    inn: Vec<EdgeId>,
    concept_root: bool,
    /// Left unexpanded because the concept cache has an answer for its concept.
    cache_cut: bool,
}

impl Node {
    fn new(name: Option<IndividualId>, kind: NodeKind) -> Self {
        Node {
            name,
            kind,
            label: Label::default(),
            apply_next: [0; Bucket::COUNT],
            differents: BTreeMap::new(),
            group: None,
            merged_to: None,
            merge_deps: DepSet::independent(),
            merged: Vec::new(),
            pruned: None,
            out: Vec::new(),
            inn: Vec::new(),
            concept_root: false,
            cache_cut: false,
        }
    }

    /// The individual name, `None` for a generated node.
    pub fn name(&self) -> Option<IndividualId> {
        self.name
    }
    pub fn kind(&self) -> &NodeKind {
        &self.kind
    }
    pub fn label(&self) -> &Label {
        &self.label
    }
    pub fn is_individual(&self) -> bool {
        matches!(self.kind, NodeKind::Individual { .. })
    }
    pub fn is_literal(&self) -> bool {
        !self.is_individual()
    }
    /// The creating node of a blockable individual.
    pub fn parent(&self) -> Option<NodeId> {
        match self.kind {
            NodeKind::Individual { parent, .. } => parent,
            NodeKind::Literal { .. } => None,
        }
    }
    /// Distance from a root individual (0 for one without a parent).
    pub fn depth(&self) -> u32 {
        match self.kind {
            NodeKind::Individual { depth, .. } => depth,
            NodeKind::Literal { .. } => 0,
        }
    }
    /// The value of a literal node that has one.
    pub fn value(&self) -> Option<&Value> {
        match &self.kind {
            NodeKind::Literal { value } => value.as_ref(),
            NodeKind::Individual { .. } => None,
        }
    }
    pub fn is_blocked(&self) -> bool {
        matches!(self.kind, NodeKind::Individual { blocked: true, .. })
    }
    /// Pellet `getNominalLevel`: [`NOMINAL`] for asserted individuals, [`BLOCKABLE`] for
    /// generated ones, and for a literal by whether it has a value.
    pub fn nominal_level(&self) -> u32 {
        match &self.kind {
            NodeKind::Individual { nominal_level, .. } => *nominal_level,
            NodeKind::Literal { value: Some(_) } => NOMINAL,
            NodeKind::Literal { value: None } => BLOCKABLE,
        }
    }
    pub fn is_nominal(&self) -> bool {
        self.nominal_level() != BLOCKABLE
    }
    pub fn is_blockable(&self) -> bool {
        !self.is_nominal()
    }
    /// A named individual or nominal; never blocked.
    pub fn is_root(&self) -> bool {
        self.name.is_some() || self.is_nominal()
    }
    pub fn is_concept_root(&self) -> bool {
        self.concept_root
    }
    /// Whether the node was left unexpanded because the concept cache knows its concept: its
    /// label is not complete, so it must not stand in for a node as a blocker.
    pub fn is_cache_cut(&self) -> bool {
        self.cache_cut
    }
    pub fn is_pruned(&self) -> bool {
        self.pruned.is_some()
    }
    /// The dependency set of the pruning, if pruned.
    pub fn pruned(&self) -> Option<&DepSet> {
        self.pruned.as_ref()
    }
    pub fn is_merged(&self) -> bool {
        self.merged_to.is_some()
    }
    /// Neither merged away nor pruned: a rule that opened a branch or merged nodes checks this
    /// before it goes on with a node (or neighbour) it found earlier, since adding to a pruned
    /// node panics.
    pub fn is_live(&self) -> bool {
        !self.is_pruned() && !self.is_merged()
    }
    /// The node this one was merged into, one step.
    pub fn merged_to(&self) -> Option<NodeId> {
        self.merged_to
    }
    /// The nodes merged directly into this one.
    pub fn merged(&self) -> &[NodeId] {
        &self.merged
    }
    pub fn has_type(&self, c: TermId) -> bool {
        self.label.contains(c)
    }
    /// The dependency set of a concept of this node.
    pub fn depends(&self, c: TermId) -> Option<&DepSet> {
        self.label.depends(c)
    }
    /// The dependency set of a concept known to be in the label (an owned copy).
    pub fn dependency(&self, c: TermId) -> DepSet {
        self.depends(c)
            .expect("the concept is in the label")
            .clone()
    }
    /// Position in the label bucket from which the rules have not yet looked.
    pub fn apply_next(&self, b: Bucket) -> usize {
        self.apply_next[b as usize] as usize
    }
    /// Whether the bucket has concepts the rules have not processed (Pellet `canApply`).
    pub fn can_apply(&self, b: Bucket) -> bool {
        self.apply_next(b) < self.label.bucket(b).len()
    }
    /// Out-edges in insertion order.
    pub fn out_edges(&self) -> &[EdgeId] {
        &self.out
    }
    /// In-edges in insertion order.
    pub fn in_edges(&self) -> &[EdgeId] {
        &self.inn
    }
}

impl Node {
    /// Whether the number restriction `c` follows from one of the same kind in the label
    /// (Pellet `isRedundantMin` and `isRedundantMax`): the same or a higher minimum, or the same
    /// or a lower maximum, over a role below (for a minimum) or above (for a maximum) the new
    /// one, with the same filler or, for the weaker one, `Top`. Pellet's `isRedundantMin`
    /// compares against the previous minimum less one, so it never calls an equal one redundant;
    /// this is the exact test.
    fn is_redundant(&self, terms: &Terms, roles: &impl RoleHierarchy, c: TermId) -> bool {
        match *terms.get(c) {
            Term::Min(n, r, q) => self.mins(terms).any(|(_, pn, pr, pq)| {
                n <= pn && roles.is_sub_role_of(pr, r) && (q == pq || q == Terms::TOP)
            }),
            Term::Max(1, r, _) if roles.is_functional(r) => true,
            Term::Max(n, r, q) => self.maxes(terms).any(|(_, pn, pr, pq)| {
                n >= pn && roles.is_sub_role_of(r, pr) && (q == pq || pq == Terms::TOP)
            }),
            _ => false,
        }
    }

    /// The restrictions of the min bucket, each as (concept, number, role, filler).
    pub fn mins<'a>(
        &'a self,
        terms: &'a Terms,
    ) -> impl Iterator<Item = (TermId, u32, RoleExpr, TermId)> + 'a {
        self.label.bucket(Bucket::Min).iter().map(|&t| {
            let (n, r, q) = terms.min_restriction(t);
            (t, n, r, q)
        })
    }

    /// [`Node::mins`] for the max bucket.
    pub fn maxes<'a>(
        &'a self,
        terms: &'a Terms,
    ) -> impl Iterator<Item = (TermId, u32, RoleExpr, TermId)> + 'a {
        self.label.bucket(Bucket::Max).iter().map(|&t| {
            let (n, r, q) = terms.max_restriction(t);
            (t, n, r, q)
        })
    }

    /// The smallest maximum the label sets on the `r`-neighbours with `filler`: over the
    /// restrictions `max(n, s, q)` with `r` below `s` and `q` the filler or `Top`, and 1 for a
    /// functional `r`; `u32::MAX` if none. (Pellet `getMaxCard` takes any `q`.)
    pub fn max_card(
        &self,
        terms: &Terms,
        roles: &impl RoleHierarchy,
        r: RoleExpr,
        filler: TermId,
    ) -> u32 {
        let smallest = self
            .maxes(terms)
            .filter(|&(_, _, s, q)| (q == filler || q == Terms::TOP) && roles.is_sub_role_of(r, s))
            .map(|(_, n, _, _)| n)
            .min()
            .unwrap_or(u32::MAX);
        if roles.is_functional(r) {
            smallest.min(1)
        } else {
            smallest
        }
    }

    /// The restrictions of [`Node::mins`] on a sub-role of `r` with filler `q` or, when `q` is
    /// `Top`, any filler.
    fn mins_under<'a>(
        &'a self,
        terms: &'a Terms,
        roles: &'a impl RoleHierarchy,
        r: RoleExpr,
        q: TermId,
    ) -> impl Iterator<Item = (TermId, u32, RoleExpr, TermId)> + 'a {
        self.mins(terms)
            .filter(move |&(_, _, s, f)| roles.is_sub_role_of(s, r) && (f == q || q == Terms::TOP))
    }

    /// The largest minimum the label sets on a sub-role of `r` with filler `q` or, when `q` is
    /// `Top`, any filler (Pellet `getMinCard`); 0 if none.
    pub fn min_card(
        &self,
        terms: &Terms,
        roles: &impl RoleHierarchy,
        r: RoleExpr,
        q: TermId,
    ) -> u32 {
        self.mins_under(terms, roles, r, q)
            .map(|(_, n, _, _)| n)
            .max()
            .unwrap_or(0)
    }

    /// The dependency set behind [`Node::min_card`]: the minimum that gives the largest number
    /// and the role axioms that put its role below `r`; empty if there is none.
    pub fn min_card_why(
        &self,
        terms: &Terms,
        roles: &impl RoleHierarchy,
        r: RoleExpr,
        q: TermId,
    ) -> DepSet {
        let best = self
            .mins_under(terms, roles, r, q)
            .max_by_key(|&(_, n, _, _)| n);
        match best {
            Some((t, _, s, _)) => self
                .depends(t)
                .cloned()
                .unwrap_or_default()
                .union(&roles.why_sub(s, r)),
            None => DepSet::empty(),
        }
    }

    /// The dependency set of an unqualified `max(1, s)` at this node with `r` below `s` (Pellet
    /// `hasMax1`): at most one `r`-neighbour.
    pub fn has_max1(
        &self,
        terms: &Terms,
        roles: &impl RoleHierarchy,
        r: RoleExpr,
    ) -> Option<DepSet> {
        self.maxes(terms).find_map(|(t, n, s, q)| {
            (n == 1 && q == Terms::TOP && roles.is_sub_role_of(r, s)).then(|| {
                let ds = self.depends(t).expect("in the label");
                ds.union(&roles.why_sub(r, s))
            })
        })
    }

    /// Why `r` has at most one neighbour at this node, if it does: the role is functional (no
    /// dependency) or an unqualified `max(1, s)` is in the label ([`Node::has_max1`]); the test
    /// of Pellet's `isFunctional() ? getExplainFunctional() : hasMax1(r)`.
    pub fn at_most_one(
        &self,
        terms: &Terms,
        roles: &impl RoleHierarchy,
        r: RoleExpr,
    ) -> Option<DepSet> {
        if roles.is_functional(r) {
            Some(DepSet::independent().union(&roles.why_functional(r)))
        } else {
            self.has_max1(terms, roles, r)
        }
    }

    /// The dependency set of a clash between the new minimum or maximum `c` and a restriction
    /// of the other kind: a maximum below the minimum, with the same filler, over a role the
    /// minimum's is below (Pellet `checkMinClash` and `checkMaxClash`); or a minimum above one
    /// over a functional role.
    fn min_max_clash(
        &self,
        terms: &Terms,
        roles: &impl RoleHierarchy,
        c: TermId,
        ds: &DepSet,
    ) -> Option<DepSet> {
        // Two different neighbours over a functional role (Pellet `checkMinClash`).
        if let Term::Min(n, r, _) = *terms.get(c) {
            if n > 1 && roles.is_functional(r) {
                return Some(ds.union(&roles.why_functional(r)));
            }
        }
        let other = match terms.get(c) {
            Term::Min(..) => Bucket::Max,
            Term::Max(..) => Bucket::Min,
            _ => return None,
        };
        let (found, why) = self.label.bucket(other).iter().find_map(|&t| {
            let (min, max) = if other == Bucket::Max { (c, t) } else { (t, c) };
            match (terms.get(min), terms.get(max)) {
                (&Term::Min(n, min_r, q), &Term::Max(m, max_r, mq))
                    if m < n && mq == q && roles.is_sub_role_of(min_r, max_r) =>
                {
                    Some((t, roles.why_sub(min_r, max_r)))
                }
                _ => None,
            }
        })?;
        Some(
            ds.union(self.depends(found).expect("in the label"))
                .union(&why),
        )
    }
}

/// Nodes that are pairwise different for one reason, held once instead of pair by pair: a large
/// minimum's successors would otherwise need a quadratic number of differences.
#[derive(Clone, Debug)]
struct DifferenceGroup {
    members: Vec<NodeId>,
    ds: DepSet,
}

/// Handle to a difference group of a [`Graph`]; allocation order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct GroupId(u32);

/// One reversible step.
#[derive(Clone, Debug)]
enum Undo {
    NewNode,
    AddType(NodeId, TermId, Option<Bucket>),
    ApplyNext(NodeId, Bucket, u32),
    NewEdge,
    AddDifferent(NodeId, NodeId),
    NewGroup,
    JoinGroup(NodeId),
    SetSame(NodeId),
    Prune(NodeId),
    RemoveInEdge(NodeId, usize, EdgeId),
    RemoveOutEdge(NodeId, usize, EdgeId),
    SetBlocked(NodeId, bool),
    SetConceptRoot(NodeId, bool),
    SetCacheCut(NodeId, bool),
    SetNominalLevel(NodeId, u32),
}

/// Position in the undo trail.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mark(usize);

/// The completion graph: nodes, edges, the current clash and the undo trail.
#[derive(Clone, Debug, Default)]
pub struct Graph {
    nodes: Vec<Node>,
    edges: Vec<Edge>,
    groups: Vec<DifferenceGroup>,
    named: HashMap<IndividualId, NodeId>,
    /// The literal nodes of each value, in creation order.
    valued: HashMap<Value, Vec<NodeId>>,
    clash: Option<Clash>,
    trail: Vec<Undo>,
    /// Counts every change that can alter what blocking sees (not a rule cursor), and every
    /// restore. It is not on the trail: it only ever grows, so a stored value never matches a
    /// later state by accident.
    version: u64,
    /// How many of those changes set a blocked flag.
    flag_changes: u64,
    /// Per node, the [`Graph::version`] at which its blocked flag was last brought up to date.
    blocking_checked: Vec<u64>,
    /// The nodes with each concept in their label, once [`Graph::index_types`] was asked for.
    by_type: Option<HashMap<TermId, Vec<NodeId>>>,
}

impl Graph {
    /// Drops the undo trail; only valid while no [`Mark`] is held (no branch is open).
    pub fn forget_history(&mut self) {
        self.trail.clear();
    }
}

impl Restore for Graph {
    type Mark = Mark;

    fn mark(&self) -> Mark {
        Mark(self.trail.len())
    }

    /// Undoes every change since `mark`. The current clash is left alone: after a backtrack
    /// the strategy clears it with [`Graph::clear_clash`].
    fn restore(&mut self, mark: Mark) {
        assert!(
            mark.0 <= self.trail.len(),
            "restore to a mark from the future"
        );
        if self.trail.len() > mark.0 {
            self.version += 1;
        }
        while self.trail.len() > mark.0 {
            let undo = self.trail.pop().expect("length checked");
            self.undo(undo);
        }
    }
}

impl Graph {
    pub fn new() -> Self {
        Self::default()
    }

    fn record(&mut self, undo: Undo) {
        self.version += 1;
        self.trail.push(undo);
    }

    /// A counter that grows with every change to the graph (and every restore) except a rule
    /// cursor: unchanged means the graph is as it was.
    pub fn version(&self) -> u64 {
        self.version
    }

    /// [`Graph::version`] without the setting of blocked flags, which follow from the rest and
    /// can flip for ever as the same nodes are visited in turn.
    pub fn content_version(&self) -> u64 {
        self.version - self.flag_changes
    }

    /// The blocking condition itself changed: no recorded blocked flag is current any more.
    pub fn outdate_blocking(&mut self) {
        self.version += 1;
    }

    /// Whether nothing blocking can see has changed since `n`'s blocked flag was last marked
    /// as up to date with [`Graph::mark_blocking_checked`].
    pub fn blocking_is_current(&self, n: NodeId) -> bool {
        self.blocking_checked.get(n.0 as usize) == Some(&self.version)
    }

    /// Record that `n`'s blocked flag is right for the graph as it is now.
    pub fn mark_blocking_checked(&mut self, n: NodeId) {
        let i = n.0 as usize;
        if self.blocking_checked.len() <= i {
            self.blocking_checked.resize(i + 1, 0);
        }
        self.blocking_checked[i] = self.version;
    }

    /// Keep, from now on, which nodes have each concept (for [`Graph::nodes_like`]). Not in a
    /// graph with individuals: each has its own tree, the only one searched for a blocker, and
    /// the nodes with a concept are spread over them all.
    pub fn index_types(&mut self) {
        if self.by_type.is_some() || !self.named.is_empty() {
            return;
        }
        let mut index: HashMap<TermId, Vec<NodeId>> = HashMap::default();
        for n in self.node_ids() {
            for c in self.node(n).label.types() {
                index.entry(c).or_default().push(n);
            }
        }
        self.by_type = Some(index);
    }

    /// Nodes (in any order, dead ones too) among which is every node that has all the concepts
    /// of `n`: those with the rarest of them. `None` without [`Graph::index_types`], or if `n`
    /// has no concept.
    pub fn nodes_like(&self, n: NodeId) -> Option<&[NodeId]> {
        let index = self.by_type.as_ref()?;
        let mut rarest: Option<&Vec<NodeId>> = None;
        for c in self.node(n).label.types() {
            let nodes = index.get(&c).expect("indexed");
            if rarest.is_none_or(|r| nodes.len() < r.len()) {
                rarest = Some(nodes);
                // Only `n` and one other: no rarer concept is worth looking for.
                if nodes.len() <= 2 {
                    break;
                }
            }
        }
        rarest.map(Vec::as_slice)
    }

    /// Number of nodes.
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    pub fn node(&self, n: NodeId) -> &Node {
        &self.nodes[n.0 as usize]
    }

    pub fn edge(&self, e: EdgeId) -> &Edge {
        &self.edges[e.0 as usize]
    }

    /// All node ids in creation order.
    pub fn node_ids(&self) -> impl Iterator<Item = NodeId> {
        (0..self.nodes.len() as u32).map(NodeId)
    }

    /// The node of a named individual.
    pub fn node_by_name(&self, name: IndividualId) -> Option<NodeId> {
        self.named.get(&name).copied()
    }

    /// The first live literal node with `value`.
    pub fn literal_of(&self, value: &Value) -> Option<NodeId> {
        let nodes = self.valued.get(value)?;
        nodes.iter().copied().find(|&n| self.node(n).is_live())
    }

    fn node_mut(&mut self, n: NodeId) -> &mut Node {
        &mut self.nodes[n.0 as usize]
    }

    // ----- clash -----

    pub fn clash(&self) -> Option<&Clash> {
        self.clash.as_ref()
    }

    /// Record a clash (Pellet `ABox.setClash`): if one is already set, it is kept unless the new
    /// one depends on an earlier or equal branch, since that is the better backjump target.
    pub fn set_clash(&mut self, clash: Clash) {
        if let Some(old) = &self.clash {
            if old.ds.max() < clash.ds.max() {
                return;
            }
        }
        self.clash = Some(clash);
    }

    /// Set the clash unconditionally, for a branch that has failed (see [`Graph::set_clash`]).
    pub fn replace_clash(&mut self, clash: Clash) {
        self.clash = Some(clash);
    }

    /// Change the dependency set of the current clash (Pellet `Clash.setDepends`).
    pub fn set_clash_ds(&mut self, ds: DepSet) {
        if let Some(clash) = &mut self.clash {
            clash.ds = ds;
        }
    }

    pub fn clear_clash(&mut self) {
        self.clash = None;
    }

    // ----- creating nodes -----

    fn push_node(&mut self, node: Node) -> NodeId {
        let id = NodeId(self.nodes.len() as u32);
        if let Some(name) = node.name {
            let old = self.named.insert(name, id);
            assert!(old.is_none(), "adding a node twice");
        }
        if let Some(value) = node.value() {
            self.valued.entry(value.clone()).or_default().push(id);
        }
        self.nodes.push(node);
        self.record(Undo::NewNode);
        id
    }

    /// Add an asserted individual with the type `Top` (Pellet `ABox.addIndividual`).
    pub fn add_individual(&mut self, terms: &Terms, name: IndividualId, ds: DepSet) -> NodeId {
        let id = self.push_node(Node::new(
            Some(name),
            NodeKind::Individual {
                parent: None,
                nominal_level: NOMINAL,
                depth: 0,
                blocked: false,
            },
        ));
        self.add_type(terms, &NoHierarchy, id, terms.top(), ds);
        id
    }

    /// Add a generated successor-to-be with the type `Top`; `parent` is its creator, so it is
    /// blockable. A node without a parent is a fresh nominal at level 1 (Pellet
    /// `addFreshIndividual`).
    pub fn add_fresh_individual(
        &mut self,
        terms: &Terms,
        parent: Option<NodeId>,
        ds: DepSet,
    ) -> NodeId {
        let (nominal_level, depth) = match parent {
            Some(p) => (BLOCKABLE, self.node(p).depth() + 1),
            None => (1, 0),
        };
        let id = self.push_node(Node::new(
            None,
            NodeKind::Individual {
                parent,
                nominal_level,
                depth,
                blocked: false,
            },
        ));
        self.add_type(terms, &NoHierarchy, id, terms.top(), ds);
        id
    }

    /// Add a literal node, of `rdfs:Literal` (which is `Top`) and so far of nothing else. The
    /// data range types come from the rules.
    pub fn add_literal(&mut self, terms: &Terms, value: Option<Value>, ds: DepSet) -> NodeId {
        let id = self.push_node(Node::new(None, NodeKind::Literal { value }));
        self.add_type(terms, &NoHierarchy, id, terms.top(), ds);
        id
    }

    pub fn set_concept_root(&mut self, n: NodeId, root: bool) {
        let old = self.node(n).concept_root;
        if old != root {
            self.node_mut(n).concept_root = root;
            self.trail.push(Undo::SetConceptRoot(n, old));
        }
    }

    /// Note that `n` is left unexpanded because of the concept cache (see [`Node::is_cache_cut`]).
    /// Changes what blocking sees, so the graph's version moves on.
    pub fn set_cache_cut(&mut self, n: NodeId, cut: bool) {
        let old = self.node(n).cache_cut;
        if old != cut {
            self.node_mut(n).cache_cut = cut;
            self.record(Undo::SetCacheCut(n, old));
        }
    }

    /// Set the nominal level of an individual (Pellet `Node.setNominalLevel`); a merge gives the
    /// node it merges into the lower of the two levels.
    pub fn set_nominal_level(&mut self, n: NodeId, level: u32) {
        if let NodeKind::Individual { nominal_level, .. } = &mut self.node_mut(n).kind {
            if *nominal_level != level {
                let old = std::mem::replace(nominal_level, level);
                self.record(Undo::SetNominalLevel(n, old));
            }
        }
    }

    pub fn set_blocked(&mut self, n: NodeId, blocked: bool) {
        let node = self.node_mut(n);
        if let NodeKind::Individual { blocked: b, .. } = &mut node.kind {
            if *b != blocked {
                let old = std::mem::replace(b, blocked);
                self.record(Undo::SetBlocked(n, old));
                self.flag_changes += 1;
            }
        }
    }

    // ----- labels -----

    /// Add concept `c` (in NNF) to node `n` (Pellet `Individual.addType`). Returns whether it was
    /// new. A merged node ignores the type; adding to a pruned node is a bug and panics. A
    /// conjunction adds each conjunct. If the complement of `c` is already present an atomic
    /// clash is set, depending on both sets. A number restriction implied by one the node has
    /// is kept in the label but in no bucket (no rule looks at it), and one that contradicts a
    /// restriction of the other kind is a min-max clash.
    pub fn add_type(
        &mut self,
        terms: &Terms,
        roles: &impl RoleHierarchy,
        n: NodeId,
        c: TermId,
        ds: DepSet,
    ) -> bool {
        let node = self.node(n);
        assert!(!node.is_pruned(), "adding a type to a pruned node");
        if node.is_merged() || node.has_type(c) {
            return false;
        }
        let redundant = node.is_redundant(terms, roles, c);
        let bucket = Bucket::of(terms, c).filter(|_| !redundant);
        let clash = terms
            .find_not(c)
            .and_then(|neg| node.depends(neg).map(|d| (neg, d.union(&ds))));
        self.node_mut(n).label.insert(c, bucket, ds.clone());
        if let Some(index) = &mut self.by_type {
            index.entry(c).or_default().push(n);
        }
        self.record(Undo::AddType(n, c, bucket));
        if let Some((neg, clash_ds)) = clash {
            let positive = if matches!(terms.get(neg), Term::Not(_)) {
                c
            } else {
                neg
            };
            self.set_clash(Clash::atomic(n, clash_ds, positive));
        }
        if !redundant {
            if let Some(min_max) = self.node(n).min_max_clash(terms, roles, c, &ds) {
                self.set_clash(Clash::new(n, ClashKind::MinMax, min_max));
            }
        }
        if let Term::And(conjuncts) = terms.get(c) {
            for &conjunct in conjuncts.iter() {
                self.add_type(terms, roles, n, conjunct, ds.clone());
            }
        }
        true
    }

    /// Move the rule cursor of a bucket; a no-op if unchanged.
    pub fn set_apply_next(&mut self, n: NodeId, b: Bucket, pos: usize) {
        let slot = &mut self.node_mut(n).apply_next[b as usize];
        let old = std::mem::replace(slot, pos as u32);
        if old != pos as u32 {
            self.trail.push(Undo::ApplyNext(n, b, old));
        }
    }

    // ----- edges -----

    /// Add an edge `from -role-> to` (Pellet `Individual.addEdge`). Returns `None` if an edge
    /// from `from` to `to` with `role` or a sub-role already exists, or if `from` is merged. A
    /// pruned `from` panics. Resets the max cursor of both ends, as Pellet does (an edge may
    /// make a max restriction applicable). Top and bottom roles are the caller's business.
    pub fn add_edge(
        &mut self,
        roles: &impl RoleHierarchy,
        from: NodeId,
        role: RoleExpr,
        to: NodeId,
        ds: DepSet,
    ) -> Option<EdgeId> {
        assert!(self.node(from).is_individual(), "edge from a literal");
        let (source, target) = (self.node(from), self.node(to));
        // The duplicate may be looked for from either end while neither is out of use (a merge
        // and a prune take an edge off one end only): take the shorter list, as a node can have
        // very many successors.
        let from_target = target.inn.len() < source.out.len()
            && !source.is_pruned()
            && !target.is_pruned()
            && !target.is_merged();
        let duplicate = if from_target {
            self.r_predecessor_edges(roles, to, role)
                .any(|e| self.edge(e).from == from)
        } else {
            self.has_r_successor_node(roles, from, role, to)
        };
        if duplicate {
            return None;
        }
        assert!(
            !self.node(from).is_pruned(),
            "adding an edge to a pruned node"
        );
        if self.node(from).is_merged() {
            return None;
        }
        let id = EdgeId(self.edges.len() as u32);
        self.edges.push(Edge { from, to, role, ds });
        self.node_mut(from).out.push(id);
        self.node_mut(to).inn.push(id);
        self.record(Undo::NewEdge);
        self.set_apply_next(from, Bucket::Max, 0);
        if self.node(to).is_individual() {
            self.set_apply_next(to, Bucket::Max, 0);
        }
        Some(id)
    }

    // ----- merging, differences, pruning -----

    /// Follow `merged_to` to the node that stands for `n` (Pellet `getSame`).
    pub fn same(&self, n: NodeId) -> NodeId {
        let mut cur = n;
        while let Some(next) = self.node(cur).merged_to {
            cur = next;
        }
        cur
    }

    pub fn is_same(&self, a: NodeId, b: NodeId) -> bool {
        self.same(a) == self.same(b)
    }

    /// Whether `a` and `b` are different: asserted so (Pellet `isDifferent`, no unique name
    /// assumption), or literals of different values (Pellet `Literal.isDifferent`).
    pub fn is_different(&self, a: NodeId, b: NodeId) -> bool {
        self.asserted_difference(a, b).is_some() || self.values_differ(a, b)
    }

    /// The dependency set of the difference of `a` and `b`, if they are different (Pellet
    /// `getDifferenceDependency`); literals of different values differ independently.
    pub fn difference_dependency(&self, a: NodeId, b: NodeId) -> Option<DepSet> {
        match self.asserted_difference(a, b) {
            Some(ds) => Some(ds.clone()),
            None => self.values_differ(a, b).then(DepSet::independent),
        }
    }

    fn asserted_difference(&self, a: NodeId, b: NodeId) -> Option<&DepSet> {
        let paired = self.node(a).differents.get(&b);
        paired.or_else(|| self.group_difference(a, b))
    }

    /// The part of [`Graph::asserted_difference`] that comes from a difference group.
    fn group_difference(&self, a: NodeId, b: NodeId) -> Option<&DepSet> {
        let g = self.node(a).group?;
        (a != b && self.node(b).group == Some(g)).then(|| &self.groups[g as usize].ds)
    }

    /// The differences of `n`, for asking about many other nodes.
    pub fn differences_of(&self, n: NodeId) -> Differences<'_> {
        let mut rest = self.node(n).differents.range(..);
        let next = rest.next();
        Differences {
            graph: self,
            node: n,
            rest,
            next,
            last: NodeId(0),
        }
    }

    /// False if `n` is different from no node.
    fn may_differ(&self, n: NodeId) -> bool {
        let node = self.node(n);
        !node.differents.is_empty() || node.group.is_some() || node.value().is_some()
    }

    /// The nodes asserted different from `n`, each with the dependency set of the difference:
    /// those recorded pair by pair, then the others of its difference group.
    pub fn differents(&self, n: NodeId) -> impl Iterator<Item = (NodeId, &DepSet)> {
        let group = self.difference_group(n);
        let grouped = group.into_iter().flat_map(move |(_, members, ds)| {
            members
                .iter()
                .filter(move |&&m| m != n)
                .map(move |&m| (m, ds))
        });
        self.paired_differents(n).chain(grouped)
    }

    /// The part of [`Graph::differents`] recorded pair by pair.
    pub fn paired_differents(&self, n: NodeId) -> impl Iterator<Item = (NodeId, &DepSet)> {
        self.node(n).differents.iter().map(|(&m, d)| (m, d))
    }

    /// The difference group of `n`, if it is in one: its members (`n` among them), which are
    /// pairwise different because of the dependency set given.
    pub fn difference_group(&self, n: NodeId) -> Option<(GroupId, &[NodeId], &DepSet)> {
        self.node(n).group.map(|g| {
            let group = &self.groups[g as usize];
            (GroupId(g), &group.members[..], &group.ds)
        })
    }

    /// A new, empty difference group: its members will be pairwise different because of `ds`.
    pub fn add_difference_group(&mut self, ds: DepSet) -> GroupId {
        let id = GroupId(self.groups.len() as u32);
        self.groups.push(DifferenceGroup {
            members: Vec::new(),
            ds,
        });
        self.record(Undo::NewGroup);
        id
    }

    /// Make `n` different from every member of `group`, in constant time and space. `n` must be
    /// in no group and the same as no member (as a node is that is neither merged nor has had a
    /// node merged into it), since no clash is looked for.
    pub fn join_difference_group(&mut self, n: NodeId, group: GroupId) {
        let node = self.node(n);
        assert!(
            node.group.is_none() && !node.is_merged() && node.merged.is_empty(),
            "only a node of its own can join a difference group"
        );
        self.node_mut(n).group = Some(group.0);
        self.groups[group.0 as usize].members.push(n);
        self.record(Undo::JoinGroup(n));
    }

    /// Whether `a` and `b` are literals of different values.
    pub fn values_differ(&self, a: NodeId, b: NodeId) -> bool {
        matches!((self.node(a).value(), self.node(b).value()), (Some(x), Some(y)) if x != y)
    }

    /// The dependency set of the merge of `n`; with `all`, united along the whole chain of
    /// merges (Pellet `getMergeDependency`).
    pub fn merge_dependency(&self, n: NodeId, all: bool) -> DepSet {
        let node = self.node(n);
        let mut ds = node.merge_deps.clone();
        if !node.is_merged() || !all {
            return ds;
        }
        let mut cur = node.merged_to.expect("merged");
        while let Some(next) = self.node(cur).merged_to {
            ds = ds.union(&self.node(cur).merge_deps);
            cur = next;
        }
        ds
    }

    /// Every node merged into `n`, directly or not, with the union of the merge dependencies
    /// on the way (Pellet `getAllMerged`).
    pub fn all_merged(&self, n: NodeId) -> BTreeMap<NodeId, DepSet> {
        let mut result = BTreeMap::new();
        self.collect_merged(n, DepSet::independent(), &mut result);
        result
    }

    fn collect_merged(&self, n: NodeId, ds: DepSet, out: &mut BTreeMap<NodeId, DepSet>) {
        for &m in self.node(n).merged() {
            let merge_ds = ds.union(&self.node(m).merge_deps);
            out.insert(m, merge_ds.clone());
            self.collect_merged(m, merge_ds, out);
        }
    }

    /// Record that `a` is the same as `b` by merging `a` into `b` (Pellet `Node.setSame`; the
    /// caller then moves types and edges). Returns false, changing nothing, if they already
    /// are the same; if they are different it sets a nominal clash and returns false.
    pub fn set_same(&mut self, a: NodeId, b: NodeId, ds: DepSet) -> bool {
        if self.is_same(a, b) {
            return false;
        }
        if self.is_different(a, b) {
            self.set_clash(Clash::nominal(a, ds, b));
            return false;
        }
        assert!(
            !self.node(a).is_merged(),
            "merging a node that is already merged"
        );
        let node = self.node_mut(a);
        node.merged_to = Some(b);
        node.merge_deps = ds;
        self.node_mut(b).merged.push(a);
        self.record(Undo::SetSame(a));
        true
    }

    /// Record that `a` and `b` are different (Pellet `Node.setDifferent`). Returns false if
    /// they already are. If they are the same this is a nominal clash; the difference is then
    /// recorded only when the clash is independent (it makes no difference to the result,
    /// which is a failed test, but Pellet does it and a later restore must see it).
    pub fn set_different(&mut self, a: NodeId, b: NodeId, ds: DepSet) -> bool {
        if self.is_different(a, b) {
            return false;
        }
        let mut ds = ds;
        if self.is_same(a, b) {
            ds = ds
                .union(&self.merge_dependency(a, true))
                .union(&self.merge_dependency(b, true));
            self.set_clash(Clash::nominal(a, ds.clone(), b));
            if !ds.is_independent() {
                return false;
            }
        }
        self.node_mut(a).differents.insert(b, ds.clone());
        self.node_mut(b).differents.insert(a, ds);
        self.record(Undo::AddDifferent(a, b));
        true
    }

    /// Make `a` inherit every difference of `b` (Pellet `inheritDifferents`).
    pub fn inherit_differents(&mut self, a: NodeId, b: NodeId, ds: &DepSet) {
        let diffs: Vec<(NodeId, DepSet)> =
            self.differents(b).map(|(n, d)| (n, d.clone())).collect();
        for (other, d) in diffs {
            self.set_different(a, other, ds.union(&d));
        }
    }

    /// Prune `n` and its blockable descendants (Pellet `Individual.prune`): they stay in the
    /// graph but are marked. A successor that is not a descendant ([`Self::survives_prune`])
    /// stays, and loses the in-edge from the pruned node; a node with an edge to a pruned one
    /// loses that edge (Pellet leaves it). A merge moves the edges into its source first.
    pub fn prune(&mut self, n: NodeId, ds: &DepSet) {
        if self.node(n).is_pruned() {
            return;
        }
        self.node_mut(n).pruned = Some(ds.clone());
        self.record(Undo::Prune(n));
        for e in self.node(n).inn.clone() {
            // A merge may have given a node of another part of the tree an edge to `n`.
            let from = self.edge(e).from;
            if !self.node(from).is_pruned() && self.node(from).out.contains(&e) {
                self.remove_out_edge(e);
                self.reopen_existentials(from);
            }
        }
        let out = self.node(n).out.clone();
        for e in out {
            let succ = self.edge(e).to;
            if self.node(succ).is_pruned() {
                continue;
            }
            if self.survives_prune(succ, n) {
                let pos = self
                    .node(succ)
                    .inn
                    .iter()
                    .position(|&x| x == e)
                    .expect("edge missing from the in-edges of its target");
                self.node_mut(succ).inn.remove(pos);
                self.record(Undo::RemoveInEdge(succ, pos, e));
            } else {
                self.prune(succ, ds);
            }
        }
    }

    /// `n` lost a neighbour, which may be what met an existential or a minimum restriction:
    /// have the rules look at them again.
    fn reopen_existentials(&mut self, n: NodeId) {
        if self.node(n).is_individual() {
            self.set_apply_next(n, Bucket::Some, 0);
            self.set_apply_next(n, Bucket::Min, 0);
        }
    }

    /// Whether the successor `succ` of the pruned node `n` stays: a nominal, or an individual
    /// that is not below `n` in the tree of creators. That is an ancestor (an edge stored from
    /// the node to its parent, for an inverse role) or a node of another part of the tree: a
    /// merge of two neighbours of a nominal can give a node an edge to a child of another.
    /// (Pellet prunes every blockable successor, the target of a running merge included.)
    fn survives_prune(&self, succ: NodeId, n: NodeId) -> bool {
        let node = self.node(succ);
        node.is_nominal() || (node.is_individual() && !self.is_ancestor(n, succ))
    }

    /// Take `e` out of the out-edges of its source, leaving it in the in-edges of its target
    /// (Pellet `Individual.removeEdge`): a merge moves the edge to the node merged into, and the
    /// old copy stays at the pruned node.
    pub fn remove_out_edge(&mut self, e: EdgeId) {
        let from = self.edge(e).from;
        let pos = self
            .node(from)
            .out
            .iter()
            .position(|&x| x == e)
            .expect("edge missing from the out-edges of its source");
        self.node_mut(from).out.remove(pos);
        self.record(Undo::RemoveOutEdge(from, pos, e));
    }

    // ----- edge queries (Pellet `EdgeList` and `Individual.getR...`) -----

    /// Out-edges of `n` whose role is `role` or a sub-role (Pellet `getRSuccessorEdges`).
    pub fn r_successor_edges<'a>(
        &'a self,
        roles: &'a impl RoleHierarchy,
        n: NodeId,
        role: RoleExpr,
    ) -> impl Iterator<Item = EdgeId> + 'a {
        self.node(n)
            .out
            .iter()
            .copied()
            .filter(move |&e| roles.is_sub_role_of(self.edge(e).role, role))
    }

    /// In-edges of `n` whose role is `role` or a sub-role (Pellet `getRPredecessorEdges`).
    pub fn r_predecessor_edges<'a>(
        &'a self,
        roles: &'a impl RoleHierarchy,
        n: NodeId,
        role: RoleExpr,
    ) -> impl Iterator<Item = EdgeId> + 'a {
        self.node(n)
            .inn
            .iter()
            .copied()
            .filter(move |&e| roles.is_sub_role_of(self.edge(e).role, role))
    }

    /// Out-edges for `role` followed by in-edges for its inverse (Pellet `getRNeighborEdges`).
    pub fn r_neighbor_edges<'a>(
        &'a self,
        roles: &'a impl RoleHierarchy,
        n: NodeId,
        role: RoleExpr,
    ) -> impl Iterator<Item = EdgeId> + 'a {
        self.r_successor_edges(roles, n, role)
            .chain(self.r_predecessor_edges(roles, n, role.inverse()))
    }

    /// [`Graph::r_neighbor_edges`], each with the node at its far end.
    pub fn r_neighbor_ends<'a>(
        &'a self,
        roles: &'a impl RoleHierarchy,
        n: NodeId,
        role: RoleExpr,
    ) -> impl Iterator<Item = (EdgeId, NodeId)> + 'a {
        self.r_neighbor_edges(roles, n, role)
            .map(move |e| (e, self.edge(e).neighbor(n).expect("incident edge")))
    }

    /// What it depends on that edge `e` is one of the [`Graph::r_neighbor_edges`] of `n` for
    /// `role`: the edge, and the role axioms that put its role below `role` (seen from `n`) or
    /// below the inverse of `role`.
    pub fn neighbor_edge_ds(
        &self,
        roles: &impl RoleHierarchy,
        n: NodeId,
        e: EdgeId,
        role: RoleExpr,
    ) -> DepSet {
        let edge = self.edge(e);
        let over = if edge.from == n && roles.is_sub_role_of(edge.role, role) {
            role
        } else {
            role.inverse()
        };
        edge.ds.union(&roles.why_sub(edge.role, over))
    }

    /// The nodes at the far end of [`Graph::r_neighbor_edges`], without duplicates.
    pub fn r_neighbors(
        &self,
        roles: &impl RoleHierarchy,
        n: NodeId,
        role: RoleExpr,
    ) -> Vec<NodeId> {
        let others = self.r_neighbor_ends(roles, n, role).map(|(_, y)| y);
        distinct(others.collect())
    }

    /// The distinct `role`-neighbours of `n` that have `c` (Pellet `EdgeList.getFilteredNeighbors`).
    pub fn r_neighbors_with_type(
        &self,
        roles: &impl RoleHierarchy,
        n: NodeId,
        role: RoleExpr,
        c: TermId,
    ) -> Vec<NodeId> {
        let mut neighbors = self.r_neighbors(roles, n, role);
        neighbors.retain(|&y| self.node(y).has_type(c));
        neighbors
    }

    /// Pellet `hasSuccessor`: an edge from `n` to `to`, whatever its role.
    pub fn has_successor(&self, n: NodeId, to: NodeId) -> bool {
        self.edges_to(n, to).next().is_some()
    }

    /// The distinct `role`-successors of `n` that have `c` (Pellet `getRSuccessors(r, c)`).
    pub fn r_successors_with_type(
        &self,
        roles: &impl RoleHierarchy,
        n: NodeId,
        role: RoleExpr,
        c: TermId,
    ) -> Vec<NodeId> {
        let found = self
            .r_successor_edges(roles, n, role)
            .map(|e| self.edge(e).to)
            .filter(|&y| self.node(y).has_type(c));
        distinct(found.collect())
    }

    /// The `role`-successors of `n` that have `c`, as [`Graph::r_successors_with_type`], plus the
    /// nodes that have `c` and an edge to `n` over a role below the inverse of `role`, except
    /// `n`'s parent. Those are neighbours over `role` that a copy of `n` (a blocked node) has
    /// too: `n` itself (a reflexive role gives every node a self edge, TASK-171) and a child `n`
    /// made for `some(role, C)` when `role` is an inverse, which is stored as an edge from the
    /// child over the named role. The parent is left out: a copy of `n` has a parent of its own,
    /// which blocking asks about separately. A node is given once per edge, so may repeat.
    pub fn r_successors_or_self_with_type<'a>(
        &'a self,
        roles: &'a impl RoleHierarchy,
        n: NodeId,
        role: RoleExpr,
        c: TermId,
    ) -> impl Iterator<Item = NodeId> + 'a {
        let parent = self.node(n).parent();
        let successors = self
            .r_successor_edges(roles, n, role)
            .map(|e| self.edge(e).to);
        let predecessors = self
            .r_predecessor_edges(roles, n, role.inverse())
            .map(|e| self.edge(e).from)
            // A node a merge pruned still has its out-edges at their targets.
            .filter(move |&y| Some(y) != parent && !self.node(y).is_pruned());
        successors
            .chain(predecessors)
            .filter(move |&y| self.node(y).has_type(c))
    }

    /// Out-edges of `n` to `to`, any role (Pellet `getEdgesTo`).
    pub fn edges_to(&self, n: NodeId, to: NodeId) -> impl Iterator<Item = EdgeId> + '_ {
        self.node(n)
            .out
            .iter()
            .copied()
            .filter(move |&e| self.edge(e).to == to)
    }

    /// The nodes above `n` in the tree of creators: its parent, its parent's parent, ...
    pub fn ancestors(&self, n: NodeId) -> impl Iterator<Item = NodeId> + Clone + '_ {
        std::iter::successors(self.node(n).parent(), |&p| self.node(p).parent())
    }

    /// Whether `a` is above `n` in the tree of creators ([`Self::ancestors`]).
    pub fn is_ancestor(&self, a: NodeId, n: NodeId) -> bool {
        self.ancestors(n).any(|p| p == a)
    }

    /// The edges of `n`, in-edges first, each with the node at the other end and the role by
    /// which that node is the subject: an in-edge's role as it is, an out-edge's inverted.
    pub fn seen_by_neighbours(
        &self,
        n: NodeId,
    ) -> impl Iterator<Item = (EdgeId, NodeId, RoleExpr)> + '_ {
        let node = self.node(n);
        let into = node.in_edges().iter().map(|&e| {
            let edge = self.edge(e);
            (e, edge.from, edge.role)
        });
        let out = node.out_edges().iter().map(|&e| {
            let edge = self.edge(e);
            (e, edge.to, edge.role.inverse())
        });
        into.chain(out)
    }

    /// The roles over which `parent` reaches `n`, whichever way the edge between them is stored
    /// (a merge moves an edge, or adds it the other way round, and an inverse existential
    /// stores it from the child): an edge `parent -r-> n` gives `r`, an edge `n -r-> parent`
    /// gives `r-`.
    pub fn roles_from_parent(
        &self,
        n: NodeId,
        parent: NodeId,
    ) -> impl Iterator<Item = RoleExpr> + '_ {
        let node = self.node(n);
        let down = node.inn.iter().filter_map(move |&e| {
            let edge = self.edge(e);
            (edge.from == parent).then_some(edge.role)
        });
        let up = node.out.iter().filter_map(move |&e| {
            let edge = self.edge(e);
            (edge.to == parent).then_some(edge.role.inverse())
        });
        down.chain(up)
    }

    /// Pellet `hasRSuccessor(r)`.
    pub fn has_r_successor(&self, roles: &impl RoleHierarchy, n: NodeId, role: RoleExpr) -> bool {
        self.r_successor_edges(roles, n, role).next().is_some()
    }

    /// Pellet `hasRSuccessor(r, x)`.
    pub fn has_r_successor_node(
        &self,
        roles: &impl RoleHierarchy,
        n: NodeId,
        role: RoleExpr,
        to: NodeId,
    ) -> bool {
        self.r_successor_edges(roles, n, role)
            .any(|e| self.edge(e).to == to)
    }

    /// Pellet `hasRNeighbor(r)`.
    pub fn has_r_neighbor(&self, roles: &impl RoleHierarchy, n: NodeId, role: RoleExpr) -> bool {
        self.r_neighbor_edges(roles, n, role).next().is_some()
    }

    /// Pellet `hasRNeighbor(r, x)`: an edge `n -r-> x` or `x -inverse(r)-> n`.
    pub fn has_r_neighbor_node(
        &self,
        roles: &impl RoleHierarchy,
        n: NodeId,
        role: RoleExpr,
        x: NodeId,
    ) -> bool {
        self.has_r_successor_node(roles, n, role, x)
            || (self.node(x).is_individual()
                && self.has_r_successor_node(roles, x, role.inverse(), n))
    }

    /// Whether `n` has `min` pairwise different `role`-neighbours with type `c` (Pellet
    /// `hasDistinctRNeighborsForMin`); with `only_nominals`, only nominal neighbours count.
    /// `Err` if `control` says to stop, as the search is quadratic.
    #[allow(clippy::too_many_arguments)]
    pub fn has_distinct_r_neighbors_for_min(
        &self,
        roles: &impl RoleHierarchy,
        n: NodeId,
        role: RoleExpr,
        min: u32,
        c: TermId,
        only_nominals: bool,
        control: Option<&Control>,
    ) -> Result<bool, Interruption> {
        let neighbors = self.r_neighbors(roles, n, role);
        let candidates: Vec<NodeId> = neighbors
            .into_iter()
            .filter(|&y| self.node(y).has_type(c) && (!only_nominals || self.node(y).is_nominal()))
            .collect();
        self.has_pairwise_different(&candidates, min as usize, control)
    }

    /// The dependency set explaining that `n` has `max` or more pairwise different
    /// `role`-neighbours with type `c`, or `None` if it does not (Pellet
    /// `hasDistinctRNeighborsForMax`, without the role explanations): the union of the edges
    /// and of the neighbours' dependency sets for `c`. `Err` as in
    /// [`Graph::has_distinct_r_neighbors_for_min`].
    pub fn distinct_r_neighbors_for_max(
        &self,
        roles: &impl RoleHierarchy,
        n: NodeId,
        role: RoleExpr,
        max: u32,
        c: TermId,
        control: Option<&Control>,
    ) -> Result<Option<DepSet>, Interruption> {
        let ends: Vec<_> = self.r_neighbor_ends(roles, n, role).collect();
        let candidates: Vec<NodeId> = ends
            .iter()
            .map(|&(_, y)| y)
            .filter(|&y| self.node(y).has_type(c))
            .collect();
        if ends.len() < max as usize
            || !self.has_pairwise_different(&candidates, max as usize, control)?
        {
            return Ok(None);
        }
        let mut ds = DepSet::empty();
        for (e, y) in ends {
            ds = ds.union(&self.neighbor_edge_ds(roles, n, e, role));
            if let Some(d) = self.node(y).depends(c) {
                ds = ds.union(d);
            }
        }
        Ok(Some(ds))
    }

    /// Greedy grouping of `nodes` into sets of pairwise different nodes, true once a set has
    /// `n` members (the shared loop of Pellet's two `hasDistinctRNeighborsFor...`).
    fn has_pairwise_different(
        &self,
        nodes: &[NodeId],
        n: usize,
        control: Option<&Control>,
    ) -> Result<bool, Interruption> {
        if n <= 1 {
            return Ok(n == 0 || !nodes.is_empty());
        }
        let mut sets: Vec<Vec<NodeId>> = Vec::new();
        let mut ticker = Ticker::default();
        for &y in nodes {
            if let Some(control) = control {
                ticker.tick(control)?;
            }
            let mut added = false;
            // A node different from none joins no set; there can be very many such sets.
            if self.may_differ(y) {
                let mut differences = self.differences_of(y);
                for set in &mut sets {
                    if set.iter().all(|&z| differences.is_different(z)) {
                        set.push(y);
                        added = true;
                        if set.len() >= n {
                            return Ok(true);
                        }
                    }
                }
            }
            if !added {
                sets.push(vec![y]);
            }
        }
        Ok(false)
    }

    // ----- undo -----

    fn undo(&mut self, undo: Undo) {
        match undo {
            Undo::NewNode => {
                let node = self.nodes.pop().expect("node to undo");
                if let Some(name) = node.name {
                    self.named.remove(&name);
                }
                if let Some(value) = node.value() {
                    let nodes = self.valued.get_mut(value).expect("indexed");
                    nodes.pop();
                    if nodes.is_empty() {
                        self.valued.remove(value);
                    }
                }
            }
            Undo::AddType(n, c, bucket) => {
                self.node_mut(n).label.pop(c, bucket);
                if let Some(index) = &mut self.by_type {
                    // Near the end, unless the index was made after the type was added.
                    let nodes = index.get_mut(&c).expect("indexed");
                    let at = nodes.iter().rposition(|&m| m == n).expect("indexed");
                    nodes.swap_remove(at);
                }
            }
            Undo::ApplyNext(n, b, old) => self.node_mut(n).apply_next[b as usize] = old,
            Undo::NewEdge => {
                let edge = self.edges.pop().expect("edge to undo");
                let id = EdgeId(self.edges.len() as u32);
                let out = self.node_mut(edge.from).out.pop();
                let inn = self.node_mut(edge.to).inn.pop();
                debug_assert_eq!((out, inn), (Some(id), Some(id)), "edge undone out of order");
            }
            Undo::AddDifferent(a, b) => {
                self.node_mut(a).differents.remove(&b);
                self.node_mut(b).differents.remove(&a);
            }
            Undo::NewGroup => {
                let group = self.groups.pop().expect("group to undo");
                debug_assert!(group.members.is_empty(), "group undone out of order");
            }
            Undo::JoinGroup(n) => {
                let g = self.node_mut(n).group.take().expect("grouped node");
                let popped = self.groups[g as usize].members.pop();
                debug_assert_eq!(popped, Some(n), "join undone out of order");
            }
            Undo::SetSame(a) => {
                let node = self.node_mut(a);
                let target = node.merged_to.take().expect("merged node");
                node.merge_deps = DepSet::independent();
                let popped = self.node_mut(target).merged.pop();
                debug_assert_eq!(popped, Some(a), "merge undone out of order");
            }
            Undo::Prune(n) => self.node_mut(n).pruned = None,
            Undo::RemoveInEdge(n, pos, e) => self.node_mut(n).inn.insert(pos, e),
            Undo::RemoveOutEdge(n, pos, e) => self.node_mut(n).out.insert(pos, e),
            Undo::SetBlocked(n, old) => {
                if let NodeKind::Individual { blocked, .. } = &mut self.node_mut(n).kind {
                    *blocked = old;
                }
            }
            Undo::SetConceptRoot(n, old) => self.node_mut(n).concept_root = old,
            Undo::SetCacheCut(n, old) => self.node_mut(n).cache_cut = old,
            Undo::SetNominalLevel(n, old) => {
                if let NodeKind::Individual { nominal_level, .. } = &mut self.node_mut(n).kind {
                    *nominal_level = old;
                }
            }
        }
    }
}

/// `nodes` without the later occurrences of a node.
fn distinct(mut nodes: Vec<NodeId>) -> Vec<NodeId> {
    /// The most nodes for which looking through those kept beats hashing them.
    const FEW: usize = 32;
    if nodes.len() <= FEW {
        let mut kept = 0;
        for i in 0..nodes.len() {
            if !nodes[..kept].contains(&nodes[i]) {
                nodes[kept] = nodes[i];
                kept += 1;
            }
        }
        nodes.truncate(kept);
    } else {
        let mut seen = HashSet::default();
        nodes.retain(|&n| seen.insert(n));
    }
    nodes
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tableau::clash::ClashKind;
    use crate::terms::{ClassId, RoleId};

    const R: RoleExpr = RoleExpr::Named(RoleId(0));
    const S: RoleExpr = RoleExpr::Named(RoleId(1));

    struct Fixture {
        terms: Terms,
        a: TermId,
        b: TermId,
    }

    fn fixture() -> Fixture {
        let mut terms = Terms::new();
        let a = terms.class(ClassId(0));
        let b = terms.class(ClassId(1));
        Fixture { terms, a, b }
    }

    fn ds(v: &[u32]) -> DepSet {
        v.iter().copied().collect()
    }

    /// `S` is a sub-role of `R`, and `R` of itself.
    struct SubS;
    impl RoleHierarchy for SubS {
        fn is_sub_role_of(&self, sub: RoleExpr, sup: RoleExpr) -> bool {
            sub == sup || (sub == S && sup == R) || (sub == S.inverse() && sup == R.inverse())
        }

        fn is_functional(&self, _: RoleExpr) -> bool {
            false
        }
    }

    #[test]
    fn individuals_start_with_top() {
        let f = fixture();
        let mut g = Graph::new();
        let x = g.add_individual(&f.terms, IndividualId(7), DepSet::independent());
        assert_eq!(g.node_by_name(IndividualId(7)), Some(x));
        assert!(g.node(x).has_type(f.terms.top()));
        assert!(g.node(x).is_nominal() && g.node(x).is_root());
        assert_eq!(g.node(x).nominal_level(), NOMINAL);
        let y = g.add_fresh_individual(&f.terms, Some(x), ds(&[2]));
        assert_eq!(g.node(y).parent(), Some(x));
        assert_eq!(g.node(y).depth(), 1);
        assert!(g.node(y).is_blockable() && !g.node(y).is_root());
        assert_eq!(g.node(y).depends(f.terms.top()), Some(&ds(&[2])));
        let z = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        assert_eq!(g.node(z).nominal_level(), 1);
        assert!(g.node(z).is_nominal());
    }

    #[test]
    fn types_go_to_buckets_and_conjunctions_expand() {
        let mut f = fixture();
        let some = f.terms.some(R, f.a);
        let all = f.terms.all(R, f.b);
        let or = f.terms.or([f.a, f.b]);
        let and = f.terms.and([some, all]);
        let mut g = Graph::new();
        let x = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        for t in [or, and] {
            assert!(g.add_type(&f.terms, &NoHierarchy, x, t, ds(&[3])));
        }
        let n = g.node(x);
        assert_eq!(n.label().bucket(Bucket::Or), &[or]);
        assert_eq!(n.label().bucket(Bucket::Some), &[some]);
        assert_eq!(n.label().bucket(Bucket::All), &[all]);
        assert!(n.has_type(and));
        assert_eq!(n.depends(all), Some(&ds(&[3])));
        assert!(
            !g.add_type(&f.terms, &NoHierarchy, x, or, DepSet::independent()),
            "repeat is ignored"
        );
        assert_eq!(
            g.node(x).depends(or),
            Some(&ds(&[3])),
            "first dependency set is kept"
        );
    }

    #[test]
    fn complementary_types_clash_with_both_dependency_sets() {
        let mut f = fixture();
        let not_a = f.terms.not(f.a);
        let mut g = Graph::new();
        let x = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        g.add_type(&f.terms, &NoHierarchy, x, f.a, ds(&[1]));
        assert!(g.clash().is_none());
        g.add_type(&f.terms, &NoHierarchy, x, not_a, ds(&[2, 4]));
        let clash = g.clash().expect("clash");
        assert_eq!(clash.kind, ClashKind::Atomic(f.a));
        assert_eq!(clash.ds, ds(&[1, 2, 4]));
        assert_eq!(clash.backjump_target(), 4);
        // Added in the other order, the positive concept is still the one reported.
        let mut g = Graph::new();
        let y = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        g.add_type(&f.terms, &NoHierarchy, y, not_a, ds(&[1]));
        g.add_type(&f.terms, &NoHierarchy, y, f.a, ds(&[2]));
        assert_eq!(g.clash().expect("clash").kind, ClashKind::Atomic(f.a));
    }

    #[test]
    fn bottom_clashes_with_top() {
        let f = fixture();
        let mut g = Graph::new();
        let x = g.add_individual(&f.terms, IndividualId(0), DepSet::independent());
        g.add_type(&f.terms, &NoHierarchy, x, f.terms.bottom(), ds(&[5]));
        assert_eq!(g.clash().expect("clash").ds, ds(&[0, 5]));
    }

    #[test]
    fn an_earlier_clash_is_kept_unless_the_new_one_is_no_later() {
        let f = fixture();
        let mut g = Graph::new();
        let x = g.add_individual(&f.terms, IndividualId(0), DepSet::independent());
        g.set_clash(Clash::unexplained(x, ds(&[2])));
        g.set_clash(Clash::unexplained(x, ds(&[3])));
        assert_eq!(g.clash().expect("clash").ds, ds(&[2]));
        g.set_clash(Clash::unexplained(x, ds(&[1])));
        assert_eq!(g.clash().expect("clash").ds, ds(&[1]));
        g.clear_clash();
        assert!(g.clash().is_none());
    }

    #[test]
    fn restore_undoes_nodes_types_edges_and_cursors() {
        let f = fixture();
        let mut g = Graph::new();
        let x = g.add_individual(&f.terms, IndividualId(0), DepSet::independent());
        let mark = g.mark();
        let y = g.add_fresh_individual(&f.terms, Some(x), ds(&[1]));
        g.add_type(&f.terms, &NoHierarchy, x, f.a, ds(&[1]));
        g.add_edge(&NoHierarchy, x, R, y, ds(&[1]));
        g.set_apply_next(x, Bucket::Atom, 2);
        g.set_blocked(y, true);
        g.set_concept_root(x, true);
        g.restore(mark);
        assert_eq!(g.len(), 1);
        assert!(!g.node(x).has_type(f.a));
        assert!(g.node(x).out_edges().is_empty());
        assert_eq!(g.node(x).apply_next(Bucket::Atom), 0);
        assert!(!g.node(x).is_concept_root());
        assert!(g.edges.is_empty());
    }

    #[test]
    fn restore_removes_the_name_of_a_removed_node() {
        let f = fixture();
        let mut g = Graph::new();
        let mark = g.mark();
        g.add_individual(&f.terms, IndividualId(3), DepSet::independent());
        g.restore(mark);
        assert_eq!(g.node_by_name(IndividualId(3)), None);
        g.add_individual(&f.terms, IndividualId(3), DepSet::independent());
        assert_eq!(g.len(), 1);
    }

    #[test]
    fn edge_queries_follow_sub_roles_and_inverses() {
        let f = fixture();
        let mut g = Graph::new();
        let x = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        let y = g.add_fresh_individual(&f.terms, Some(x), DepSet::independent());
        let z = g.add_fresh_individual(&f.terms, Some(x), DepSet::independent());
        let e = g.add_edge(&SubS, x, S, y, ds(&[1])).expect("new edge");
        g.add_edge(&SubS, z, R, x, ds(&[2]));
        // x -S-> y is found as an R-successor, but not the other way round.
        assert_eq!(
            g.r_successor_edges(&SubS, x, R).collect::<Vec<_>>(),
            vec![e]
        );
        assert!(g.r_successor_edges(&SubS, x, S).next().is_some());
        assert!(g.r_successor_edges(&NoHierarchy, x, R).next().is_none());
        // Neighbours of y by R.inverse are x; neighbours of x by R are y, and z (z -R-> x).
        assert_eq!(g.r_neighbors(&SubS, y, R.inverse()), vec![x]);
        assert_eq!(g.r_neighbors(&SubS, x, R), vec![y]);
        assert_eq!(g.r_neighbors(&SubS, x, R.inverse()), vec![z]);
        assert!(g.has_r_neighbor_node(&SubS, y, R.inverse(), x));
        assert!(g.has_r_neighbor_node(&SubS, x, R.inverse(), z));
        assert!(!g.has_r_neighbor_node(&SubS, x, R, z));
        assert!(g.has_r_neighbor(&SubS, y, R.inverse()));
        assert!(!g.has_r_successor(&SubS, y, R));
        assert_eq!(g.edges_to(x, y).count(), 1);
        assert_eq!(g.edge(e).neighbor(y), Some(x));
        assert_eq!(g.edge(e).neighbor(z), None);
    }

    #[test]
    fn adding_an_edge_covered_by_an_existing_one_does_nothing() {
        let f = fixture();
        let mut g = Graph::new();
        let x = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        let y = g.add_fresh_individual(&f.terms, Some(x), DepSet::independent());
        assert!(g.add_edge(&SubS, x, S, y, DepSet::independent()).is_some());
        assert!(
            g.add_edge(&SubS, x, R, y, DepSet::independent()).is_none(),
            "S is under R"
        );
        assert!(g.add_edge(&SubS, x, S, y, DepSet::independent()).is_none());
        assert_eq!(g.edges.len(), 1);
    }

    #[test]
    fn a_new_edge_resets_the_max_cursors() {
        let f = fixture();
        let mut g = Graph::new();
        let x = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        let y = g.add_fresh_individual(&f.terms, Some(x), DepSet::independent());
        g.set_apply_next(x, Bucket::Max, 4);
        g.set_apply_next(y, Bucket::Max, 4);
        g.add_edge(&NoHierarchy, x, R, y, DepSet::independent());
        assert_eq!(g.node(x).apply_next(Bucket::Max), 0);
        assert_eq!(g.node(y).apply_next(Bucket::Max), 0);
    }

    #[test]
    fn the_members_of_a_difference_group_are_different_until_it_is_undone() {
        let f = fixture();
        let mut g = Graph::new();
        let n: Vec<NodeId> = (0..5)
            .map(|_| g.add_fresh_individual(&f.terms, None, DepSet::independent()))
            .collect();
        let mark = g.mark();
        let group = g.add_difference_group(ds(&[1]));
        for &m in &n[..3] {
            g.join_difference_group(m, group);
        }
        assert!(g.set_different(n[0], n[3], ds(&[2])));
        assert!(!g.set_different(n[0], n[1], ds(&[3])), "already different");
        assert_eq!(g.difference_dependency(n[2], n[1]), Some(ds(&[1])));
        assert!(!g.is_different(n[1], n[1]) && !g.is_different(n[1], n[3]));
        let of_first: Vec<NodeId> = g.differents(n[0]).map(|(m, _)| m).collect();
        assert_eq!(of_first, vec![n[3], n[1], n[2]]);
        // A merge passes on the differences of the group, and members cannot be merged.
        g.inherit_differents(n[4], n[1], &ds(&[4]));
        assert_eq!(g.difference_dependency(n[4], n[0]), Some(ds(&[1, 4])));
        assert!(!g.set_same(n[0], n[2], ds(&[5])));
        assert_eq!(g.clash().expect("a clash").ds, ds(&[5]));
        g.clear_clash();
        g.restore(mark);
        assert!(!g.is_different(n[0], n[1]) && !g.is_different(n[4], n[0]));
        assert_eq!(g.differents(n[0]).count(), 0);
    }

    #[test]
    fn merging_follows_chains_and_is_undone() {
        let f = fixture();
        let mut g = Graph::new();
        let n: Vec<NodeId> = (0..3)
            .map(|_| g.add_fresh_individual(&f.terms, None, DepSet::independent()))
            .collect();
        let mark = g.mark();
        assert!(g.set_same(n[0], n[1], ds(&[1])));
        assert!(g.set_same(n[1], n[2], ds(&[2])));
        assert_eq!(g.same(n[0]), n[2]);
        assert!(g.is_same(n[0], n[2]));
        assert!(!g.set_same(n[0], n[2], ds(&[3])), "already the same");
        assert_eq!(g.merge_dependency(n[0], false), ds(&[1]));
        assert_eq!(g.merge_dependency(n[0], true), ds(&[1, 2]));
        let all = g.all_merged(n[2]);
        // The walk starts from `{0}` (independent), as Pellet's does.
        assert_eq!(all.get(&n[1]), Some(&ds(&[0, 2])));
        assert_eq!(all.get(&n[0]), Some(&ds(&[0, 1, 2])));
        // A merged node ignores new types.
        assert!(!g.add_type(&f.terms, &NoHierarchy, n[0], f.a, DepSet::independent()));
        g.restore(mark);
        assert_eq!(g.same(n[0]), n[0]);
        assert!(g.node(n[2]).merged().is_empty());
        assert!(g.node(n[0]).merge_deps.is_independent());
    }

    #[test]
    fn same_and_different_conflict_in_both_orders() {
        let f = fixture();
        let mut g = Graph::new();
        let x = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        let y = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        assert!(g.set_different(x, y, ds(&[1])));
        assert!(!g.set_different(y, x, ds(&[1])), "symmetric, already known");
        assert!(g.is_different(y, x));
        assert!(!g.set_same(x, y, ds(&[2])));
        let clash = g.clash().expect("clash");
        assert_eq!(clash.kind, ClashKind::Nominal(y));
        assert_eq!(clash.ds, ds(&[2]));

        let mut g = Graph::new();
        let x = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        let y = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        g.set_same(x, y, ds(&[1]));
        assert!(!g.set_different(x, y, ds(&[2])));
        // The merge dependencies are united in, including the independent `{0}` of `y`.
        assert_eq!(g.clash().expect("clash").ds, ds(&[0, 1, 2]));
        assert!(
            !g.is_different(x, y),
            "a dependent clash records no difference"
        );
    }

    #[test]
    fn walking_the_differences_of_a_node_answers_as_looking_each_up_does() {
        let f = fixture();
        let mut g = Graph::new();
        let n: Vec<NodeId> = (0..60)
            .map(|_| g.add_fresh_individual(&f.terms, None, DepSet::independent()))
            .collect();
        let group = g.add_difference_group(ds(&[1]));
        for &m in &n[..4] {
            g.join_difference_group(m, group);
        }
        for i in [1, 5, 6, 7, 30, 59] {
            g.set_different(n[0], n[i], ds(&[i as u32]));
        }
        // Near, far, backwards, repeated and past the end.
        for i in [0, 1, 1, 2, 7, 6, 59, 3, 30, 31, 5, 58, 59, 59, 1] {
            let mut differences = g.differences_of(n[0]);
            let mut walked = g.differences_of(n[0]);
            for &other in &[n[i], n[(i + 25) % 60], n[i]] {
                assert_eq!(
                    walked.asserted(other),
                    g.asserted_difference(n[0], other),
                    "{other:?}"
                );
            }
            assert_eq!(differences.is_different(n[i]), g.is_different(n[0], n[i]));
        }
        let mut walked = g.differences_of(n[0]);
        let found: Vec<NodeId> = n
            .iter()
            .copied()
            .filter(|&m| walked.is_different(m))
            .collect();
        assert_eq!(found, [1, 2, 3, 5, 6, 7, 30, 59].map(|i| n[i]));
    }

    #[test]
    fn distinct_nodes_keep_the_order_of_their_first_occurrence() {
        for len in [0, 5, 32, 33, 200] {
            let nodes: Vec<NodeId> = (0..len).map(|i| NodeId((i * 7) % 11)).collect();
            let mut expected: Vec<NodeId> = Vec::new();
            for &n in &nodes {
                if !expected.contains(&n) {
                    expected.push(n);
                }
            }
            assert_eq!(distinct(nodes), expected, "{len}");
        }
    }

    #[test]
    fn differences_can_be_inherited() {
        let f = fixture();
        let mut g = Graph::new();
        let n: Vec<NodeId> = (0..3)
            .map(|_| g.add_fresh_individual(&f.terms, None, DepSet::independent()))
            .collect();
        g.set_different(n[1], n[2], ds(&[2]));
        g.inherit_differents(n[0], n[1], &ds(&[1]));
        assert!(g.is_different(n[0], n[2]));
        assert_eq!(
            g.differents(n[0]).next().map(|(_, d)| d.clone()),
            Some(ds(&[1, 2]))
        );
    }

    #[test]
    fn pruning_covers_blockable_descendants_and_detaches_nominal_successors() {
        let f = fixture();
        let mut g = Graph::new();
        let root = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        let kid = g.add_fresh_individual(&f.terms, Some(root), DepSet::independent());
        let grandkid = g.add_fresh_individual(&f.terms, Some(kid), DepSet::independent());
        let nominal = g.add_individual(&f.terms, IndividualId(0), DepSet::independent());
        g.add_edge(&NoHierarchy, root, R, kid, DepSet::independent());
        g.add_edge(&NoHierarchy, kid, R, grandkid, DepSet::independent());
        let to_nominal = g.add_edge(&NoHierarchy, kid, S, nominal, DepSet::independent());
        let mark = g.mark();
        g.prune(kid, &ds(&[4]));
        assert!(g.node(kid).is_pruned() && g.node(grandkid).is_pruned());
        assert!(!g.node(root).is_pruned() && !g.node(nominal).is_pruned());
        assert_eq!(g.node(kid).pruned(), Some(&ds(&[4])));
        assert!(g.node(nominal).in_edges().is_empty());
        g.prune(kid, &ds(&[9]));
        assert_eq!(
            g.node(kid).pruned(),
            Some(&ds(&[4])),
            "pruning twice keeps the first"
        );
        g.restore(mark);
        assert!(!g.node(kid).is_pruned() && !g.node(grandkid).is_pruned());
        assert_eq!(g.node(nominal).in_edges(), &[to_nominal.expect("edge")]);
    }

    #[test]
    fn pruning_takes_the_edge_to_a_pruned_node_from_a_live_one() {
        let f = fixture();
        let mut g = Graph::new();
        let root = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        let mut below = |p| g.add_fresh_individual(&f.terms, Some(p), DepSet::independent());
        let (kid, other) = (below(root), below(root));
        // A merge gave `other` an edge to `kid`.
        let cross = g.add_edge(&NoHierarchy, other, R, kid, DepSet::independent());
        g.set_apply_next(other, Bucket::Some, 1);
        g.set_apply_next(other, Bucket::Min, 1);
        let mark = g.mark();
        g.prune(kid, &ds(&[1]));
        assert!(g.node(other).out_edges().is_empty());
        assert_eq!(g.node(other).apply_next(Bucket::Some), 0);
        assert_eq!(g.node(other).apply_next(Bucket::Min), 0);
        g.restore(mark);
        assert_eq!(g.node(other).out_edges(), &[cross.expect("edge")]);
        assert_eq!(g.node(other).apply_next(Bucket::Some), 1);
    }

    #[test]
    fn pruning_spares_a_successor_that_is_not_a_descendant() {
        let f = fixture();
        let mut g = Graph::new();
        let root = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        let mut below = |p| g.add_fresh_individual(&f.terms, Some(p), DepSet::independent());
        let (kid, other) = (below(root), below(root));
        let cousin = below(other);
        // A merge gave `kid` an edge to a child of its sibling.
        let cross = g.add_edge(&NoHierarchy, kid, R, cousin, DepSet::independent());
        let mark = g.mark();
        g.prune(kid, &ds(&[1]));
        assert!(!g.node(cousin).is_pruned());
        assert!(g.node(cousin).in_edges().is_empty());
        g.restore(mark);
        assert_eq!(g.node(cousin).in_edges(), &[cross.expect("edge")]);
    }

    #[test]
    #[should_panic(expected = "pruned")]
    fn adding_a_type_to_a_pruned_node_is_a_bug() {
        let f = fixture();
        let mut g = Graph::new();
        let x = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        g.prune(x, &ds(&[1]));
        g.add_type(&f.terms, &NoHierarchy, x, f.a, DepSet::independent());
    }

    #[test]
    fn distinct_neighbours_for_min_and_max() {
        let f = fixture();
        let mut g = Graph::new();
        let x = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        let ys: Vec<NodeId> = (0..3)
            .map(|i| {
                let y = g.add_fresh_individual(&f.terms, Some(x), DepSet::independent());
                g.add_type(&f.terms, &NoHierarchy, y, f.a, ds(&[i + 1]));
                g.add_edge(&NoHierarchy, x, R, y, ds(&[i + 1]));
                y
            })
            .collect();
        let has = |g: &Graph, n, c| {
            let found = g.has_distinct_r_neighbors_for_min(&NoHierarchy, x, R, n, c, false, None);
            found.expect("nothing to stop it")
        };
        assert!(has(&g, 1, f.terms.top()));
        assert!(has(&g, 1, f.a));
        assert!(!has(&g, 1, f.b));
        assert!(!has(&g, 2, f.a), "not yet known to be different");
        g.set_different(ys[0], ys[1], DepSet::independent());
        assert!(has(&g, 2, f.a));
        assert!(!has(&g, 3, f.a));
        g.set_different(ys[2], ys[0], DepSet::independent());
        g.set_different(ys[2], ys[1], DepSet::independent());
        assert!(has(&g, 3, f.a));
        let nominals = g.has_distinct_r_neighbors_for_min(&NoHierarchy, x, R, 1, f.a, true, None);
        assert_eq!(nominals, Ok(false));

        let ds3 = g.distinct_r_neighbors_for_max(&NoHierarchy, x, R, 3, f.a, None);
        assert_eq!(ds3, Ok(Some(ds(&[1, 2, 3]))));
        assert_eq!(
            g.distinct_r_neighbors_for_max(&NoHierarchy, x, R, 4, f.a, None),
            Ok(None)
        );
    }

    // ----- random mutation against snapshots -----

    struct Rng(u64);
    impl Rng {
        fn next(&mut self, n: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 % n as u64) as usize
        }
    }

    /// Everything except the trail.
    fn same_state(a: &Graph, b: &Graph) -> bool {
        a.nodes == b.nodes && a.edges == b.edges && a.named == b.named && a.clash == b.clash
    }

    #[test]
    fn a_weaker_number_restriction_is_in_the_label_but_no_bucket() {
        let mut f = fixture();
        let top = Terms::TOP;
        let (min3, min2) = (f.terms.min(3, R, f.a), f.terms.min(2, R, f.a));
        let (min2_top, min2_s) = (f.terms.min(2, R, top), f.terms.min(2, S, f.a));
        let (max1, max2) = (f.terms.max(1, R, f.a), f.terms.max(2, R, f.a));
        let (max2_sub, max2_other) = (f.terms.max(2, S, f.a), f.terms.max(2, R, f.b));
        let mut g = Graph::new();
        let x = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        let y = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        // `S` is below `R`: a minimum over `S` implies the same over `R`, a maximum over `R`
        // implies the same over `S`.
        for c in [min3, min2, min2_top, min2_s] {
            g.add_type(&f.terms, &SubS, x, c, DepSet::independent());
        }
        for c in [max1, max2, max2_sub, max2_other] {
            g.add_type(&f.terms, &SubS, y, c, DepSet::independent());
        }
        let (n, m) = (g.node(x), g.node(y));
        assert_eq!(n.label().bucket(Bucket::Min), &[min3, min2_s]);
        assert_eq!(m.label().bucket(Bucket::Max), &[max1, max2_other]);
        assert!(n.has_type(min2) && n.has_type(min2_top) && m.has_type(max2));
        assert!(g.clash().is_none());
    }

    #[test]
    fn a_maximum_below_a_minimum_is_a_clash_either_way_round() {
        let mut f = fixture();
        let (min2, max1) = (f.terms.min(2, S, f.a), f.terms.max(1, R, f.a));
        let max1_b = f.terms.max(1, R, f.b);
        for (first, second) in [(min2, max1), (max1, min2)] {
            let mut g = Graph::new();
            let x = g.add_fresh_individual(&f.terms, None, DepSet::independent());
            g.add_type(&f.terms, &SubS, x, first, ds(&[1]));
            assert!(g.clash().is_none());
            g.add_type(&f.terms, &SubS, x, second, ds(&[2]));
            let clash = g.clash().expect("min-max clash");
            assert_eq!(clash.kind, ClashKind::MinMax);
            assert_eq!(clash.ds, ds(&[1, 2]));
        }
        // Another filler, or a role that is not below, is no clash.
        let mut g = Graph::new();
        let x = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        g.add_type(&f.terms, &SubS, x, min2, DepSet::independent());
        g.add_type(&f.terms, &SubS, x, max1_b, DepSet::independent());
        assert!(g.clash().is_none());
        let min2_r = f.terms.min(2, R, f.a);
        let max1_s = f.terms.max(1, S, f.a);
        let x = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        g.add_type(&f.terms, &SubS, x, min2_r, DepSet::independent());
        g.add_type(&f.terms, &SubS, x, max1_s, DepSet::independent());
        assert!(g.clash().is_none(), "min over r is not below max over s");
    }

    #[test]
    fn has_max1_needs_an_unqualified_one_over_a_role_above() {
        let mut f = fixture();
        let top = Terms::TOP;
        let (max1_top, max1_a) = (f.terms.max(1, R, top), f.terms.max(1, R, f.a));
        let mut g = Graph::new();
        let x = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        g.add_type(&f.terms, &SubS, x, max1_a, DepSet::independent());
        assert_eq!(g.node(x).has_max1(&f.terms, &SubS, S), None);
        g.add_type(&f.terms, &SubS, x, max1_top, ds(&[4]));
        assert_eq!(g.node(x).has_max1(&f.terms, &SubS, S), Some(ds(&[4])));
        assert_eq!(g.node(x).has_max1(&f.terms, &SubS, R), Some(ds(&[4])));
        assert_eq!(g.node(x).has_max1(&f.terms, &SubS, R.inverse()), None);
    }

    #[test]
    fn removing_an_out_edge_keeps_the_in_edge_and_is_undone() {
        let f = fixture();
        let mut g = Graph::new();
        let x = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        let y = g.add_fresh_individual(&f.terms, Some(x), DepSet::independent());
        let e1 = g
            .add_edge(&NoHierarchy, x, R, y, DepSet::independent())
            .unwrap();
        let e2 = g
            .add_edge(&NoHierarchy, x, S, y, DepSet::independent())
            .unwrap();
        let mark = g.mark();
        g.remove_out_edge(e1);
        assert_eq!(g.node(x).out_edges(), &[e2]);
        assert_eq!(g.node(y).in_edges(), &[e1, e2]);
        assert!(!g.has_r_successor_node(&NoHierarchy, x, R, y));
        g.restore(mark);
        assert_eq!(g.node(x).out_edges(), &[e1, e2], "back in its place");
    }

    #[test]
    fn successors_with_a_type_are_distinct_nodes_over_sub_roles() {
        let f = fixture();
        let mut g = Graph::new();
        let x = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        let (y, z) = (
            g.add_fresh_individual(&f.terms, Some(x), DepSet::independent()),
            g.add_fresh_individual(&f.terms, Some(x), DepSet::independent()),
        );
        g.add_type(&f.terms, &NoHierarchy, y, f.a, DepSet::independent());
        g.add_edge(&SubS, x, R, y, DepSet::independent());
        g.add_edge(&SubS, x, S, y, DepSet::independent());
        g.add_edge(&SubS, x, S, z, DepSet::independent());
        assert_eq!(g.r_successors_with_type(&SubS, x, R, f.a), vec![y]);
        assert_eq!(
            g.r_successors_with_type(&SubS, x, R, Terms::TOP),
            vec![y, z]
        );
        assert!(g.has_successor(x, z) && !g.has_successor(z, x));
    }

    #[test]
    fn restore_matches_a_snapshot_after_random_mutations() {
        let mut terms = Terms::new();
        let classes: Vec<TermId> = (0..4).map(|i| terms.class(ClassId(i))).collect();
        let mut pool = classes.clone();
        for &c in &classes {
            pool.push(terms.not(c));
            pool.push(terms.some(R, c));
            pool.push(terms.all(S, c));
            pool.push(terms.max(1, R, c));
            pool.push(terms.max(2, S, c));
            pool.push(terms.min(2, R, c));
        }
        pool.push(terms.max(0, R, Terms::TOP));
        pool.push(terms.min(1, R, Terms::TOP));
        pool.push(terms.and([classes[0], classes[1]]));
        pool.push(terms.or([classes[2], classes[3]]));
        let roles = [R, S, R.inverse()];

        for seed in 1..=40u64 {
            let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15));
            let mut g = Graph::new();
            g.add_individual(&terms, IndividualId(0), DepSet::independent());
            let mut marks: Vec<(Mark, Graph)> = Vec::new();
            for _ in 0..300 {
                let n = NodeId(rng.next(g.len()) as u32);
                let m = NodeId(rng.next(g.len()) as u32);
                let live = |x: NodeId| !g.node(x).is_pruned() && !g.node(x).is_merged();
                let d = ds(&[rng.next(6) as u32, rng.next(6) as u32]);
                match rng.next(12) {
                    0 => {
                        let parent = if rng.next(4) == 0 { None } else { Some(n) };
                        g.add_fresh_individual(&terms, parent, d);
                    }
                    1 | 2 if live(n) => {
                        g.add_type(&terms, &SubS, n, pool[rng.next(pool.len())], d);
                    }
                    3 if live(n) && g.node(n).is_individual() => {
                        g.add_edge(&SubS, n, roles[rng.next(3)], m, d);
                    }
                    4 if n != m => {
                        g.set_different(n, m, d);
                    }
                    5 if n != m && !g.node(n).is_merged() => {
                        g.set_same(n, m, d);
                    }
                    6 => g.prune(n, &d),
                    7 => g.set_apply_next(n, Bucket::ALL[rng.next(7)], rng.next(3)),
                    8 => g.set_blocked(n, rng.next(2) == 0),
                    9 => g.set_clash(Clash::unexplained(n, d)),
                    10 if !g.edges.is_empty() => {
                        let e = EdgeId(rng.next(g.edges.len()) as u32);
                        if g.node(g.edge(e).from).out.contains(&e) {
                            g.remove_out_edge(e);
                        }
                    }
                    _ => {
                        if rng.next(2) == 0 || marks.is_empty() {
                            marks.push((g.mark(), g.clone()));
                        } else {
                            let at = rng.next(marks.len());
                            marks.truncate(at + 1);
                            let (mark, snapshot) = marks.pop().expect("non-empty");
                            g.restore(mark);
                            // The clash is not undone, so compare with it copied across.
                            let mut expected = snapshot;
                            expected.clash = g.clash.clone();
                            assert!(same_state(&g, &expected), "seed {seed}");
                        }
                    }
                }
            }
        }
    }
}

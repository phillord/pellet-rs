//! The completion graph (Pellet `ABox` working graph, `Node`, `Individual`, `Literal`, `Edge`,
//! `EdgeList`, `NodeMerge`).
//!
//! Nodes and edges live in arenas addressed by [`NodeId`] and [`EdgeId`], so there are no
//! reference cycles. Ids are allocation order, which is what lets undoing node creation be a
//! `pop`.
//!
//! Every mutation goes through a `Graph` method that pushes an undo record on a trail. A
//! [`Restore::mark`] remembers the trail length and [`Restore::restore`] pops back to it. This
//! is the design chosen by the backtracking spike (`docs/architecture.md`, section 12): it
//! replaces Pellet's per-fact branch stamps and the restore scan over all nodes. The fields of
//! [`Node`] are private so a mutation cannot skip the trail.
//!
//! Roles on edges are [`RoleExpr`]s stored as given. Pellet's edge queries match by
//! `isSubRoleOf`, so queries here take a [`RoleHierarchy`].
//!
//! Not here, because they need the role box or the TBox and belong with the strategy (TASK-15,
//! 69): `mergeTo` (copying a merged node's types and edges), the min/max redundancy and clash
//! checks of `Individual.addType`, top and bottom role handling in `addEdge`, and the clash for
//! a negated self restriction. Literals carry no datatype value yet (TASK-22, 23).

use std::collections::{BTreeMap, HashMap};

use crate::tableau::clash::Clash;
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
}

/// A hierarchy with no sub-roles: a role is only a sub-role of itself.
#[derive(Clone, Copy, Debug, Default)]
pub struct NoHierarchy;

impl RoleHierarchy for NoHierarchy {
    fn is_sub_role_of(&self, sub: RoleExpr, sup: RoleExpr) -> bool {
        sub == sup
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

/// A pending merge of `source` into `target` (Pellet `NodeMerge`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NodeMerge {
    pub source: NodeId,
    pub target: NodeId,
    pub ds: DepSet,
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
        /// The data value as a nominal concept, when known. A literal with a value is a nominal.
        value: Option<TermId>,
    },
}

/// A node of the completion graph.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Node {
    name: Option<IndividualId>,
    kind: NodeKind,
    label: Label,
    /// Next unprocessed position in each label bucket (Pellet `applyNext`).
    apply_next: [u32; Bucket::COUNT],
    differents: BTreeMap<NodeId, DepSet>,
    merged_to: Option<NodeId>,
    merge_deps: DepSet,
    merged: Vec<NodeId>,
    pruned: Option<DepSet>,
    out: Vec<EdgeId>,
    inn: Vec<EdgeId>,
    concept_root: bool,
}

impl Node {
    fn new(name: Option<IndividualId>, kind: NodeKind) -> Self {
        Node {
            name,
            kind,
            label: Label::default(),
            apply_next: [0; Bucket::COUNT],
            differents: BTreeMap::new(),
            merged_to: None,
            merge_deps: DepSet::independent(),
            merged: Vec::new(),
            pruned: None,
            out: Vec::new(),
            inn: Vec::new(),
            concept_root: false,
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
    pub fn is_blocked(&self) -> bool {
        matches!(self.kind, NodeKind::Individual { blocked: true, .. })
    }
    /// Pellet `getNominalLevel`: [`NOMINAL`] for asserted individuals, [`BLOCKABLE`] for
    /// generated ones, and for a literal by whether it has a value.
    pub fn nominal_level(&self) -> u32 {
        match self.kind {
            NodeKind::Individual { nominal_level, .. } => nominal_level,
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
    /// Pellet `isDifferent` for asserted differences (no unique name assumption).
    pub fn is_different(&self, other: NodeId) -> bool {
        self.differents.contains_key(&other)
    }
    pub fn differents(&self) -> impl Iterator<Item = (NodeId, &DepSet)> {
        self.differents.iter().map(|(&n, d)| (n, d))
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

/// One reversible step.
#[derive(Clone, Debug)]
enum Undo {
    NewNode,
    AddType(NodeId, TermId, Option<Bucket>),
    ApplyNext(NodeId, Bucket, u32),
    NewEdge,
    AddDifferent(NodeId, NodeId),
    SetSame(NodeId),
    Prune(NodeId),
    RemoveInEdge(NodeId, usize, EdgeId),
    SetBlocked(NodeId, bool),
    SetConceptRoot(NodeId, bool),
}

/// Position in the undo trail.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mark(usize);

/// The completion graph: nodes, edges, the current clash and the undo trail.
#[derive(Clone, Debug, Default)]
pub struct Graph {
    nodes: Vec<Node>,
    edges: Vec<Edge>,
    named: HashMap<IndividualId, NodeId>,
    clash: Option<Clash>,
    trail: Vec<Undo>,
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

    fn node_mut(&mut self, n: NodeId) -> &mut Node {
        &mut self.nodes[n.0 as usize]
    }

    /// Forget the undo trail; marks taken earlier become invalid. For when no branch is open.
    pub fn forget_history(&mut self) {
        self.trail.clear();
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
        self.nodes.push(node);
        self.trail.push(Undo::NewNode);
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
        self.add_type(terms, id, terms.top(), ds);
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
        self.add_type(terms, id, terms.top(), ds);
        id
    }

    /// Add a literal node. Datatype types are added by the datatype rules.
    pub fn add_literal(&mut self, value: Option<TermId>) -> NodeId {
        self.push_node(Node::new(None, NodeKind::Literal { value }))
    }

    pub fn set_concept_root(&mut self, n: NodeId, root: bool) {
        let old = self.node(n).concept_root;
        if old != root {
            self.node_mut(n).concept_root = root;
            self.trail.push(Undo::SetConceptRoot(n, old));
        }
    }

    pub fn set_blocked(&mut self, n: NodeId, blocked: bool) {
        let node = self.node_mut(n);
        if let NodeKind::Individual { blocked: b, .. } = &mut node.kind {
            if *b != blocked {
                let old = std::mem::replace(b, blocked);
                self.trail.push(Undo::SetBlocked(n, old));
            }
        }
    }

    // ----- labels -----

    /// Add concept `c` (in NNF) to node `n` (Pellet `Individual.addType`). Returns whether it was
    /// new. A merged node ignores the type; adding to a pruned node is a bug and panics. A
    /// conjunction adds each conjunct. If the complement of `c` is already present an atomic
    /// clash is set, depending on both sets.
    pub fn add_type(&mut self, terms: &Terms, n: NodeId, c: TermId, ds: DepSet) -> bool {
        let node = self.node(n);
        assert!(!node.is_pruned(), "adding a type to a pruned node");
        if node.is_merged() || node.has_type(c) {
            return false;
        }
        let bucket = Bucket::of(terms, c);
        let clash = terms
            .find_not(c)
            .and_then(|neg| node.depends(neg).map(|d| (neg, d.union(&ds))));
        self.node_mut(n).label.insert(c, bucket, ds.clone());
        self.trail.push(Undo::AddType(n, c, bucket));
        if let Some((neg, clash_ds)) = clash {
            let positive = if matches!(terms.get(neg), Term::Not(_)) {
                c
            } else {
                neg
            };
            self.set_clash(Clash::atomic(n, clash_ds, positive));
        }
        if let Term::And(conjuncts) = terms.get(c) {
            for &conjunct in conjuncts.iter() {
                self.add_type(terms, n, conjunct, ds.clone());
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

    /// Reset all the cursors of a node to 0, so every rule looks at it again.
    pub fn reset_apply_next(&mut self, n: NodeId) {
        for b in Bucket::ALL {
            self.set_apply_next(n, b, 0);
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
        if self.has_r_successor_node(roles, from, role, to) {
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
        self.trail.push(Undo::NewEdge);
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

    pub fn is_different(&self, a: NodeId, b: NodeId) -> bool {
        self.node(a).is_different(b)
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
        self.trail.push(Undo::SetSame(a));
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
        self.trail.push(Undo::AddDifferent(a, b));
        true
    }

    /// Make `a` inherit every difference of `b` (Pellet `inheritDifferents`).
    pub fn inherit_differents(&mut self, a: NodeId, b: NodeId, ds: &DepSet) {
        let diffs: Vec<(NodeId, DepSet)> = self
            .node(b)
            .differents()
            .map(|(n, d)| (n, d.clone()))
            .collect();
        for (other, d) in diffs {
            self.set_different(a, other, ds.union(&d));
        }
    }

    /// Prune `n` and its blockable descendants (Pellet `Individual.prune`): they stay in the
    /// graph but are marked, and nominal successors lose the in-edge from a pruned node.
    pub fn prune(&mut self, n: NodeId, ds: &DepSet) {
        if self.node(n).is_pruned() {
            return;
        }
        self.node_mut(n).pruned = Some(ds.clone());
        self.trail.push(Undo::Prune(n));
        let out = self.node(n).out.clone();
        for e in out {
            let succ = self.edge(e).to;
            if self.node(succ).is_pruned() {
                continue;
            }
            if self.node(succ).is_nominal() {
                let pos = self
                    .node(succ)
                    .inn
                    .iter()
                    .position(|&x| x == e)
                    .expect("edge missing from the in-edges of its target");
                self.node_mut(succ).inn.remove(pos);
                self.trail.push(Undo::RemoveInEdge(succ, pos, e));
            } else {
                self.prune(succ, ds);
            }
        }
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

    /// The nodes at the far end of [`Graph::r_neighbor_edges`], without duplicates.
    pub fn r_neighbors(
        &self,
        roles: &impl RoleHierarchy,
        n: NodeId,
        role: RoleExpr,
    ) -> Vec<NodeId> {
        let mut out: Vec<NodeId> = Vec::new();
        for e in self.r_neighbor_edges(roles, n, role) {
            let other = self.edge(e).neighbor(n).expect("incident edge");
            if !out.contains(&other) {
                out.push(other);
            }
        }
        out
    }

    /// Out-edges of `n` to `to`, any role (Pellet `getEdgesTo`).
    pub fn edges_to(&self, n: NodeId, to: NodeId) -> impl Iterator<Item = EdgeId> + '_ {
        self.node(n)
            .out
            .iter()
            .copied()
            .filter(move |&e| self.edge(e).to == to)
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
    pub fn has_distinct_r_neighbors_for_min(
        &self,
        roles: &impl RoleHierarchy,
        n: NodeId,
        role: RoleExpr,
        min: u32,
        c: TermId,
        only_nominals: bool,
    ) -> bool {
        let neighbors = self.r_neighbors(roles, n, role);
        if min == 1 && !only_nominals && c == Terms::TOP {
            return !neighbors.is_empty();
        }
        let candidates: Vec<NodeId> = neighbors
            .into_iter()
            .filter(|&y| self.node(y).has_type(c) && (!only_nominals || self.node(y).is_nominal()))
            .collect();
        self.has_pairwise_different(&candidates, min as usize)
    }

    /// The dependency set explaining that `n` has `max` or more pairwise different
    /// `role`-neighbours with type `c`, or `None` if it does not (Pellet
    /// `hasDistinctRNeighborsForMax`, without the role explanations): the union of the edges
    /// and of the neighbours' dependency sets for `c`.
    pub fn distinct_r_neighbors_for_max(
        &self,
        roles: &impl RoleHierarchy,
        n: NodeId,
        role: RoleExpr,
        max: u32,
        c: TermId,
    ) -> Option<DepSet> {
        let edges: Vec<EdgeId> = self.r_neighbor_edges(roles, n, role).collect();
        let candidates: Vec<NodeId> = edges
            .iter()
            .map(|&e| self.edge(e).neighbor(n).expect("incident edge"))
            .filter(|&y| self.node(y).has_type(c))
            .collect();
        if edges.len() < max as usize || !self.has_pairwise_different(&candidates, max as usize) {
            return None;
        }
        let mut ds = DepSet::empty();
        for &e in &edges {
            ds = ds.union(&self.edge(e).ds);
            let y = self.edge(e).neighbor(n).expect("incident edge");
            if let Some(d) = self.node(y).depends(c) {
                ds = ds.union(d);
            }
        }
        Some(ds)
    }

    /// Greedy grouping of `nodes` into sets of pairwise different nodes, true once a set has
    /// `n` members (the shared loop of Pellet's two `hasDistinctRNeighborsFor...`).
    fn has_pairwise_different(&self, nodes: &[NodeId], n: usize) -> bool {
        if n <= 1 {
            return n == 0 || !nodes.is_empty();
        }
        let mut sets: Vec<Vec<NodeId>> = Vec::new();
        for &y in nodes {
            let mut added = false;
            for set in &mut sets {
                if set.iter().all(|&z| self.is_different(y, z)) {
                    set.push(y);
                    added = true;
                    if set.len() >= n {
                        return true;
                    }
                }
            }
            if !added {
                sets.push(vec![y]);
            }
        }
        false
    }

    // ----- undo -----

    fn undo(&mut self, undo: Undo) {
        match undo {
            Undo::NewNode => {
                let node = self.nodes.pop().expect("node to undo");
                if let Some(name) = node.name {
                    self.named.remove(&name);
                }
            }
            Undo::AddType(n, c, bucket) => self.node_mut(n).label.pop(c, bucket),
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
            Undo::SetSame(a) => {
                let node = self.node_mut(a);
                let target = node.merged_to.take().expect("merged node");
                node.merge_deps = DepSet::independent();
                let popped = self.node_mut(target).merged.pop();
                debug_assert_eq!(popped, Some(a), "merge undone out of order");
            }
            Undo::Prune(n) => self.node_mut(n).pruned = None,
            Undo::RemoveInEdge(n, pos, e) => self.node_mut(n).inn.insert(pos, e),
            Undo::SetBlocked(n, old) => {
                if let NodeKind::Individual { blocked, .. } = &mut self.node_mut(n).kind {
                    *blocked = old;
                }
            }
            Undo::SetConceptRoot(n, old) => self.node_mut(n).concept_root = old,
        }
    }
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
            assert!(g.add_type(&f.terms, x, t, ds(&[3])));
        }
        let n = g.node(x);
        assert_eq!(n.label().bucket(Bucket::Or), &[or]);
        assert_eq!(n.label().bucket(Bucket::Some), &[some]);
        assert_eq!(n.label().bucket(Bucket::All), &[all]);
        assert!(n.has_type(and));
        assert_eq!(n.depends(all), Some(&ds(&[3])));
        assert!(
            !g.add_type(&f.terms, x, or, DepSet::independent()),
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
        g.add_type(&f.terms, x, f.a, ds(&[1]));
        assert!(g.clash().is_none());
        g.add_type(&f.terms, x, not_a, ds(&[2, 4]));
        let clash = g.clash().expect("clash");
        assert_eq!(clash.kind, ClashKind::Atomic(f.a));
        assert_eq!(clash.ds, ds(&[1, 2, 4]));
        assert_eq!(clash.backjump_target(), 4);
        // Added in the other order, the positive concept is still the one reported.
        let mut g = Graph::new();
        let y = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        g.add_type(&f.terms, y, not_a, ds(&[1]));
        g.add_type(&f.terms, y, f.a, ds(&[2]));
        assert_eq!(g.clash().expect("clash").kind, ClashKind::Atomic(f.a));
    }

    #[test]
    fn bottom_clashes_with_top() {
        let f = fixture();
        let mut g = Graph::new();
        let x = g.add_individual(&f.terms, IndividualId(0), DepSet::independent());
        g.add_type(&f.terms, x, f.terms.bottom(), ds(&[5]));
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
        g.add_type(&f.terms, x, f.a, ds(&[1]));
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
        assert!(!g.add_type(&f.terms, n[0], f.a, DepSet::independent()));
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
            g.node(n[0]).differents().next().map(|(_, d)| d.clone()),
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
    #[should_panic(expected = "pruned")]
    fn adding_a_type_to_a_pruned_node_is_a_bug() {
        let f = fixture();
        let mut g = Graph::new();
        let x = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        g.prune(x, &ds(&[1]));
        g.add_type(&f.terms, x, f.a, DepSet::independent());
    }

    #[test]
    fn distinct_neighbours_for_min_and_max() {
        let f = fixture();
        let mut g = Graph::new();
        let x = g.add_fresh_individual(&f.terms, None, DepSet::independent());
        let ys: Vec<NodeId> = (0..3)
            .map(|i| {
                let y = g.add_fresh_individual(&f.terms, Some(x), DepSet::independent());
                g.add_type(&f.terms, y, f.a, ds(&[i + 1]));
                g.add_edge(&NoHierarchy, x, R, y, ds(&[i + 1]));
                y
            })
            .collect();
        let has =
            |g: &Graph, n, c| g.has_distinct_r_neighbors_for_min(&NoHierarchy, x, R, n, c, false);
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
        assert!(!g.has_distinct_r_neighbors_for_min(&NoHierarchy, x, R, 1, f.a, true));

        let ds3 = g.distinct_r_neighbors_for_max(&NoHierarchy, x, R, 3, f.a);
        assert_eq!(ds3, Some(ds(&[1, 2, 3])));
        assert_eq!(
            g.distinct_r_neighbors_for_max(&NoHierarchy, x, R, 4, f.a),
            None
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
    fn restore_matches_a_snapshot_after_random_mutations() {
        let mut terms = Terms::new();
        let classes: Vec<TermId> = (0..4).map(|i| terms.class(ClassId(i))).collect();
        let mut pool = classes.clone();
        for &c in &classes {
            pool.push(terms.not(c));
            pool.push(terms.some(R, c));
            pool.push(terms.all(S, c));
            pool.push(terms.max(1, R, c));
        }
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
                match rng.next(11) {
                    0 => {
                        let parent = if rng.next(4) == 0 { None } else { Some(n) };
                        g.add_fresh_individual(&terms, parent, d);
                    }
                    1 | 2 if live(n) => {
                        g.add_type(&terms, n, pool[rng.next(pool.len())], d);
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

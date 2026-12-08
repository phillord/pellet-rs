//! Unstable, not part of the public API: it may change in any release (see the crate docs).
//!
//! Classification and taxonomy (Pellet `taxonomy`).
//!
//! A [`Taxonomy`] is a DAG of equivalence classes of elements of type `T`
//! (class ids, or anything `Clone + Eq + Hash + Ord`). It is stored as an
//! arena of nodes addressed by [`NodeId`], so there are no reference cycles.
//! Unlike Java Pellet, top and bottom are always real, named nodes.
//!
//! Hidden nodes (Pellet's `hidden` flag) keep their links to their supers
//! and subs one-way: the neighbour does not link back, and queries do not
//! see or traverse them.
//!
//! Not ported: per-node data maps and depth statistics. `merge`, `removeCycles`,
//! `computeLCA` and the topological sort are in `merge.rs`, for the told taxonomy of [`cd`].

pub mod builder;
pub mod cd;
mod closure;
mod definition;
mod merge;
pub mod printer;
pub mod realise;

use std::collections::{BTreeSet, HashMap, HashSet};
use std::hash::Hash;

/// Index of a node in its [`Taxonomy`]. Only meaningful for that taxonomy.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct NodeId(usize);

/// Three-valued answer, for queries about elements that may be unknown.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bool {
    True,
    False,
    Unknown,
}

impl From<bool> for Bool {
    fn from(b: bool) -> Bool {
        if b {
            Bool::True
        } else {
            Bool::False
        }
    }
}

/// An equivalence class of elements with its direct sub and super nodes.
#[derive(Clone, Debug)]
pub struct Node<T> {
    /// Equivalent elements; the first is the node's name. Empty only for a
    /// node removed from the taxonomy.
    equivalents: Vec<T>,
    hidden: bool,
    isolated: bool,
    subs: BTreeSet<NodeId>,
    supers: BTreeSet<NodeId>,
}

impl<T> Node<T> {
    fn new(equivalents: Vec<T>, hidden: bool) -> Self {
        Node {
            equivalents,
            hidden,
            isolated: false,
            subs: BTreeSet::new(),
            supers: BTreeSet::new(),
        }
    }

    /// The representative element (first of the equivalents).
    pub fn name(&self) -> &T {
        &self.equivalents[0]
    }

    /// All elements of the node, the name included.
    pub fn equivalents(&self) -> &[T] {
        &self.equivalents
    }

    pub fn is_hidden(&self) -> bool {
        self.hidden
    }

    /// Whether this is the node of a class that no axiom mentions
    /// ([`Taxonomy::add_isolated_node`]).
    pub fn is_isolated(&self) -> bool {
        self.isolated
    }

    /// Direct sub nodes.
    pub fn subs(&self) -> &BTreeSet<NodeId> {
        &self.subs
    }

    /// Direct super nodes.
    pub fn supers(&self) -> &BTreeSet<NodeId> {
        &self.supers
    }
}

#[derive(Clone, Copy)]
enum Direction {
    Sub,
    Super,
}

#[derive(Clone, Debug)]
pub struct Taxonomy<T> {
    nodes: Vec<Node<T>>,
    index: HashMap<T, NodeId>,
}

const TOP: NodeId = NodeId(0);
const BOTTOM: NodeId = NodeId(1);

impl<T: Clone + Eq + Hash + Ord> Taxonomy<T> {
    /// An empty taxonomy: `top` directly above `bottom`.
    pub fn new(top: T, bottom: T) -> Self {
        assert!(top != bottom, "top and bottom must differ");
        let mut t = Taxonomy {
            nodes: vec![
                Node::new(vec![top.clone()], false),
                Node::new(vec![bottom.clone()], false),
            ],
            index: HashMap::from([(top, TOP), (bottom, BOTTOM)]),
        };
        t.add_sub(TOP, BOTTOM);
        t
    }

    pub fn top(&self) -> NodeId {
        TOP
    }

    pub fn bottom(&self) -> NodeId {
        BOTTOM
    }

    pub fn node(&self, id: NodeId) -> &Node<T> {
        &self.nodes[id.0]
    }

    /// The node holding `t`, if `t` is in the taxonomy.
    pub fn node_of(&self, t: &T) -> Option<NodeId> {
        self.index.get(t).copied()
    }

    pub fn contains(&self, t: &T) -> bool {
        self.index.contains_key(t)
    }

    /// All elements in the taxonomy, in no particular order.
    pub fn elements(&self) -> impl Iterator<Item = &T> {
        self.index.keys()
    }

    /// All live nodes.
    pub fn nodes(&self) -> impl Iterator<Item = NodeId> + '_ {
        (0..self.nodes.len())
            .map(NodeId)
            .filter(|&n| !self.node(n).equivalents.is_empty())
    }

    fn id_of(&self, t: &T) -> NodeId {
        self.node_of(t).expect("element not in taxonomy")
    }

    // Link primitives. As in Pellet, a hidden node does not register itself
    // with the neighbours it is linked to.

    fn add_sub(&mut self, parent: NodeId, child: NodeId) {
        if parent == child || self.nodes[parent.0].subs.contains(&child) {
            return;
        }
        self.nodes[parent.0].subs.insert(child);
        if !self.nodes[parent.0].hidden {
            self.nodes[child.0].supers.insert(parent);
        }
    }

    fn add_supers_to(&mut self, node: NodeId, sups: &BTreeSet<NodeId>) {
        self.nodes[node.0].supers.extend(sups);
        if !self.nodes[node.0].hidden {
            for s in sups {
                self.nodes[s.0].subs.insert(node);
            }
        }
    }

    fn remove_sub(&mut self, parent: NodeId, child: NodeId) {
        self.nodes[parent.0].subs.remove(&child);
        self.nodes[child.0].supers.remove(&parent);
    }

    fn disconnect(&mut self, node: NodeId) {
        let subs = std::mem::take(&mut self.nodes[node.0].subs);
        let supers = std::mem::take(&mut self.nodes[node.0].supers);
        for s in subs {
            self.nodes[s.0].supers.remove(&node);
        }
        for s in supers {
            self.nodes[s.0].subs.remove(&node);
        }
    }

    /// Drop the direct links made redundant by `node` (sup above sub).
    fn remove_multiple_paths(&mut self, node: NodeId) {
        if self.nodes[node.0].hidden {
            return;
        }
        let supers = self.nodes[node.0].supers.clone();
        let subs = self.nodes[node.0].subs.clone();
        for &sup in &supers {
            for &sub in &subs {
                self.remove_sub(sup, sub);
            }
        }
    }

    fn nodes_of(&self, ts: &[T]) -> BTreeSet<NodeId> {
        ts.iter().map(|t| self.id_of(t)).collect()
    }

    /// Add a node for `element`, a class that no axiom mentions, between top and
    /// bottom, and mark it as one ([`Node::is_isolated`]). It stays as it is added:
    /// nothing else is put above or below it.
    pub fn add_isolated_node(&mut self, element: T) -> NodeId {
        let top = self.nodes[TOP.0].name().clone();
        let bottom = self.nodes[BOTTOM.0].name().clone();
        let id = self.add_node(vec![element], &[top], &[bottom], false);
        self.nodes[id.0].isolated = true;
        id
    }

    /// Add a node for the non-empty set `equivalents` (the first becomes its
    /// name) between existing `sups` and `subs`; empty `sups` means directly
    /// under top, empty `subs` directly over bottom. Direct links between the
    /// new node's supers and subs are removed.
    ///
    /// # Panics
    /// If `equivalents` is empty or any element is not in the right state
    /// (new elements must be absent, `sups` and `subs` present).
    pub fn add_node(
        &mut self,
        equivalents: Vec<T>,
        sups: &[T],
        subs: &[T],
        hidden: bool,
    ) -> NodeId {
        assert!(!equivalents.is_empty(), "taxonomy nodes need an element");
        let sup_nodes = self.nodes_of(sups);
        let sub_nodes = self.nodes_of(subs);
        let id = NodeId(self.nodes.len());
        for t in &equivalents {
            assert!(
                self.index.insert(t.clone(), id).is_none(),
                "already present"
            );
        }
        self.nodes.push(Node::new(equivalents, hidden));

        let sup_nodes = if sup_nodes.is_empty() {
            BTreeSet::from([TOP])
        } else {
            sup_nodes
        };
        self.add_supers_to(id, &sup_nodes);
        if sub_nodes.is_empty() {
            self.add_sub(id, BOTTOM);
        } else {
            for s in sub_nodes {
                self.add_sub(id, s);
            }
        }
        self.remove_multiple_paths(id);
        id
    }

    /// Add a node holding just `t`, between top and bottom.
    pub fn add_leaf(&mut self, t: T) -> NodeId {
        self.add_node(vec![t], &[], &[], false)
    }

    /// Add `eq`, new to the taxonomy, as equivalent to `t`, which is in it.
    pub fn add_equivalent(&mut self, t: &T, eq: T) {
        let id = self.id_of(t);
        assert!(!self.contains(&eq), "element already in taxonomy");
        self.nodes[id.0].equivalents.push(eq.clone());
        self.index.insert(eq, id);
    }

    /// Make `sub` a direct sub of `sup`, dropping the implicit links to top
    /// and bottom that this makes redundant.
    ///
    /// # Panics
    /// If either is absent or they are equivalent.
    pub fn add_super(&mut self, sub: &T, sup: &T) {
        let (sub, sup) = (self.id_of(sub), self.id_of(sup));
        assert!(sub != sup, "equivalent elements cannot be sub and super");
        if self.nodes[sub.0].supers == BTreeSet::from([TOP]) {
            self.remove_sub(TOP, sub);
        }
        if self.nodes[sup.0].subs == BTreeSet::from([BOTTOM]) {
            self.remove_sub(sup, BOTTOM);
        }
        self.add_sub(sup, sub);
    }

    /// Remove `t`. Its node disappears if `t` was its only element, with its
    /// subs reattached to its supers.
    pub fn remove(&mut self, t: &T) {
        let id = self.index.remove(t).expect("element not in taxonomy");
        let node = &mut self.nodes[id.0];
        if node.equivalents.len() > 1 {
            node.equivalents.retain(|e| e != t);
            return;
        }
        assert!(id != TOP && id != BOTTOM, "cannot remove top or bottom");
        let subs = node.subs.clone();
        let supers = node.supers.clone();
        node.equivalents.clear();
        self.disconnect(id);
        for sup in supers {
            for &sub in &subs {
                self.add_sub(sup, sub);
            }
        }
    }

    /// Nodes strictly below (or above) `t`: its direct neighbours, or all
    /// descendants (ancestors) if `!direct`. Hidden nodes are skipped and not
    /// traversed. Each node appears once, in breadth-first order.
    fn reachable(&self, t: &T, direct: bool, dir: Direction) -> Vec<NodeId> {
        let Some(start) = self.node_of(t) else {
            return Vec::new();
        };
        let next = |n: NodeId| match dir {
            Direction::Sub => &self.node(n).subs,
            Direction::Super => &self.node(n).supers,
        };
        let mut seen: HashSet<NodeId> = HashSet::new();
        let mut out = Vec::new();
        let mut queue: Vec<NodeId> = next(start).iter().copied().collect();
        let mut i = 0;
        while i < queue.len() {
            let n = queue[i];
            i += 1;
            if self.node(n).hidden || !seen.insert(n) {
                continue;
            }
            out.push(n);
            if !direct {
                queue.extend(next(n));
            }
        }
        out
    }

    /// Sub nodes of `t`; `t`'s own node is not included.
    pub fn subs(&self, t: &T, direct: bool) -> Vec<NodeId> {
        self.reachable(t, direct, Direction::Sub)
    }

    /// Super nodes of `t`; `t`'s own node is not included.
    pub fn supers(&self, t: &T, direct: bool) -> Vec<NodeId> {
        self.reachable(t, direct, Direction::Super)
    }

    fn flatten(&self, nodes: Vec<NodeId>) -> BTreeSet<T> {
        nodes
            .into_iter()
            .flat_map(|n| self.node(n).equivalents.iter().cloned())
            .collect()
    }

    /// The union of the elements of [`subs`](Self::subs).
    pub fn flattened_subs(&self, t: &T, direct: bool) -> BTreeSet<T> {
        self.flatten(self.subs(t, direct))
    }

    /// The union of the elements of [`supers`](Self::supers).
    pub fn flattened_supers(&self, t: &T, direct: bool) -> BTreeSet<T> {
        self.flatten(self.supers(t, direct))
    }

    /// Elements equivalent to `t`, not including `t`; empty if `t` is absent.
    pub fn equivalents(&self, t: &T) -> BTreeSet<T> {
        self.node_of(t)
            .map(|n| {
                self.node(n)
                    .equivalents
                    .iter()
                    .filter(|e| *e != t)
                    .cloned()
                    .collect()
            })
            .unwrap_or_default()
    }

    /// Is `x` equivalent to `y`? `Unknown` if either is absent.
    pub fn is_equivalent(&self, x: &T, y: &T) -> Bool {
        match (self.node_of(x), self.node_of(y)) {
            (Some(a), Some(b)) => (a == b).into(),
            _ => Bool::Unknown,
        }
    }

    /// Is `x` subsumed by `y` (below or equivalent)? `Unknown` if either is
    /// absent, or both are hidden (hidden nodes are only reachable upwards).
    pub fn is_sub_node_of(&self, x: &T, y: &T) -> Bool {
        let (Some(a), Some(b)) = (self.node_of(x), self.node_of(y)) else {
            return Bool::Unknown;
        };
        if a == b {
            return Bool::True;
        }
        match (self.node(a).hidden, self.node(b).hidden) {
            (true, true) => Bool::Unknown,
            (true, false) => self.flattened_supers(x, false).contains(y).into(),
            (false, _) => self.flattened_subs(y, false).contains(x).into(),
        }
    }
}

#[cfg(test)]
mod tests;

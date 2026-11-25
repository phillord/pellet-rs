//! Taxonomy operations the told taxonomy needs: merging nodes, removing the cycles a new
//! super link makes, least common ancestors and a topological sort (Pellet `Taxonomy.merge`,
//! `mergeNodes`, `removeCycles`, `computeLCA` and `topologocialSort`).

use std::collections::{BTreeMap, BTreeSet};
use std::hash::Hash;

use super::{NodeId, Taxonomy, BOTTOM, TOP};

impl<T: Clone + Eq + Hash + Ord> Taxonomy<T> {
    /// Make the elements of `a` and `b` equivalent: one node holds both, and any cycle the
    /// merge made through its neighbours is merged too.
    pub fn merge(&mut self, a: NodeId, b: NodeId) {
        let node = self.merge_nodes(&[a, b]);
        self.remove_cycles(node);
    }

    /// Merge `list` into one node, which is top or bottom if either is in it, else the first.
    /// Returns the surviving node. The other nodes are left without elements.
    fn merge_nodes(&mut self, list: &[NodeId]) -> NodeId {
        assert!(list.len() > 1, "attempt to merge less than two nodes");
        let node = if list.contains(&TOP) {
            TOP
        } else if list.contains(&BOTTOM) {
            BOTTOM
        } else {
            list[0]
        };
        let mut merged = BTreeSet::from([node]);
        for &other in list {
            if !merged.insert(other) {
                continue;
            }
            for sub in self.nodes[other.0].subs.clone() {
                if sub != BOTTOM && !list.contains(&sub) {
                    if self.nodes[node.0].subs == BTreeSet::from([BOTTOM]) {
                        self.remove_sub(node, BOTTOM);
                    }
                    self.add_sub(node, sub);
                }
            }
            for sup in self.nodes[other.0].supers.clone() {
                if sup != TOP && !list.contains(&sup) {
                    if self.nodes[node.0].supers == BTreeSet::from([TOP]) {
                        self.remove_sub(TOP, node);
                    }
                    self.add_sub(sup, node);
                }
            }
            self.disconnect(other);
            for t in std::mem::take(&mut self.nodes[other.0].equivalents) {
                self.index.insert(t.clone(), node);
                self.nodes[node.0].equivalents.push(t);
            }
        }
        if node != TOP && self.nodes[node.0].supers.is_empty() {
            self.add_sub(TOP, node);
        }
        if node != BOTTOM && self.nodes[node.0].subs.is_empty() {
            self.add_sub(node, BOTTOM);
        }
        node
    }

    /// Merge every cycle through the super links of `node`, where a new super link has
    /// just been added.
    ///
    /// A depth first walk up the supers with the sub nodes leading to the current one as the
    /// path; reaching a node on the path merges the whole path. It is iterative: a told
    /// chain may be far deeper than the thread stack allows recursion.
    pub fn remove_cycles(&mut self, node: NodeId) {
        assert!(
            !self.nodes[node.0].equivalents.is_empty(),
            "node is not in the taxonomy"
        );
        let mut path: Vec<NodeId> = Vec::new();
        // each frame: a node on the path, its supers when it was reached, and how many were walked
        let mut frames: Vec<(Vec<NodeId>, usize)> = Vec::new();
        let mut next = Some(node);
        loop {
            if let Some(n) = next.take() {
                if path.contains(&n) {
                    self.merge_nodes(&path.clone());
                } else {
                    path.push(n);
                    frames.push((self.nodes[n.0].supers.iter().copied().collect(), 0));
                }
            }
            let Some((supers, walked)) = frames.last_mut() else {
                return;
            };
            match supers.get(*walked) {
                Some(&sup) => {
                    *walked += 1;
                    next = Some(sup);
                }
                None => {
                    frames.pop();
                    path.pop();
                }
            }
        }
    }

    /// The least common ancestors of `list`: the ancestors all of them share that have no
    /// descendant among the other shared ancestors. `None` for an empty list. (As in Pellet,
    /// an element that is an ancestor of the rest is not handled specially.)
    pub fn compute_lca(&self, list: &[T]) -> Option<Vec<T>> {
        let (first, rest) = list.split_first()?;
        let mut ancestors = self.flattened_supers(first, false);
        for t in rest {
            if ancestors.is_empty() {
                break;
            }
            let supers = self.flattened_supers(t, false);
            ancestors.retain(|a| supers.contains(a));
        }
        let mut redundant = BTreeSet::new();
        for a in &ancestors {
            redundant.extend(self.flattened_supers(a, false));
        }
        Some(ancestors.difference(&redundant).cloned().collect())
    }

    /// All elements, supers before subs (Kahn's algorithm from top; the equivalents of a node
    /// together), with nodes that become ready at the same time in the order of their names.
    pub fn topological_sort(&self) -> Vec<T> {
        let live: Vec<NodeId> = self.nodes().filter(|&n| !self.node(n).hidden).collect();
        let mut degree: BTreeMap<NodeId, usize> = live
            .iter()
            .map(|&n| (n, self.node(n).supers.len()))
            .collect();
        let mut pending: BTreeMap<&T, NodeId> = live
            .iter()
            .filter(|&&n| degree[&n] == 0)
            .map(|&n| (self.node(n).name(), n))
            .collect();
        let mut sorted = Vec::new();
        while let Some((_, node)) = pending.pop_first() {
            sorted.extend(self.node(node).equivalents.iter().cloned());
            for &sub in &self.node(node).subs {
                let d = degree.get_mut(&sub).expect("sub is a live node");
                *d -= 1;
                if *d == 0 {
                    pending.insert(self.node(sub).name(), sub);
                }
            }
        }
        sorted
    }
}

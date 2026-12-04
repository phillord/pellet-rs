//! The max branch (Pellet `MaxBranch`): too many `role`-neighbours with the filler, so merge
//! two of them. Each alternative is one pair; the dependency set of a merge is the branch, the
//! restriction, the edges to the two nodes, their fillers, and any earlier max branch over the
//! same restriction.

use super::Kind;
use crate::options::Ticker;
use crate::tableau::clash::{Clash, ClashKind};
use crate::tableau::completion::rule::max::MergePairs;
use crate::tableau::completion::strategy::Completion;
use crate::tableau::graph::NodeId;

impl Completion<'_> {
    /// Try the pairs of the max branch `index` from the current one: merge the pair, and if that
    /// clashes because of this branch, undo it and move on; a clash that does not depend on the
    /// branch ends the attempt as it is. When all pairs failed the clash is the combined one.
    pub(super) fn try_merges(&mut self, index: usize) {
        let branch = &self.branches()[index];
        let Kind::Max {
            node,
            role,
            n,
            filler,
            ..
        } = branch.kind
        else {
            unreachable!("not a max branch")
        };
        let number = branch.number;
        // Like Pellet the set grows over the alternatives, a little more than each needs.
        let mut ds = branch.term_ds.clone();
        let mut ticker = Ticker::default();
        while self.branches()[index].try_next < self.branches()[index].try_count() {
            let k = self.branches()[index].try_next;
            // One pair beyond this one, so that the branch knows whether it is the last. It
            // is listed now, while the graph is as the branch found it.
            if !self.list_merges(index, node, k + 2) {
                return;
            }
            // Semantic branching: the pairs that failed are different.
            for m in 0..k {
                if self.is_interrupted(node, &mut ticker) {
                    return;
                }
                let (source, target) = self.merge_pair(index, m);
                let (y, z) = (self.graph().same(source), self.graph().same(target));
                let failed = self.branches()[index].failed[m].clone();
                self.graph_mut().set_different(y, z, failed);
            }
            let (source, target) = self.merge_pair(index, k);
            let (y, z) = (self.graph().same(source), self.graph().same(target));
            ds = ds.with(number);
            // The merge also depends on the edges to the two nodes, on their having the filler,
            // and on the earlier max branches over this restriction.
            let (mut y_edge, mut z_edge) = (false, false);
            for e in self.graph().r_neighbor_edges(self.roles(), node, role) {
                let edge = self.graph().edge(e);
                let neighbor = edge.neighbor(node).expect("incident edge");
                if neighbor == y || neighbor == z {
                    let why = self.graph().neighbor_edge_why(self.roles(), node, e, role);
                    ds = ds.union(&edge.ds).union(&why);
                    y_edge |= neighbor == y;
                    z_edge |= neighbor == z;
                }
            }
            assert!(
                y_edge && z_edge,
                "a max branch merges two neighbours of its node"
            );
            for x in [y, z] {
                if let Some(d) = self.graph().node(x).depends(filler) {
                    ds = ds.union(d);
                }
            }
            for earlier in self.branches()[..index].iter().rev() {
                match earlier.kind {
                    Kind::Max {
                        node: other_node,
                        role: other_role,
                        filler: other_filler,
                        ..
                    } if (other_node, other_role, other_filler) == (node, role, filler) => {
                        ds = ds.with(earlier.number);
                    }
                    _ => break,
                }
            }
            self.merge_to(y, z, ds.clone());
            let Some(clash) = self.graph().clash() else {
                return;
            };
            let clash_ds = clash.ds.clone();
            // A merge can open branches of its own (a max or a choice at a node it moved edges
            // to); if the clash depends on one of them, backtracking retries that one first.
            if clash_ds.max() != number {
                return;
            }
            // This merge alone caused the clash.
            self.abandon_alternative(index, &clash_ds);
        }
        let combined = self.branches()[index].combined_clash.without(number);
        let clash = Clash::new(node, ClashKind::MaxCard { role, n }, combined);
        self.graph_mut().set_clash(clash);
    }

    /// [`MergePairs::list`] for the max branch `index` at `node`.
    fn list_merges(&mut self, index: usize, node: NodeId, count: usize) -> bool {
        let mut pairs = std::mem::take(self.merge_pairs(index));
        let going = pairs.list(self, node, count);
        *self.merge_pairs(index) = pairs;
        going
    }

    fn merge_pairs(&mut self, index: usize) -> &mut MergePairs {
        match &mut self.branch_mut(index).kind {
            Kind::Max { pairs, .. } => pairs,
            _ => unreachable!("not a max branch"),
        }
    }

    /// Alternative `m` of the max branch `index`.
    fn merge_pair(&self, index: usize, m: usize) -> (NodeId, NodeId) {
        match &self.branches()[index].kind {
            Kind::Max { pairs, .. } => pairs.listed()[m],
            _ => unreachable!("not a max branch"),
        }
    }
}

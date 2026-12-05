//! `MaxRule`: `max(n, r, C)` at a node with more than `n` `r`-neighbours with `C` merges some of
//! them, or clashes if they are all different.
//!
//! `max(1, r, C)` takes the direct route of Pellet's `applyFunctionalMaxRule` (merge them all,
//! no choice of pairs, so no branch); otherwise each excess neighbour is a branch over the
//! pairs that could be merged ([`Branch::max`]). Functional roles take the direct route too.
//! A nominal with two blockable predecessors over a functional role gets a fresh nominal
//! neighbour instead (Pellet's guess in `applyFunctionalMaxRule`).

use rustc_hash::FxHashSet as HashSet;

use crate::options::Ticker;
use crate::tableau::branch::Branch;
use crate::tableau::clash::{Clash, ClashKind};
use crate::tableau::completion::strategy::Completion;
use crate::tableau::depset::{DepSet, DepSetUnion};
use crate::tableau::graph::{EdgeId, Graph, NodeId};
use crate::tableau::label::Bucket;
use crate::terms::{RoleExpr, Term, TermId};

pub fn apply(c: &mut Completion<'_>, x: NodeId) {
    if !c.graph().node(x).can_apply(Bucket::Max) {
        return;
    }
    // Rules may add to the bucket, so it is re-read.
    let mut i = 0;
    while let Some(&mc) = c.graph().node(x).label().bucket(Bucket::Max).get(i) {
        i += 1;
        apply_one(c, x, mc);
        if c.is_closed() || !c.graph().node(x).is_live() {
            return;
        }
    }
    c.graph_mut().set_apply_next(x, Bucket::Max, i);
}

fn apply_one(c: &mut Completion<'_>, x: NodeId, mc: TermId) {
    let Term::Max(n, role, filler) = *c.terms().get(mc) else {
        unreachable!("the max bucket holds maximum restrictions")
    };
    let mut ds = c.graph().node(x).dependency(mc);
    if n == 1 {
        apply_functional(c, x, role, filler, ds);
        return;
    }
    while merge_excess(c, x, role, filler, n, &ds) {
        if c.is_closed() || !c.graph().node(x).is_live() {
            return;
        }
        // Later merges depend on the earlier one, the newest branch.
        ds = ds.with(c.branches().len() as u32);
    }
}

/// One step of the max rule for `max(k, role, filler)` at `x` (Pellet `applyMaxRule` with a
/// count): clash if `k` is 0 and there is a neighbour, otherwise open a branch over the pairs
/// that could be merged. True if the merge of one pair cannot be enough, so the rule must run
/// again.
fn merge_excess(
    c: &mut Completion<'_>,
    x: NodeId,
    role: RoleExpr,
    filler: TermId,
    k: u32,
    ds: &DepSet,
) -> bool {
    let edges: Vec<EdgeId> = c.graph().r_neighbor_edges(c.roles(), x, role).collect();
    let neighbors = c.graph().r_neighbors_with_type(c.roles(), x, role, filler);
    let found = neighbors.len();
    if k == 0 && found > 0 {
        let mut clash_ds = ds.clone();
        for &e in &edges {
            let edge = c.graph().edge(e);
            let neighbor = edge.neighbor(x).expect("incident edge");
            if let Some(type_ds) = c.graph().node(neighbor).depends(filler) {
                clash_ds = clash_ds
                    .union(&edge.ds)
                    .union(type_ds)
                    .union(&c.graph().neighbor_edge_why(c.roles(), x, e, role));
            }
        }
        let clash = Clash::new(x, ClashKind::MaxCard { role, n: 0 }, clash_ds);
        c.graph_mut().set_clash(clash);
        return false;
    }
    if found <= k as usize {
        return false;
    }
    let Some(candidates) = merge_candidates(c, x, &neighbors, k) else {
        return false;
    };
    let mut pairs = MergePairs::new(candidates);
    let Some(difference_ds) = pairs.difference_dependency(c, x) else {
        return false;
    };
    if !pairs.list(c, x, 1) {
        return false;
    }
    let ds = ds.union(&difference_ds);
    if pairs.listed().is_empty() {
        // All the neighbours are different: the restriction is violated. The clash depends on
        // all of them.
        let found =
            c.graph()
                .distinct_r_neighbors_for_max(c.roles(), x, role, k + 1, filler, c.control());
        let clash_ds = match found {
            Ok(Some(edges_ds)) => ds.union(&edges_ds),
            Ok(None) => ds,
            Err(why) => {
                c.interrupt(x, why);
                return false;
            }
        };
        let clash = Clash::new(x, ClashKind::MaxCard { role, n: k }, clash_ds);
        c.graph_mut().set_clash(clash);
        return false;
    }
    let opened =
        c.open_branch(|number, mark| Branch::max(number, mark, x, (role, k, filler), pairs, ds));
    // One merge removes one neighbour, which is all it takes if there was one too many.
    opened && found > k as usize + 1
}

/// `k + 1` of the `neighbors`, among which two must be the same in any model: the merge need
/// only be tried between them (Pellet tries every pair of all the neighbours, which is many
/// more alternatives when the neighbours are mostly different, as after a guess). A greedy
/// maximal set of pairwise different neighbours comes first, so that if there are `k + 1` such
/// the restriction is violated, and otherwise the rest of the set is the nodes that may merge
/// with them. `None` if the run is to stop.
fn merge_candidates(
    c: &mut Completion<'_>,
    node: NodeId,
    neighbors: &[NodeId],
    k: u32,
) -> Option<Vec<NodeId>> {
    let mut ticker = Ticker::default();
    let mut different: Vec<NodeId> = Vec::new();
    let mut rest: Vec<NodeId> = Vec::new();
    for &y in neighbors {
        if c.is_interrupted(node, &mut ticker) {
            return None;
        }
        let mut differences = c.graph().differences_of(y);
        if different.len() <= k as usize && different.iter().all(|&z| differences.is_different(z)) {
            different.push(y);
        } else {
            rest.push(y);
        }
    }
    let wanted = k as usize + 1;
    if different.len() >= wanted {
        different.truncate(wanted);
    } else {
        different.extend(rest.into_iter().take(wanted - different.len()));
    }
    Some(different)
}

/// The pairs of the candidates of a max branch at `node` that may be merged (Pellet
/// `findMergeNodes`), in the order they are tried. There are quadratically many, so they are
/// listed only as the branch gets to them. Listing needs the graph as it was when the branch
/// opened, except for differences between the pairs already listed.
#[derive(Clone, Debug, Default)]
pub struct MergePairs {
    candidates: Vec<NodeId>,
    /// The positions in `candidates` of the last two looked at.
    at: (usize, usize),
    /// (source, target): the source is merged into the target.
    listed: Vec<(NodeId, NodeId)>,
}

impl MergePairs {
    fn new(candidates: Vec<NodeId>) -> Self {
        MergePairs {
            candidates,
            ..Self::default()
        }
    }

    pub fn listed(&self) -> &[(NodeId, NodeId)] {
        &self.listed
    }

    /// The dependency set of the differences that rule out pairs, over all of them. `None` if
    /// the run is to stop, which is asked once for each candidate.
    fn difference_dependency(&self, c: &mut Completion<'_>, node: NodeId) -> Option<DepSet> {
        let mut union = DepSetUnion::default();
        let mut by_value = false;
        let mut ticker = Ticker::default();
        for (i, &y) in self.candidates.iter().enumerate() {
            if c.is_interrupted(node, &mut ticker) {
                return None;
            }
            let graph = c.graph();
            let mut differences = graph.differences_of(y);
            for &x in &self.candidates[i + 1..] {
                match differences.asserted(x) {
                    Some(difference) => union.add(difference),
                    None => by_value |= graph.values_differ(y, x),
                }
            }
        }
        if by_value {
            union.add(&DepSet::independent());
        }
        Some(union.finish())
    }

    /// List pairs until there are `count`, or no more. False if the run is to stop.
    pub fn list(&mut self, c: &mut Completion<'_>, node: NodeId, count: usize) -> bool {
        let mut ticker = Ticker::default();
        while self.listed.len() < count {
            let Some((y, x)) = self.next_two() else {
                break;
            };
            if c.is_interrupted(node, &mut ticker) {
                return false;
            }
            if !c.graph().is_different(y, x) {
                self.listed.push(merge_direction(c.graph(), node, y, x));
            }
        }
        true
    }

    /// The next two candidates: the first with each later one, then the second, and so on.
    fn next_two(&mut self) -> Option<(NodeId, NodeId)> {
        let (mut i, mut j) = self.at;
        j += 1;
        if j >= self.candidates.len() {
            i += 1;
            j = i + 1;
        }
        let two = (*self.candidates.get(i)?, *self.candidates.get(j)?);
        self.at = (i, j);
        Some(two)
    }
}

/// `y` and `x`, in this order among the candidates, as (source, target): the source is merged
/// into the target, which is a nominal of lower level, a nominal, the one to keep of an
/// ancestor and its descendant or of the parent of `node` and another, else the earlier one.
fn merge_direction(graph: &Graph, node: NodeId, y: NodeId, x: NodeId) -> (NodeId, NodeId) {
    if graph.node(x).nominal_level() < graph.node(y).nominal_level() {
        (y, x)
    } else if graph.node(y).is_nominal() || is_kept(graph, node, y, x) {
        (x, y)
    } else {
        (y, x)
    }
}

/// Whether the blockable `a`, rather than `b`, is the one to keep when the two neighbours of
/// `node` are merged: it is above `b` in the tree, whose pruning would else take `a` with it,
/// or it is the parent of `node` and `b` is not above it. The parent of `node` need not be the
/// higher one: `node` can have an edge to its grandparent (Pellet takes whichever has an edge
/// from `node`'s side, and can prune the target of a merge).
fn is_kept(graph: &Graph, node: NodeId, a: NodeId, b: NodeId) -> bool {
    graph.is_ancestor(a, b) || (graph.node(node).parent() == Some(a) && !graph.is_ancestor(b, a))
}

/// `max(1, role, filler)` (Pellet `applyFunctionalMaxRule`): over each of the most general
/// functional roles above `role` (or `role` itself if it is not functional) merge all the
/// neighbours with `filler` into the first, which is exchanged for a nominal or the parent of
/// `x` when one comes along. Two different ones are a clash.
pub fn apply_functional(
    c: &mut Completion<'_>,
    x: NodeId,
    role: RoleExpr,
    filler: TermId,
    mut ds: DepSet,
) {
    let supers = match c.roles().functional_supers(role) {
        [] => vec![role],
        supers => supers.to_vec(),
    };
    for r in supers {
        // The neighbours over `r` are those over its sub-roles, and `r` is functional.
        ds = ds
            .union(&c.roles().why_sub(role, r))
            .union(&c.roles().why_functional(r));
        merge_neighbors(c, x, r, filler, &mut ds);
        if c.is_closed() || !c.graph().node(x).is_live() {
            return;
        }
    }
}

fn merge_neighbors(
    c: &mut Completion<'_>,
    x: NodeId,
    role: RoleExpr,
    filler: TermId,
    ds: &mut DepSet,
) {
    let edges: Vec<EdgeId> = c.graph().r_neighbor_edges(c.roles(), x, role).collect();
    if edges.len() <= 1 {
        return;
    }
    let neighbors: HashSet<NodeId> = c
        .graph()
        .r_neighbors_with_type(c.roles(), x, role, filler)
        .into_iter()
        .collect();
    if neighbors.len() <= 1 {
        return;
    }
    let mut candidates = edges.iter().filter_map(|&e| {
        let y = c.graph().edge(e).neighbor(x).expect("incident edge");
        (!c.graph().node(y).is_pruned() && neighbors.contains(&y)).then_some((e, y))
    });
    // The head, and the dependency of its edge and filler; it is one of the neighbours.
    let Some((first_edge, mut head)) = candidates.next() else {
        return;
    };
    let rest: Vec<_> = candidates.collect();
    *ds = ds.union(&edge_and_filler_ds(c, x, role, first_edge, head, filler));
    for (e, next) in rest {
        // Both may have been merged away since the candidates were found.
        if c.graph().node(next).is_pruned() || c.graph().is_same(head, next) {
            continue;
        }
        *ds = ds.union(&edge_and_filler_ds(c, x, role, e, next, filler));
        if let Some(difference) = c.graph().difference_dependency(next, head) {
            *ds = ds
                .union(&difference)
                .union(&filler_ds(c, head, filler))
                .union(&filler_ds(c, next, filler));
            let kind = if c.roles().is_functional(role) {
                ClashKind::FuncMaxCard(role)
            } else {
                ClashKind::MaxCard { role, n: 1 }
            };
            c.graph_mut().set_clash(Clash::new(x, kind, ds.clone()));
            return;
        }
        let graph = c.graph();
        // A nominal with two blockable predecessors over a functional role: one of them may be
        // a nominal the guess rule would not find, so give the nominal a fresh neighbour for
        // them to be merged into.
        if graph.node(x).is_nominal()
            && c.may_make_nominal(x)
            && graph.node(head).is_blockable()
            && graph.node(next).is_blockable()
            && graph.has_successor(head, x)
            && graph.has_successor(next, x)
        {
            let fresh = c.add_fresh_nominal(x, ds.clone());
            c.add_edge(x, role, fresh, ds.clone());
            return;
        }
        let (mut source, mut target) = (next, head);
        if graph.node(next).nominal_level() < graph.node(head).nominal_level()
            || (!graph.node(head).is_nominal() && is_kept(graph, x, next, head))
        {
            (source, target) = (head, next);
        }
        c.merge_to(source, target, ds.clone());
        // The merge can merge `x` itself away.
        if c.is_closed() || !c.graph().node(x).is_live() {
            return;
        }
        head = target;
        if c.graph().node(head).is_pruned() {
            *ds = ds.union(&c.graph().merge_dependency(head, true));
            head = c.graph().same(head);
        }
    }
}

fn filler_ds(c: &Completion<'_>, node: NodeId, filler: TermId) -> DepSet {
    c.graph()
        .node(node)
        .depends(filler)
        .cloned()
        .unwrap_or_default()
}

/// What the `role`-neighbour `node` of `x` over edge `e` depends on: the edge, the role axioms
/// that put the edge under `role`, and the filler.
fn edge_and_filler_ds(
    c: &Completion<'_>,
    x: NodeId,
    role: RoleExpr,
    e: EdgeId,
    node: NodeId,
    filler: TermId,
) -> DepSet {
    c.graph()
        .edge(e)
        .ds
        .union(&c.graph().neighbor_edge_why(c.roles(), x, e, role))
        .union(&filler_ds(c, node, filler))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::terms::Terms;

    #[test]
    fn an_ancestor_is_kept_even_when_its_descendant_is_the_parent() {
        let terms = Terms::new();
        let mut graph = Graph::new();
        let top = graph.add_fresh_individual(&terms, None, DepSet::independent());
        let mut below =
            |parent| graph.add_fresh_individual(&terms, Some(parent), DepSet::independent());
        let grandparent = below(top);
        let parent = below(grandparent);
        let node = below(parent);
        // `node` has the two as neighbours, whichever comes first.
        for (a, b) in [(parent, grandparent), (grandparent, parent)] {
            assert_eq!(
                merge_direction(&graph, node, a, b),
                (parent, grandparent),
                "(source, target)"
            );
        }
    }

    #[test]
    fn the_pairs_of_the_candidates_come_in_order() {
        for len in 0..5 {
            let candidates: Vec<NodeId> = (0..len).map(NodeId).collect();
            let mut expected = Vec::new();
            for (i, &y) in candidates.iter().enumerate() {
                expected.extend(candidates[i + 1..].iter().map(|&x| (y, x)));
            }
            let mut pairs = MergePairs::new(candidates);
            let found: Vec<_> = std::iter::from_fn(|| pairs.next_two()).collect();
            assert_eq!(found, expected, "{len} candidates");
            assert_eq!(pairs.next_two(), None, "stays at the end");
        }
    }
}

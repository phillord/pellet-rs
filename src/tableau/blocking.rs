//! Blocking (Pellet `tableau/blocking`): what keeps the tableau finite on a cyclic TBox.
//!
//! Only subset blocking exists so far, which is what Pellet uses without inverse roles
//! (`BlockingFactory`), with anywhere blocking. Equality and double blocking, and the
//! strategy choice, come with inverse roles and cardinalities (TASK-121).
//!
//! Blocking is dynamic, as in Pellet. [`is_blocked`] recomputes the answer from the graph and is
//! what a rule uses to look at a neighbour. [`update`] is what the sweep calls on each node: it
//! recomputes in both directions (Pellet only ever sets the flag, and relies on restore to clear
//! it) and records the answer in the node's `blocked` flag, which is on the undo trail, so a
//! restore brings back the flag of the restored state and the next sweep re-evaluates it. Other
//! nodes' flags matter in one place, as in Pellet: a node whose flag is set cannot be a blocker
//! found by the downward search.

use crate::tableau::graph::{Graph, NodeId};

/// Whether `x` is blocked (Pellet `Blocking.isBlocked`): a root never is, a node whose parent is
/// blocked is (indirectly), and otherwise `x` is directly blocked by a non-root ancestor, or
/// any other unblocked non-root node outside its parent's subtree, whose label contains all of
/// `x`'s concepts. The child of a root is never blocked, since a root
/// cannot be a blocker.
pub fn is_blocked(graph: &Graph, x: NodeId) -> bool {
    blocked_given(graph, x, |p| is_blocked(graph, p))
}

/// [`is_blocked`] with the answer for the parent supplied.
fn blocked_given(graph: &Graph, x: NodeId, parent_blocked: impl FnOnce(NodeId) -> bool) -> bool {
    let node = graph.node(x);
    if node.is_root() {
        return false;
    }
    node.parent()
        .is_some_and(|p| parent_blocked(p) || directly_blocked(graph, x, p))
}

fn directly_blocked(graph: &Graph, x: NodeId, parent: NodeId) -> bool {
    if graph.node(parent).is_root() {
        return false;
    }
    let mut blocker = Some(parent);
    let mut top = parent;
    while let Some(b) = blocker.filter(|&b| !graph.node(b).is_root()) {
        if subset(graph, x, b) {
            return true;
        }
        top = b;
        blocker = graph.node(b).parent();
    }
    // Pellet's `USE_ANYWHERE_BLOCKING` (on by default): any other live, unblocked, non-root
    // node of the tree can block, not only an ancestor. `blocker` is now the root above `top`.
    let root = blocker.unwrap_or(top);
    blocked_by_descendant(graph, x, parent, root)
}

/// Search below `blocker` for a node whose label contains `x`'s (Pellet
/// `isDirectlyBlockedByDescendant`). The subtree of `x`'s parent is not searched.
fn blocked_by_descendant(graph: &Graph, x: NodeId, parent: NodeId, blocker: NodeId) -> bool {
    if blocker == parent {
        return false;
    }
    if !graph.node(blocker).is_root() && subset(graph, x, blocker) {
        return true;
    }
    graph.node(blocker).out_edges().iter().any(|&e| {
        let child = graph.edge(e).to;
        let n = graph.node(child);
        n.is_individual()
            && !n.is_root()
            && !n.is_pruned()
            && !n.is_merged()
            && !n.is_blocked()
            && child != blocker
            && blocked_by_descendant(graph, x, parent, child)
    })
}

/// Whether every concept of `x` is also at `blocker` (Pellet `Block1`).
fn subset(graph: &Graph, x: NodeId, blocker: NodeId) -> bool {
    let (blocked, candidate) = (graph.node(x).label(), graph.node(blocker).label());
    blocked.len() <= candidate.len() && blocked.types().all(|c| candidate.contains(c))
}

/// Recompute and record whether `x` is blocked, returning the answer. The recorded flag of the
/// parent stands for its answer (the sweep updates a parent before its children, so it is
/// current), which saves the search for a blocker at every ancestor.
pub fn update(graph: &mut Graph, x: NodeId) -> bool {
    let blocked = blocked_given(graph, x, |p| graph.node(p).is_blocked());
    graph.set_blocked(x, blocked);
    blocked
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tableau::depset::DepSet;
    use crate::tableau::graph::{NoHierarchy, Restore};
    use crate::terms::{ClassId, RoleExpr, RoleId, Terms};

    /// root -> a -> b -> c, with labels set per test.
    fn chain(terms: &mut Terms, labels: &[&[u32]]) -> (Graph, Vec<NodeId>) {
        let mut g = Graph::new();
        let mut nodes = Vec::new();
        let mut parent = None;
        for label in labels {
            let n = g.add_fresh_individual(terms, parent, DepSet::independent());
            for &c in *label {
                let t = terms.class(ClassId(c));
                g.add_type(terms, n, t, DepSet::independent());
            }
            nodes.push(n);
            parent = Some(n);
        }
        (g, nodes)
    }

    #[test]
    fn subset_of_a_non_root_ancestor_blocks() {
        let mut t = Terms::new();
        // root, a{1,2}, b{1}, c{1}: b is blocked by a, c is blocked indirectly through b.
        let (g, n) = chain(&mut t, &[&[1, 2, 3], &[1, 2], &[1], &[1]]);
        assert!(!is_blocked(&g, n[0]), "a root is never blocked");
        assert!(
            !is_blocked(&g, n[1]),
            "the child of a root has no possible blocker"
        );
        assert!(is_blocked(&g, n[2]));
        assert!(is_blocked(&g, n[3]));
    }

    #[test]
    fn a_bigger_label_is_not_blocked() {
        let mut t = Terms::new();
        let (g, n) = chain(&mut t, &[&[], &[1], &[1, 2]]);
        assert!(!is_blocked(&g, n[2]));
    }

    #[test]
    fn a_non_ancestor_can_block() {
        let mut t = Terms::new();
        let mut g = Graph::new();
        let root = g.add_fresh_individual(&t, None, DepSet::independent());
        let child = |g: &mut Graph, t: &mut Terms, parent, label: &[u32]| {
            let n = g.add_fresh_individual(t, Some(parent), DepSet::independent());
            let r = RoleExpr::Named(RoleId(0));
            g.add_edge(&NoHierarchy, parent, r, n, DepSet::independent());
            for &c in label {
                let c = t.class(ClassId(c));
                g.add_type(t, n, c, DepSet::independent());
            }
            n
        };
        // root -> a{1,2} (a sibling subtree) and root -> b -> c{1}: c is blocked by a, which is
        // not its ancestor; d{1,2,3} under b has no blocker.
        child(&mut g, &mut t, root, &[1, 2]);
        let b = child(&mut g, &mut t, root, &[3]);
        let c = child(&mut g, &mut t, b, &[1]);
        assert!(
            is_blocked(&g, c),
            "a blocks c although it is not an ancestor"
        );
        let d = child(&mut g, &mut t, b, &[1, 2, 3]);
        assert!(!is_blocked(&g, d), "no other node has all of d's concepts");
    }

    #[test]
    fn update_follows_the_label_and_restore_brings_back_the_flag() {
        let mut t = Terms::new();
        let (mut g, n) = chain(&mut t, &[&[], &[1, 2], &[1], &[1, 2, 3]]);
        assert!(update(&mut g, n[2]), "blocked by n1");
        assert!(
            update(&mut g, n[3]),
            "blocked through its blocked parent's flag"
        );
        let mark = g.mark();
        let c3 = t.class(ClassId(3));
        g.add_type(&t, n[2], c3, DepSet::independent());
        assert!(
            !update(&mut g, n[2]),
            "a concept the blocker lacks unblocks it"
        );
        assert!(!update(&mut g, n[3]), "and its child with it");
        g.restore(mark);
        assert!(g.node(n[2]).is_blocked() && g.node(n[3]).is_blocked());
        assert!(update(&mut g, n[2]));
    }
}

//! Blocking (Pellet `tableau/blocking`): what keeps the tableau finite on a cyclic TBox.
//!
//! Only subset blocking exists so far, which is what Pellet uses without inverse roles
//! (`BlockingFactory`), with anywhere blocking. Equality and double blocking come with inverse
//! roles and cardinalities (TASK-17). Blocking is dynamic here: [`is_blocked`] is recomputed whenever a rule looks at a
//! node, and the graph's `blocked` flag is a record of the last answer.

use crate::tableau::graph::{Graph, NodeId};

/// Whether `x` is blocked (Pellet `Blocking.isBlocked`): a root never is, a node whose parent is
/// blocked is (indirectly), and otherwise `x` is directly blocked by a non-root ancestor, or
/// any other unblocked non-root node outside its parent's subtree, whose label contains all of
/// `x`'s concepts. The child of a root is never blocked, since a root
/// cannot be a blocker.
pub fn is_blocked(graph: &Graph, x: NodeId) -> bool {
    let node = graph.node(x);
    if node.is_root() {
        return false;
    }
    let Some(parent) = node.parent() else {
        return false;
    };
    is_blocked(graph, parent) || directly_blocked(graph, x, parent)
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
    let candidate = graph.node(blocker);
    graph.node(x).label().types().all(|c| candidate.has_type(c))
}

/// Recompute and record whether `x` is blocked, returning the answer.
pub fn update(graph: &mut Graph, x: NodeId) -> bool {
    let blocked = is_blocked(graph, x);
    graph.set_blocked(x, blocked);
    blocked
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tableau::depset::DepSet;
    use crate::tableau::graph::NoHierarchy;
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
}

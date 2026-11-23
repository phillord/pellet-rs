//! Blocking (Pellet `tableau/blocking`): what keeps the tableau finite on a cyclic TBox.
//!
//! Subset blocking is what Pellet uses without inverse roles, equality blocking (Block1 and
//! Block2) with them, both with anywhere blocking. Optimised double blocking, for inverse roles
//! with functionality or cardinalities, comes with those (TASK-121).
//!
//! Blocking is dynamic, as in Pellet. [`Blocking::is_blocked`] recomputes the answer from the graph and is
//! what a rule uses to look at a neighbour. [`Blocking::update`] is what the sweep calls on each node: it
//! recomputes in both directions (Pellet only ever sets the flag, and relies on restore to clear
//! it) and records the answer in the node's `blocked` flag, which is on the undo trail, so a
//! restore brings back the flag of the restored state and the next sweep re-evaluates it. Other
//! nodes' flags matter in one place, as in Pellet: a node whose flag is set cannot be a blocker
//! found by the downward search.

use crate::kb::rbox::RoleBox;
use crate::tableau::graph::{Graph, NodeId};
use crate::tableau::label::Bucket;
use crate::terms::{RoleExpr, Term, Terms};

/// Which condition lets a node block another (Pellet `BlockingFactory`).
#[derive(Clone, Copy)]
pub enum Blocking<'a> {
    /// Block1 only: every concept of the blocked node is at the blocker.
    Subset,
    /// Block1 and Block2, needed once inverse roles can send a universal restriction back up.
    Equality {
        terms: &'a Terms,
        roles: &'a RoleBox,
    },
}

/// The blocked node, its parent and the roles of the edges from the parent (Pellet
/// `BlockingContext`, with the blocker passed separately).
struct Blocked {
    node: NodeId,
    parent: NodeId,
    /// The roles from the parent to `node`, with their super-roles (`getIncomingRoles`).
    incoming: Vec<RoleExpr>,
}

impl<'a> Blocking<'a> {
    /// The blocking for a KB (Pellet `BlockingFactory.createBlocking`): equality blocking once
    /// inverse roles occur, subset blocking otherwise. Inverse roles with functionality or
    /// cardinalities call for optimised double blocking, which does not exist yet (TASK-121).
    pub fn choose(terms: &'a Terms, roles: &'a RoleBox) -> Self {
        if roles.has_inverse_roles() || terms.has_inverse_roles() {
            Blocking::Equality { terms, roles }
        } else {
            Blocking::Subset
        }
    }

    /// Whether `x` is blocked (Pellet `Blocking.isBlocked`): a root never is, a node whose
    /// parent is blocked is (indirectly), and otherwise `x` is directly blocked by a non-root
    /// ancestor, or any other unblocked non-root node outside its parent's subtree, that meets
    /// the blocking condition. The child of a root is never blocked, since a root cannot be a
    /// blocker.
    pub fn is_blocked(&self, graph: &Graph, x: NodeId) -> bool {
        self.blocked_given(graph, x, |p| self.is_blocked(graph, p))
    }

    /// Recompute and record whether `x` is blocked, returning the answer. The recorded flag of
    /// the parent stands for its answer (the sweep updates a parent before its children, so it
    /// is current), which saves the search for a blocker at every ancestor.
    pub fn update(&self, graph: &mut Graph, x: NodeId) -> bool {
        let blocked = self.blocked_given(graph, x, |p| graph.node(p).is_blocked());
        graph.set_blocked(x, blocked);
        blocked
    }

    /// [`Blocking::is_blocked`] with the answer for the parent supplied.
    fn blocked_given(
        &self,
        graph: &Graph,
        x: NodeId,
        parent_blocked: impl FnOnce(NodeId) -> bool,
    ) -> bool {
        let node = graph.node(x);
        if node.is_root() {
            return false;
        }
        node.parent()
            .is_some_and(|p| parent_blocked(p) || self.directly_blocked(graph, x, p))
    }

    fn directly_blocked(&self, graph: &Graph, x: NodeId, parent: NodeId) -> bool {
        if graph.node(parent).is_root() {
            return false;
        }
        let blocked = Blocked {
            node: x,
            parent,
            incoming: self.incoming_roles(graph, x, parent),
        };
        let mut blocker = Some(parent);
        let mut top = parent;
        while let Some(b) = blocker.filter(|&b| !graph.node(b).is_root()) {
            if self.blocks(graph, &blocked, b) {
                return true;
            }
            top = b;
            blocker = graph.node(b).parent();
        }
        // Pellet's `USE_ANYWHERE_BLOCKING` (on by default): any other live, unblocked, non-root
        // node of the tree can block, not only an ancestor. `blocker` is now the root above
        // `top`.
        let root = blocker.unwrap_or(top);
        self.blocked_by_descendant(graph, &blocked, root)
    }

    /// Search below `blocker` for a node that blocks (Pellet `isDirectlyBlockedByDescendant`).
    /// The subtree of the blocked node's parent is not searched.
    fn blocked_by_descendant(&self, graph: &Graph, blocked: &Blocked, blocker: NodeId) -> bool {
        if blocker == blocked.parent {
            return false;
        }
        if !graph.node(blocker).is_root() && self.blocks(graph, blocked, blocker) {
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
                && self.blocked_by_descendant(graph, blocked, child)
        })
    }

    /// Whether `blocker` may block `blocked`.
    fn blocks(&self, graph: &Graph, blocked: &Blocked, blocker: NodeId) -> bool {
        subset(graph, blocked.node, blocker)
            && match self {
                Blocking::Subset => true,
                Blocking::Equality { terms, roles } => {
                    block2(graph, terms, roles, blocked, blocker)
                }
            }
    }

    /// The roles of the edges from `parent` to `x` and their super-roles; empty unless the
    /// condition looks at them.
    fn incoming_roles(&self, graph: &Graph, x: NodeId, parent: NodeId) -> Vec<RoleExpr> {
        let Blocking::Equality { roles, .. } = self else {
            return Vec::new();
        };
        let mut incoming = Vec::new();
        for &e in graph.node(x).in_edges() {
            let edge = graph.edge(e);
            if edge.from == parent {
                for &r in roles.super_roles(edge.role) {
                    if !incoming.contains(&r) {
                        incoming.push(r);
                    }
                }
            }
        }
        incoming
    }
}

/// Whether every concept of `x` is also at `blocker` (Pellet `Block1`).
fn subset(graph: &Graph, x: NodeId, blocker: NodeId) -> bool {
    let (blocked, candidate) = (graph.node(x).label(), graph.node(blocker).label());
    blocked.len() <= candidate.len() && blocked.types().all(|c| candidate.contains(c))
}

/// Pellet `Block2`: a universal restriction at the blocker that the blocked node would send back
/// up to its parent must already hold there. For `all(s, C)` that is `C` when the blocked node
/// is an `s-` successor of its parent, and, for a transitive `t` below `s` when it is a `t-`
/// successor, `all(t, C)`.
///
/// Not Pellet's `isBlockedByChain`, which reads the other way round: it refuses to block a `t-`
/// successor at all, and otherwise asks the parent for `all(t, C)` whatever the edge, which
/// demands more than the unravelling needs and lets a chain of inverse successors grow without
/// end (random ontology 032 in the TASK-18 cross-check: Pellet itself times out on eight of the
/// same kind). Here a node is blocked exactly when the copy of the blocker would be consistent
/// with the parent.
fn block2(
    graph: &Graph,
    terms: &Terms,
    roles: &RoleBox,
    blocked: &Blocked,
    blocker: NodeId,
) -> bool {
    let parent = graph.node(blocked.parent);
    graph
        .node(blocker)
        .label()
        .bucket(Bucket::All)
        .iter()
        .all(|&av| {
            let Term::All(s, c) = *terms.get(av) else {
                unreachable!("the all bucket holds universal restrictions")
            };
            (!blocked.incoming.contains(&s.inverse()) || parent.has_type(c))
                && roles.transitive_sub_roles(s).all(|t| {
                    !blocked.incoming.contains(&t.inverse())
                        || terms.find_all(t, c).is_some_and(|all| parent.has_type(all))
                })
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kb::rbox::{RoleAxiom, RoleAxioms};
    use crate::tableau::depset::DepSet;
    use crate::tableau::graph::{NoHierarchy, Restore};
    use crate::terms::{ClassId, RoleExpr, RoleId, TermId, Terms};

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
        assert!(
            !Blocking::Subset.is_blocked(&g, n[0]),
            "a root is never blocked"
        );
        assert!(
            !Blocking::Subset.is_blocked(&g, n[1]),
            "the child of a root has no possible blocker"
        );
        assert!(Blocking::Subset.is_blocked(&g, n[2]));
        assert!(Blocking::Subset.is_blocked(&g, n[3]));
    }

    #[test]
    fn a_bigger_label_is_not_blocked() {
        let mut t = Terms::new();
        let (g, n) = chain(&mut t, &[&[], &[1], &[1, 2]]);
        assert!(!Blocking::Subset.is_blocked(&g, n[2]));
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
            Blocking::Subset.is_blocked(&g, c),
            "a blocks c although it is not an ancestor"
        );
        let d = child(&mut g, &mut t, b, &[1, 2, 3]);
        assert!(
            !Blocking::Subset.is_blocked(&g, d),
            "no other node has all of d's concepts"
        );
    }

    #[test]
    fn update_follows_the_label_and_restore_brings_back_the_flag() {
        let mut t = Terms::new();
        let (mut g, n) = chain(&mut t, &[&[], &[1, 2], &[1], &[1, 2, 3]]);
        assert!(Blocking::Subset.update(&mut g, n[2]), "blocked by n1");
        assert!(
            Blocking::Subset.update(&mut g, n[3]),
            "blocked through its blocked parent's flag"
        );
        let mark = g.mark();
        let c3 = t.class(ClassId(3));
        g.add_type(&t, n[2], c3, DepSet::independent());
        assert!(
            !Blocking::Subset.update(&mut g, n[2]),
            "a concept the blocker lacks unblocks it"
        );
        assert!(
            !Blocking::Subset.update(&mut g, n[3]),
            "and its child with it"
        );
        g.restore(mark);
        assert!(g.node(n[2]).is_blocked() && g.node(n[3]).is_blocked());
        assert!(Blocking::Subset.update(&mut g, n[2]));
    }

    /// root -> a -> b -> c with `a` blocking `c` by subset; `a` holds `all(r, C)` and the edge
    /// into `c` is `edge`. `parent` picks the concepts of `b`, given `C` and `all(r, C)`; `b`
    /// has one `a` lacks, so nothing blocks it and `c` is not blocked through it.
    fn equality_fixture(
        transitive: bool,
        edge: RoleExpr,
        parent: impl Fn(TermId, TermId) -> Vec<TermId>,
    ) -> (Terms, RoleBox, Graph, NodeId) {
        let mut t = Terms::new();
        let (c, x, y) = (
            t.class(ClassId(1)),
            t.class(ClassId(2)),
            t.class(ClassId(3)),
        );
        let r = RoleExpr::Named(RoleId(0));
        let all_r_c = t.all(r, c);
        let t_ref = &t;
        let mut g = Graph::new();
        let node = |g: &mut Graph, parent: Option<NodeId>, label: &[TermId]| {
            let n = g.add_fresh_individual(t_ref, parent, DepSet::independent());
            for &l in label {
                g.add_type(t_ref, n, l, DepSet::independent());
            }
            n
        };
        let root = node(&mut g, None, &[]);
        let a = node(&mut g, Some(root), &[x, all_r_c]);
        let b = node(&mut g, Some(a), &[&[y][..], &parent(c, all_r_c)].concat());
        let cc = node(&mut g, Some(b), &[x]);
        g.add_edge(&NoHierarchy, b, edge, cc, DepSet::independent());
        let mut axioms = RoleAxioms::default();
        if transitive {
            axioms.add(RoleAxiom::Transitive(r));
        }
        let roles = RoleBox::prepare(&axioms, 1);
        (t, roles, g, cc)
    }

    #[test]
    fn equality_blocking_asks_the_parent_for_what_the_blocker_sends_back() {
        let r = RoleExpr::Named(RoleId(0));
        // c is an r- successor of b, so `all(r, C)` at the blocker would put C on b; if r is
        // transitive, `all(r, C)` as well.
        #[allow(clippy::type_complexity)]
        let cases: [(bool, RoleExpr, fn(TermId, TermId) -> Vec<TermId>, bool); 6] = [
            (false, r.inverse(), |_, _| vec![], false),
            (false, r.inverse(), |c, _| vec![c], true),
            (false, r, |_, _| vec![], true),
            (true, r.inverse(), |c, _| vec![c], false),
            (true, r.inverse(), |c, all| vec![c, all], true),
            (true, r, |_, _| vec![], true),
        ];
        for (transitive, edge, parent, blocked) in cases {
            let (t, roles, g, c) = equality_fixture(transitive, edge, parent);
            let equality = Blocking::Equality {
                terms: &t,
                roles: &roles,
            };
            assert!(Blocking::Subset.is_blocked(&g, c), "subset blocking blocks");
            assert_eq!(equality.is_blocked(&g, c), blocked, "{transitive} {edge:?}");
        }
    }
}

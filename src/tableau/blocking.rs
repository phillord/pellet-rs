//! Blocking (Pellet `tableau/blocking`): what keeps the tableau finite on a cyclic TBox.
//!
//! Subset blocking is what Pellet uses without inverse roles, equality blocking (Block1 and
//! Block2) with them, optimised double blocking (Block1 to Block5) for inverse roles with number
//! restrictions or functional roles, all with anywhere blocking. Unlike Pellet, Block3 to Block5 are asked of every
//! blocked node, not only of an inverse successor: a blocker with `max(0, p-)` must not block a
//! `p`-successor, which is a forward edge (see `Blocking::Double`).
//!
//! Blocking is dynamic, as in Pellet. [`Blocking::is_blocked`] recomputes the answer from the graph and is
//! what a rule uses to look at a neighbour. [`Blocking::update`] is what the strategy calls on each node: it
//! recomputes in both directions (Pellet only ever sets the flag, and relies on restore to clear
//! it) and records the answer in the node's `blocked` flag, which is on the undo trail, so a
//! restore brings back the flag of the restored state and the next visit re-evaluates it. Other
//! nodes' flags matter in one place, as in Pellet: a node whose flag is set cannot be a blocker
//! found by the downward search.

use crate::expressivity::Expressivity;
use crate::kb::lazy::LazyRules;
use crate::kb::rbox::RoleBox;
use crate::tableau::completion::rule::all_values;
use crate::tableau::graph::{Graph, NodeId};
use crate::tableau::label::Bucket;
use crate::terms::{RoleExpr, Term, TermId, Terms};
use rustc_hash::FxHashSet as HashSet;
use std::cell::{Cell, RefCell};

thread_local! {
    /// Scratch for the visited set of [`Blocking::directly_blocked`]'s searches.
    static SEEN: RefCell<HashSet<NodeId>> = RefCell::new(HashSet::default());
    /// The node that search last found to block, asked first the next time: nodes of one kind
    /// tend to be blocked by the same one. Only a hint, checked in full before it is believed,
    /// so it may be left over from an earlier state or another graph.
    static LAST_BLOCKER: Cell<Option<NodeId>> = const { Cell::new(None) };
}

/// The size of graph from which the nodes are indexed by their concepts, so that a blocker is
/// looked for among those that can be one rather than all through the tree. 128 made CARO 25%
/// slower (TASK-178); 300 does not, and is 10 to 25% faster than 1000 on EFO modules (TASK-303).
const INDEX_FROM: usize = 300;

/// Which condition lets a node block another (Pellet `BlockingFactory`).
#[derive(Clone, Copy)]
pub struct Blocking<'a> {
    pub kind: Kind<'a>,
    /// The lazy rules, if any: a node must not be blocked by one that would give its
    /// neighbours markers they lack.
    lazy: Option<&'a LazyRules>,
    /// Whether only a node older than the blocked one may block it from outside its ancestors
    /// (see [`Blocking::order_blockers`]).
    ordered: bool,
}

/// The condition on the labels (see [`Blocking`]).
#[derive(Clone, Copy)]
pub enum Kind<'a> {
    /// Block1 only: every concept of the blocked node is at the blocker.
    Subset,
    /// Block1 and Block2, needed once inverse roles can send a universal restriction back up.
    Equality(Context<'a>),
    /// Pellet's `OptimizedDoubleBlocking`: with inverse roles and number restrictions a blocked
    /// node must also leave its parent's counts as the blocker's would (Block3 to Block5).
    /// Pellet asks that only of a node reached over an inverse role, but the blocker's
    /// restrictions over an inverse role (`max(0, p-)`, with the blocked node a `p`-successor)
    /// concern the forward edge as well: with the first, a node typed `C` with `C` defined as
    /// `max(0, p-)` was blocked by a node that had the unfolded definition, and an
    /// inconsistent ontology came out consistent (random ontology shiq-037 of the TASK-69
    /// cross-check; HermiT and Pellet agree it is inconsistent).
    Double(Context<'a>),
}

/// What equality and double blocking read besides the graph.
#[derive(Clone, Copy)]
pub struct Context<'a> {
    pub terms: &'a Terms,
    pub roles: &'a RoleBox,
}

/// The blocked node, its parent and the roles of the edges from the parent (Pellet
/// `BlockingContext`, with the blocker passed separately).
struct Blocked {
    node: NodeId,
    parent: NodeId,
    /// The roles from the parent to `node`, with their super-roles (`getIncomingRoles`).
    incoming: Vec<RoleExpr>,
    /// The roles of the edges themselves, each as seen from `node`.
    up: Vec<RoleExpr>,
}

impl Blocked {
    /// Whether the node is a `role`-successor of its parent (Pellet `isRSuccessor`).
    fn is_successor_over(&self, role: RoleExpr) -> bool {
        self.incoming.contains(&role)
    }
}

impl Blocking<'static> {
    /// Subset blocking with no lazy rules.
    pub const SUBSET: Self = Blocking {
        kind: Kind::Subset,
        lazy: None,
        ordered: false,
    };
}

impl<'a> Blocking<'a> {
    pub fn equality(context: Context<'a>) -> Self {
        Blocking {
            kind: Kind::Equality(context),
            lazy: None,
            ordered: false,
        }
    }

    pub fn double(context: Context<'a>) -> Self {
        Blocking {
            kind: Kind::Double(context),
            lazy: None,
            ordered: false,
        }
    }

    /// The blocking for a KB (Pellet `BlockingFactory.createBlocking`): with inverse roles,
    /// optimised double blocking if there is functionality or any number restriction, equality
    /// blocking otherwise; subset blocking without inverse roles. An inverse that is only a step
    /// of a role chain counts ([`Expressivity::edges_go_up`]): Pellet's subset blocking there
    /// takes unsatisfiable concepts for satisfiable (TASK-347).
    pub fn for_expressivity(expr: &Expressivity, terms: &'a Terms, roles: &'a RoleBox) -> Self {
        let context = Context { terms, roles };
        let mut blocking = if !expr.edges_go_up(roles) {
            Blocking::SUBSET
        } else if expr.functionality || expr.cardinality || expr.cardinality_q {
            Blocking::double(context)
        } else {
            Blocking::equality(context)
        };
        let rules = roles.lazy_rules();
        blocking.lazy = (!rules.is_empty()).then_some(rules);
        blocking
    }

    /// From now on, block from outside the ancestors by older nodes only (from the start with
    /// [`Options::order_blockers`](crate::Options::order_blockers)). Pellet takes any unflagged
    /// node, so two nodes can each be blocked just while the other is not, and the flags then
    /// never settle (`sat-repros/funcinv-blocking-flags-never-settle.ofn`). With an order they
    /// do; it only ever blocks less, so no answer depends on it.
    pub fn order_blockers(&mut self) {
        self.ordered = true;
    }

    /// Whether a block can be lost as nodes gain concepts, so a node must be looked at again
    /// after its own rules ran (Pellet `Blocking.isDynamic`): true with equality or double blocking.
    pub fn is_dynamic(&self) -> bool {
        !matches!(self.kind, Kind::Subset) || self.lazy.is_some()
    }

    /// Whether `x` is blocked (Pellet `Blocking.isBlocked`): a root never is, a node whose
    /// parent is blocked is (indirectly), and otherwise `x` is directly blocked by a non-root
    /// ancestor, or any other unblocked non-root node outside its parent's subtree, that meets
    /// the blocking condition. The child of a root is never blocked, since a root cannot be a
    /// blocker.
    pub fn is_blocked(&self, graph: &Graph, x: NodeId) -> bool {
        self.blocked_given(graph, x, |p| self.is_blocked(graph, p))
    }

    /// Recompute and record whether `x` is blocked, returning the answer. The flags of its
    /// ancestors are recomputed first: dynamic blocking can have changed an ancestor's since
    /// the node was looked at, and a successor of a blocked node is blocked.
    pub fn update(&self, graph: &mut Graph, x: NodeId) -> bool {
        if graph.blocking_is_current(x) {
            return graph.node(x).is_blocked();
        }
        let parent_blocked = match graph.node(x).parent() {
            Some(p) if !graph.node(x).is_root() => self.update(graph, p),
            _ => false,
        };
        if graph.len() >= INDEX_FROM {
            graph.index_types();
        }
        let blocked = self.blocked_given(graph, x, |_| parent_blocked);
        graph.set_blocked(x, blocked);
        graph.mark_blocking_checked(x);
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
            up: graph
                .roles_from_parent(x, parent)
                .map(|r| r.inverse())
                .collect(),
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
        // The answer is only whether there is a blocker, so any node the search would reach
        // and accept settles it without searching.
        if LAST_BLOCKER.get().is_some_and(|b| {
            (b.0 as usize) < graph.len()
                && self.blocks_from_outside(graph, &blocked, b)
                && searched_down_tree(graph, &blocked, root, b)
        }) {
            return true;
        }
        // The visited set is a per-thread scratch set, so its table is not regrown from empty on
        // every call (this search was the top allocation site, TASK-218).
        let mut seen = SEEN.with(|s| std::mem::take(&mut *s.borrow_mut()));
        let found = match graph.nodes_like(blocked.node) {
            // A blocker has every concept of the blocked node (Block1), so the index names all
            // that can be one; what is left to ask is whether the search would reach it.
            Some(candidates) => {
                let found = candidates.iter().copied().find(|&b| {
                    b != blocked.parent
                        && (b == root || searches(graph, b))
                        && self.blocks_from_outside(graph, &blocked, b)
                        && reached_from(graph, root, blocked.parent, b, &mut seen)
                });
                if found.is_some() {
                    LAST_BLOCKER.set(found);
                }
                found.is_some()
            }
            None => {
                seen.clear();
                self.blocked_by_descendant(graph, &blocked, root, &mut seen)
            }
        };
        SEEN.with(|s| *s.borrow_mut() = seen);
        found
    }

    /// Search below `blocker` for a node that blocks (Pellet `isDirectlyBlockedByDescendant`).
    /// The subtree of the blocked node's parent is not searched. The out-edges are followed, not
    /// only the tree edges, and a merge or an edge over an inverse role can lead back to a node
    /// already seen (a cycle: Pellet recurses for ever there), so each node is visited once.
    fn blocked_by_descendant(
        &self,
        graph: &Graph,
        blocked: &Blocked,
        blocker: NodeId,
        seen: &mut HashSet<NodeId>,
    ) -> bool {
        if blocker == blocked.parent || !seen.insert(blocker) {
            return false;
        }
        if self.blocks_from_outside(graph, blocked, blocker) {
            LAST_BLOCKER.set(Some(blocker));
            return true;
        }
        graph.node(blocker).out_edges().iter().any(|&e| {
            let child = graph.edge(e).to;
            searches(graph, child) && self.blocked_by_descendant(graph, blocked, child, seen)
        })
    }

    /// Whether a node the downward search has reached blocks.
    fn blocks_from_outside(&self, graph: &Graph, blocked: &Blocked, blocker: NodeId) -> bool {
        !graph.node(blocker).is_root()
            && !(self.ordered && blocker > blocked.node)
            && self.blocks(graph, blocked, blocker)
    }

    /// What equality and double blocking read; `None` for subset blocking.
    fn context(&self) -> Option<Context<'a>> {
        match self.kind {
            Kind::Subset => None,
            Kind::Equality(context) | Kind::Double(context) => Some(context),
        }
    }

    /// Whether `blocker` may block `blocked`.
    fn blocks(&self, graph: &Graph, blocked: &Blocked, blocker: NodeId) -> bool {
        // A node the concept cache stopped is not expanded: it lacks what its concept would
        // add (a universal restriction a copy of it would send up), so it blocks nothing
        // (`sat-repros/cache-subsumption-differs-shiq23923.ofn`, TASK-255).
        if graph.node(blocker).is_cache_cut()
            || !subset(graph, blocked.node, blocker)
            || !self.has_markers_of(graph, blocked, blocker)
            || !root_edges_covered(graph, blocked.node, blocker)
        {
            return false;
        }
        let Some(Context { terms, roles }) = self.context() else {
            return true;
        };
        block2(graph, terms, roles, blocked, blocker)
            && (!matches!(self.kind, Kind::Double(_))
                || (block4(self, graph, terms, roles, blocked, blocker)
                    // Block5 first: it asks less of the graph.
                    && (block5(graph, terms, roles, blocked, blocker)
                        || block3(graph, terms, roles, blocked, blocker))))
    }

    /// Whether the blocked node hangs from a parent like the blocker's own: at least the roles on
    /// the edge and the concepts of the blocker's parent at the parent (a cheaper form of
    /// pairwise blocking: equal concepts blocked too little). Block3 to Block5 count
    /// the blocker's parent among its neighbours, which is only right for a copy of the blocker
    /// whose parent plays the blocker's parent; a parent of another kind, over another role, gave
    /// models of unsatisfiable concepts (`sat-repros/funcinv-trace-misses-an-axiom.ofn`, TASK-254).
    fn same_parent_edge(&self, graph: &Graph, blocked: &Blocked, blocker: NodeId) -> bool {
        let Some(parent) = graph.node(blocker).parent() else {
            return true;
        };
        let (mine, theirs) = (
            graph.node(blocked.parent).label(),
            graph.node(parent).label(),
        );
        let theirs_incoming = self.incoming_roles(graph, blocker, parent);
        theirs.types().all(|c| mine.contains(c))
            && theirs_incoming.iter().all(|r| blocked.incoming.contains(r))
    }

    /// Whether the neighbours of the blocked node have the markers that `blocker` would give
    /// them in its place (see [`LazyRules`]). The blocked node stands for a copy of the blocker,
    /// whose label may have more than its own: classes some rule waits for, and markers its own
    /// successors gave it. (The markers of the blocked node are the blocker's too, by Block1.)
    fn has_markers_of(&self, graph: &Graph, blocked: &Blocked, blocker: NodeId) -> bool {
        let Some(rules) = self.lazy else {
            return true;
        };
        let node = graph.node(blocked.node);
        graph
            .seen_by_neighbours(blocked.node)
            .filter(|&(_, _, role)| rules.watches(role))
            .all(|(_, neighbour, role)| {
                let neighbour = graph.node(neighbour);
                graph
                    .node(blocker)
                    .label()
                    .types()
                    .filter(|&c| !node.has_type(c))
                    .flat_map(|c| rules.gives(role, c))
                    .all(|&marker| neighbour.has_type(marker))
            })
    }

    /// The roles over which `parent` reaches `x` (whichever way the edge is stored) and their
    /// super-roles; empty unless the condition looks at them.
    fn incoming_roles(&self, graph: &Graph, x: NodeId, parent: NodeId) -> Vec<RoleExpr> {
        let Some(Context { roles, .. }) = self.context() else {
            return Vec::new();
        };
        let mut incoming = Vec::new();
        for role in graph.roles_from_parent(x, parent) {
            for &r in roles.super_roles(role) {
                if !incoming.contains(&r) {
                    incoming.push(r);
                }
            }
        }
        incoming
    }
}

/// Whether the downward search goes into `child` over an edge to it.
fn searches(graph: &Graph, child: NodeId) -> bool {
    let n = graph.node(child);
    n.is_individual() && !n.is_root() && !n.is_pruned() && !n.is_merged() && !n.is_blocked()
}

/// Whether the downward search from `root` reaches `n` by way of `n`'s creators. False says
/// nothing: there may be another way.
fn searched_down_tree(graph: &Graph, blocked: &Blocked, root: NodeId, mut n: NodeId) -> bool {
    while n != root {
        match graph.node(n).parent() {
            Some(p)
                if n != blocked.parent
                    && searches(graph, n)
                    && graph.edges_to(p, n).next().is_some() =>
            {
                n = p
            }
            _ => return false,
        }
    }
    root != blocked.parent
}

/// Whether the downward search from `root`, which does not go into `parent`, reaches `n` (a node
/// it would go into, or `root` itself): the search read backwards, up the in-edges.
fn reached_from(
    graph: &Graph,
    root: NodeId,
    parent: NodeId,
    n: NodeId,
    seen: &mut HashSet<NodeId>,
) -> bool {
    seen.clear();
    let mut pending = vec![n];
    while let Some(n) = pending.pop() {
        if n == root {
            return true;
        }
        if seen.insert(n) {
            let sources = graph.node(n).in_edges().iter().map(|&e| graph.edge(e).from);
            pending.extend(sources.filter(|&p| p != parent && (p == root || searches(graph, p))));
        }
    }
    false
}

/// Whether every edge from `blocker` to a root (a nominal or named individual) other than its
/// parent is also at `x`, with the same role. (When the blocker's parent is a root that is not
/// the parent of `x`, the edge to it counts too: `x` is a copy of the blocker, so it needs the
/// same edge to that root, which its own parent does not give.) A blocked node stands for a copy of its blocker,
/// edges to roots included; those edges count at the root (`max(n, r-)` there), so a node that
/// has not yet made them must not be blocked by one that has.
fn root_edges_covered(graph: &Graph, x: NodeId, blocker: NodeId) -> bool {
    let b = graph.node(blocker);
    let parent = b.parent();
    let x = graph.node(x);
    let shared_parent = parent.filter(|_| x.parent() == parent);
    b.out_edges()
        .iter()
        .map(|&e| (graph.edge(e).to, graph.edge(e).role, true))
        .chain(
            b.in_edges()
                .iter()
                .map(|&e| (graph.edge(e).from, graph.edge(e).role, false)),
        )
        .filter(|&(other, _, _)| Some(other) != shared_parent && graph.node(other).is_root())
        .all(|(other, role, out)| {
            let edges = if out { x.out_edges() } else { x.in_edges() };
            edges.iter().any(|&e| {
                let edge = graph.edge(e);
                edge.role == role && (if out { edge.to } else { edge.from }) == other
            })
        })
}

/// Whether every concept of `x` is also at `blocker` (Pellet `Block1`).
fn subset(graph: &Graph, x: NodeId, blocker: NodeId) -> bool {
    let (blocked, candidate) = (graph.node(x).label(), graph.node(blocker).label());
    blocked.len() <= candidate.len()
        && blocked.signature() & !candidate.signature() == 0
        && blocked.types().all(|c| candidate.contains(c))
}

/// Pellet `Block2`: a universal restriction at the blocker that the blocked node would send back
/// up to its parent must already hold there. For `all(s, C)` that is `C` when the blocked node
/// is an `s-` successor of its parent, and, for a chain `a o rest <= s` (`t o t` for a transitive
/// `t`) when it is an `a-` successor, `all(rest, C)`: see [`all_values::steps`].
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
            let (chain, c) = terms
                .universal(av)
                .expect("the all bucket holds universal restrictions");
            // Most restrictions are over roles that no edge up to the parent is below.
            !blocked.up.iter().any(|&r| roles.takes_a_step(chain[0], r))
                || all_values::steps(roles, chain).all(|(first, rest, _)| {
                    !blocked.incoming.contains(&first.inverse())
                        || terms
                            .find_universal(&rest, c)
                            .is_some_and(|all| parent.has_type(all))
                })
        })
}

/// The maximum restrictions `max(n, s, C)` of `blocker` that blocking has to respect, those
/// over an `s` whose inverse the blocked node is a successor over: those in its label, and
/// `max(1, s, Top)` for each functional role `s`, which is in no label (the max rule applies
/// it from the role box) but restricts every node all the same. Without them a node could be
/// blocked by one that has an `s`-successor, though the copy of that blocker would give the
/// parent a second `s`-neighbour (TASK-252).
fn blocker_maxes<'a>(
    graph: &'a Graph,
    terms: &'a Terms,
    roles: &'a RoleBox,
    blocked: &'a Blocked,
    blocker: NodeId,
) -> impl Iterator<Item = (u32, RoleExpr, TermId)> + 'a {
    let from_label = graph
        .node(blocker)
        .label()
        .bucket(Bucket::Max)
        .iter()
        .map(|&mc| {
            let Term::Max(n, s, c) = *terms.get(mc) else {
                unreachable!("the max bucket holds maximum restrictions")
            };
            (n, s, c)
        })
        .filter(|&(_, s, _)| blocked.is_successor_over(s.inverse()));
    // Looked up from the blocked node's side: an ontology can have far more functional roles
    // than an edge has super-roles.
    let functional = blocked
        .incoming
        .iter()
        .map(|r| r.inverse())
        .filter(|&s| roles.is_functional(s))
        .map(|s| (1, s, Terms::TOP));
    from_label.chain(functional)
}

/// Pellet `Block3`: each `max(n, s, C)` at the blocker that the blocked node, as an `s-`
/// successor, would apply to its parent must be harmless there: the parent is not a `C`, or it
/// is one and the blocker has fewer than `n` `s`-successors with `C` to make room for it. The
/// blocker's own parent does not count: a node with an edge back to its parent (the witness of
/// an `some`) has that neighbour in the copy as the parent of the blocked node (TASK-252).
fn block3(
    graph: &Graph,
    terms: &Terms,
    roles: &RoleBox,
    blocked: &Blocked,
    blocker: NodeId,
) -> bool {
    let parent = graph.node(blocked.parent);
    blocker_maxes(graph, terms, roles, blocked, blocker).all(|(n, s, c)| {
        terms
            .find_complement(c)
            .is_some_and(|not_c| parent.has_type(not_c))
            || (parent.has_type(c)
                && !at_least(
                    n,
                    graph
                        .r_successors_or_self_with_type(roles, blocker, s, c)
                        .filter(|&y| Some(y) != graph.node(blocker).parent()),
                ))
    })
}

/// Whether there are `n` distinct nodes among `nodes`, looking no further than it takes.
fn at_least(n: u32, mut nodes: impl Iterator<Item = NodeId>) -> bool {
    if n <= 1 {
        return n == 0 || nodes.next().is_some();
    }
    let mut found = Vec::new();
    nodes.any(|y| {
        if !found.contains(&y) {
            found.push(y);
        }
        found.len() >= n as usize
    })
}

/// Pellet `Block4`: each `min(m, t, C)` and `some(t, C)` at the blocker has its `C` neighbours
/// at the blocker, or is met by the parent, when the blocked node is a `t-` successor and the
/// parent is a `C`.
fn block4(
    blocking: &Blocking<'_>,
    graph: &Graph,
    terms: &Terms,
    roles: &RoleBox,
    blocked: &Blocked,
    blocker: NodeId,
) -> bool {
    let parent = graph.node(blocked.parent);
    let label = graph.node(blocker).label();
    [Bucket::Min, Bucket::Some]
        .into_iter()
        .flat_map(|b| label.bucket(b))
        .all(|&t| {
            let (m, role, c) = match *terms.get(t) {
                Term::Min(m, role, c) => (m, role, c),
                Term::Some(role, c) => (1, role, c),
                _ => unreachable!("the min and some buckets hold min and some restrictions"),
            };
            // A data role has no inverse and its neighbours are literals, which hold no
            // concepts to find: the blocker's literals are met by the data rules at the blocked
            // node itself, and shared by value (`sat-repros/data-value-successor-blocks-nothing.ofn`,
            // TASK-261: `some(d, 2)` at every node made it unblockable).
            if roles.is_data(role) {
                return true;
            }
            if blocked.is_successor_over(role.inverse()) && parent.has_type(c) {
                return true;
            }
            let own_parent = graph.node(blocker).parent();
            let neighbours = || graph.r_successors_or_self_with_type(roles, blocker, role, c);
            at_least(m, neighbours().filter(|&y| Some(y) != own_parent))
                // The blocker's own parent meets the restriction too if the blocked node's parent
                // is like it (the copy of the blocker has a parent just like the blocker's).
                || (at_least(m, neighbours()) && blocking.same_parent_edge(graph, blocked, blocker))
        })
}

/// Pellet `Block5`: each `max(_, t, C)` at the blocker leaves the parent alone: the blocked node
/// is not a `t-` successor, or the parent is not a `C`.
fn block5(
    graph: &Graph,
    terms: &Terms,
    roles: &RoleBox,
    blocked: &Blocked,
    blocker: NodeId,
) -> bool {
    let parent = graph.node(blocked.parent);
    blocker_maxes(graph, terms, roles, blocked, blocker).all(|(_, _, c)| {
        terms
            .find_complement(c)
            .is_some_and(|not_c| parent.has_type(not_c))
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
                g.add_type(terms, &NoHierarchy, n, t, DepSet::independent());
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
            !Blocking::SUBSET.is_blocked(&g, n[0]),
            "a root is never blocked"
        );
        assert!(
            !Blocking::SUBSET.is_blocked(&g, n[1]),
            "the child of a root has no possible blocker"
        );
        assert!(Blocking::SUBSET.is_blocked(&g, n[2]));
        assert!(Blocking::SUBSET.is_blocked(&g, n[3]));
    }

    #[test]
    fn a_bigger_label_is_not_blocked() {
        let mut t = Terms::new();
        let (g, n) = chain(&mut t, &[&[], &[1], &[1, 2]]);
        assert!(!Blocking::SUBSET.is_blocked(&g, n[2]));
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
                g.add_type(t, &NoHierarchy, n, c, DepSet::independent());
            }
            n
        };
        // root -> top -> a{1,2} (a sibling subtree) and top -> b -> c{1}: c is blocked by a, which
        // is not its ancestor (top, not the root, is a's parent: the edge from a root has to be
        // copied too); d{1,2,3} under b has no blocker.
        let top = child(&mut g, &mut t, root, &[]);
        child(&mut g, &mut t, top, &[1, 2]);
        let b = child(&mut g, &mut t, top, &[3]);
        let c = child(&mut g, &mut t, b, &[1]);
        assert!(
            Blocking::SUBSET.is_blocked(&g, c),
            "a blocks c although it is not an ancestor"
        );
        let d = child(&mut g, &mut t, b, &[1, 2, 3]);
        assert!(
            !Blocking::SUBSET.is_blocked(&g, d),
            "no other node has all of d's concepts"
        );
    }

    /// root -> top -> a{1,2} and top -> b{3} -> c{1}: `a` blocks `c` although it is not an ancestor.
    fn sibling_blocker(t: &mut Terms) -> (Graph, [NodeId; 3]) {
        let mut g = Graph::new();
        let root = g.add_fresh_individual(t, None, DepSet::independent());
        let mut child = |g: &mut Graph, parent, label: &[u32]| {
            let n = g.add_fresh_individual(t, Some(parent), DepSet::independent());
            let r = RoleExpr::Named(RoleId(0));
            g.add_edge(&NoHierarchy, parent, r, n, DepSet::independent());
            for &c in label {
                let c = t.class(ClassId(c));
                g.add_type(t, &NoHierarchy, n, c, DepSet::independent());
            }
            n
        };
        let top = child(&mut g, root, &[]);
        let a = child(&mut g, top, &[1, 2]);
        let b = child(&mut g, top, &[3]);
        let c = child(&mut g, b, &[1]);
        (g, [a, b, c])
    }

    /// The index answers as the search does: for the blocker it names, and after the changes
    /// that take a blocker away (a merge) and bring it back (a restore).
    #[test]
    fn the_indexed_blocker_is_the_one_the_search_finds() {
        let mut t = Terms::new();
        let (mut g, [a, b, c]) = sibling_blocker(&mut t);
        g.index_types();
        assert!(Blocking::SUBSET.is_blocked(&g, c), "blocked by a");
        let mark = g.mark();
        assert!(g.set_same(a, b, DepSet::independent()));
        assert!(!Blocking::SUBSET.is_blocked(&g, c));
        g.restore(mark);
        assert!(Blocking::SUBSET.is_blocked(&g, c));
        // A type added since the index was made is in it, and taken out by a restore.
        let mark = g.mark();
        let new = t.class(ClassId(7));
        g.add_type(&t, &NoHierarchy, c, new, DepSet::independent());
        assert!(!Blocking::SUBSET.is_blocked(&g, c), "nothing else has 7");
        g.add_type(&t, &NoHierarchy, a, new, DepSet::independent());
        assert!(Blocking::SUBSET.is_blocked(&g, c));
        g.restore(mark);
        assert_eq!(g.nodes_like(c).map(<[NodeId]>::len), Some(2));
    }

    #[test]
    fn a_blocked_node_is_expanded_again_when_its_blocker_is_merged_away() {
        let mut t = Terms::new();
        let (mut g, [a, b, c]) = sibling_blocker(&mut t);
        assert!(Blocking::SUBSET.update(&mut g, c), "blocked by a");
        let mark = g.mark();
        assert!(g.set_same(a, b, DepSet::independent()));
        assert!(
            !Blocking::SUBSET.update(&mut g, c),
            "a is merged into b, so it no longer blocks c"
        );
        g.restore(mark);
        assert!(Blocking::SUBSET.update(&mut g, c), "undoing the merge");
    }

    #[test]
    fn a_blocked_node_is_expanded_again_when_its_blocker_is_pruned() {
        let mut t = Terms::new();
        let (mut g, [a, _, c]) = sibling_blocker(&mut t);
        assert!(Blocking::SUBSET.update(&mut g, c), "blocked by a");
        let mark = g.mark();
        g.prune(a, &DepSet::independent());
        assert!(
            !Blocking::SUBSET.update(&mut g, c),
            "a is pruned, so it no longer blocks c"
        );
        g.restore(mark);
        assert!(Blocking::SUBSET.update(&mut g, c), "undoing the prune");
    }

    #[test]
    fn the_last_blocker_is_not_taken_on_trust() {
        let mut t = Terms::new();
        let (mut g, [a, _, c]) = sibling_blocker(&mut t);
        assert!(Blocking::SUBSET.is_blocked(&g, c), "blocked by a");
        g.set_blocked(a, true);
        assert!(
            !Blocking::SUBSET.is_blocked(&g, c),
            "the search does not reach a node flagged as blocked"
        );
    }

    #[test]
    fn update_follows_the_label_and_restore_brings_back_the_flag() {
        let mut t = Terms::new();
        let (mut g, n) = chain(&mut t, &[&[], &[1, 2], &[1], &[1, 2, 3]]);
        assert!(Blocking::SUBSET.update(&mut g, n[2]), "blocked by n1");
        assert!(
            Blocking::SUBSET.update(&mut g, n[3]),
            "blocked through its blocked parent's flag"
        );
        let mark = g.mark();
        let c3 = t.class(ClassId(3));
        g.add_type(&t, &NoHierarchy, n[2], c3, DepSet::independent());
        assert!(
            !Blocking::SUBSET.update(&mut g, n[2]),
            "a concept the blocker lacks unblocks it"
        );
        assert!(
            !Blocking::SUBSET.update(&mut g, n[3]),
            "and its child with it"
        );
        g.restore(mark);
        assert!(g.node(n[2]).is_blocked() && g.node(n[3]).is_blocked());
        assert!(Blocking::SUBSET.update(&mut g, n[2]));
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
                g.add_type(t_ref, &NoHierarchy, n, l, DepSet::independent());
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
            let equality = Blocking::equality(Context {
                terms: &t,
                roles: &roles,
            });
            assert!(Blocking::SUBSET.is_blocked(&g, c), "subset blocking blocks");
            assert_eq!(equality.is_blocked(&g, c), blocked, "{transitive} {edge:?}");
        }
    }

    const S: RoleExpr = RoleExpr::Named(RoleId(1));

    /// root -> a -> b -> c with `a` blocking `c` by subset. `blocker` and `parent` are added to
    /// the labels of `a` and `b`, `c` is reached from `b` over `edge`, and `a` gets a
    /// `s`-successor with `successor` if given. `x` is in `a` and `c`, `y` only in `b`, so that `a`
    /// blocks `c` and not `b`.
    fn double_graph(
        t: &Terms,
        (x, y): (TermId, TermId),
        blocker: &[TermId],
        parent: &[TermId],
        successor: Option<TermId>,
        edge: RoleExpr,
    ) -> (Graph, NodeId) {
        let mut g = Graph::new();
        let node = |g: &mut Graph, p: Option<NodeId>, label: &[TermId]| {
            let n = g.add_fresh_individual(t, p, DepSet::independent());
            for &l in label {
                g.add_type(t, &NoHierarchy, n, l, DepSet::independent());
            }
            n
        };
        let root = node(&mut g, None, &[]);
        let a = node(&mut g, Some(root), &[&[x][..], blocker].concat());
        let b = node(&mut g, Some(a), &[&[y][..], parent].concat());
        let c = node(&mut g, Some(b), &[x]);
        g.add_edge(&NoHierarchy, b, edge, c, DepSet::independent());
        if let Some(label) = successor {
            let n = node(&mut g, Some(a), &[label]);
            g.add_edge(&NoHierarchy, a, S, n, DepSet::independent());
        }
        (g, c)
    }

    #[test]
    fn double_blocking_checks_the_counts_of_an_inverse_successor() {
        let mut t = Terms::new();
        let (c, x, y) = (
            t.class(ClassId(1)),
            t.class(ClassId(2)),
            t.class(ClassId(3)),
        );
        let not_c = t.complement(c);
        let some_s = t.some(S, c);
        let max_s = t.max(1, S, c);
        let max_back = t.max(0, S.inverse(), Terms::TOP);
        let roles = RoleBox::prepare(&RoleAxioms::default(), 2);
        let double = Blocking::double(Context {
            terms: &t,
            roles: &roles,
        });
        let equality = Blocking::equality(Context {
            terms: &t,
            roles: &roles,
        });
        let back = S.inverse();
        // The blocked node is an `s-` successor of its parent, and the blocker needs an
        // `s`-successor with C: only the parent being a C, or the blocker having one, lets it
        // block.
        #[allow(clippy::type_complexity)]
        let cases: [(&[TermId], &[TermId], Option<TermId>, RoleExpr, bool); 12] = [
            (&[some_s], &[], None, back, false),
            (&[some_s], &[c], None, back, true),
            (&[some_s], &[], Some(c), back, true),
            (&[some_s], &[], None, S, false),
            (&[some_s], &[], Some(c), S, true),
            // `max(1, s, C)` at the blocker would apply to the parent: fine if the parent is
            // not a C, or is one and the blocker has room; not if the blocker is full.
            (&[max_s], &[], None, back, false),
            (&[max_s], &[not_c], None, back, true),
            (&[max_s], &[c], None, back, true),
            (&[max_s], &[c], Some(c), back, false),
            (&[max_s], &[c], Some(c), S, true),
            // A restriction over the inverse role concerns the parent of a forward successor,
            // not of an inverse one.
            (&[max_back], &[], None, S, false),
            (&[max_back], &[], None, back, true),
        ];
        for (i, (blocker, parent, successor, edge, blocked)) in cases.into_iter().enumerate() {
            let (g, node) = double_graph(&t, (x, y), blocker, parent, successor, edge);
            assert!(
                equality.is_blocked(&g, node),
                "case {i}: equality blocking blocks"
            );
            assert_eq!(double.is_blocked(&g, node), blocked, "case {i}");
        }
    }
}

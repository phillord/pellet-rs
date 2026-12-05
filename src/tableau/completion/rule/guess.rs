//! `GuessRule`: a nominal `x` with `max(n, r, C)` and a blockable node with `C` that is an
//! `inv(r)`-predecessor of `x` (so `x` is an `r`-neighbour of a blockable node) cannot tell
//! whether that node is one of the nominals it needs, so it guesses how many nominal
//! `r`-neighbours with `C` it has, from `n` down to the least its label already demands (Pellet
//! `GuessRule`, with [`Branch::guess`] as its `GuessBranch`).
//!
//! Pellet adds the rule only when some restriction is qualified (`hasCardinalityQ`); a
//! nominal's unqualified restrictions get the fresh nominal of the functional max rule and the
//! guess on inverse functional roles ([`on_new_edge`]) instead. Deviation (TASK-228): the rule is
//! also on for unqualified restrictions with `2 <= n <= UNQUALIFIED_GUESS_LIMIT`, since without
//! it a blockable node with an edge to a nominal can be pruned by a merge higher up and the
//! nominal then counts too few neighbours (`gold-standard/sat-repros/count-inverse-nominal-*.ofn`).
//! With a qualified restriction in the KB the unqualified `max(1, r, Top)` is guessed too, as
//! before.
//!
//! Where Pellet's rule runs over every maximum restriction at each sweep, here
//! [`pending`] says whether it would do anything at a node, so the strategy can look for nodes
//! that need it after an edge arrives. Deviation: `max(0, ..)` is not guessed (the SHOIQ rule
//! has `1 <= m <= n`); Pellet would claim a clash with no dependency.
//!
//! Deviation (TASK-296): only a smaller maximum with the same filler or `Top`, or `n` nominal
//! neighbours with the filler, make the guess for `max(n, r, C)` needless. Pellet takes any
//! filler for either.

use crate::tableau::branch::Branch;
use crate::tableau::completion::strategy::Completion;
use crate::tableau::depset::DepSet;
use crate::tableau::graph::NodeId;
use crate::tableau::label::Bucket;
use crate::terms::{RoleExpr, Term, TermId, Terms};

/// What a guess is about.
struct Guess {
    role: RoleExpr,
    filler: TermId,
    /// The most nominal neighbours, and the fewest the label already needs.
    max: u32,
    min: u32,
    ds: DepSet,
}

pub fn apply(c: &mut Completion<'_>, x: NodeId) {
    if !c.guesses() || c.graph().node(x).is_blockable() {
        return;
    }
    let mut i = 0;
    while let Some(&mc) = c.graph().node(x).label().bucket(Bucket::Max).get(i) {
        i += 1;
        if let Some(guess) = plan(c, x, mc) {
            c.open_branch(|number, mark| {
                Branch::guess(
                    number,
                    mark,
                    x,
                    (guess.role, guess.min, guess.max, guess.filler),
                    guess.ds,
                )
            });
        }
        if c.is_closed() || !c.graph().node(x).is_live() {
            return;
        }
    }
}

/// Whether `x` has `min` pairwise different nominal `role`-neighbours with `filler`. The search
/// is not interrupted: only nominals count, and the callers could not report it.
fn has_nominal_neighbors(
    c: &Completion<'_>,
    x: NodeId,
    role: RoleExpr,
    min: u32,
    filler: TermId,
) -> bool {
    let found =
        c.graph()
            .has_distinct_r_neighbors_for_min(c.roles(), x, role, min, filler, true, None);
    found == Ok(true)
}

/// Whether the guess rule has something to do at `x`.
pub fn pending(c: &Completion<'_>, x: NodeId) -> bool {
    let node = c.graph().node(x);
    c.guesses()
        && node.is_nominal()
        && node
            .label()
            .bucket(Bucket::Max)
            .iter()
            .any(|&mc| plan(c, x, mc).is_some())
}

/// The guess to make for the maximum restriction `mc` of the nominal `x`, if one is due.
fn plan(c: &Completion<'_>, x: NodeId, mc: TermId) -> Option<Guess> {
    let Term::Max(n, role, filler) = *c.terms().get(mc) else {
        unreachable!("the max bucket holds maximum restrictions")
    };
    let graph = c.graph();
    let node = graph.node(x);
    if !c.may_make_nominal(x) {
        return None;
    }
    // x must be an r-neighbour of some blockable node that has the filler: only that makes at
    // least one such neighbour certain (the SHOIQ NN-rule; Pellet does not look at the filler,
    // and then guesses a neighbour that need not exist).
    let blockable_neighbor = graph
        .r_predecessor_edges(c.roles(), x, role.inverse())
        .map(|e| graph.node(graph.edge(e).from))
        .find(|y| y.is_blockable() && (filler == Terms::TOP || y.has_type(filler)))?;
    // A smaller maximum that counts these neighbours is guessed for itself, and `n` nominals with
    // the filler leave nothing to guess. Only those with the filler matter to either (the
    // NN-rule; Pellet looks at no filler, and its merges can then give a blockable node an edge
    // to a child of another, which the pruning of that other's tree leaves dangling).
    if !Terms::guessable(n, filler)
        || (filler == Terms::TOP && n == 1 && !c.guesses_qualified())
        || node.max_card(c.terms(), c.roles(), role, filler) < n
        || has_nominal_neighbors(c, x, role, n, filler)
    {
        return None;
    }
    let min = node.min_card(c.terms(), c.roles(), role, filler).max(1);
    // Not clear which dependencies are the right ones; like Pellet take everything.
    let ds = graph
        .r_neighbor_edges(c.roles(), x, role)
        .fold(node.dependency(mc), |ds, e| {
            // The edge and the role axioms that make it a neighbour over `role`.
            ds.union(&graph.edge(e).ds)
                .union(&graph.neighbor_edge_why(c.roles(), x, e, role))
        })
        // The alternatives below the least number the label needs are not tried.
        .union(&node.min_card_why(c.terms(), c.roles(), role, filler))
        .union(
            &blockable_neighbor
                .depends(filler)
                .cloned()
                .unwrap_or_default(),
        );
    Some(Guess {
        role,
        filler,
        max: n,
        min,
        ds,
    })
}

/// A new edge `from -role-> to` to a nominal over an inverse functional role: `to` has at most
/// one `inv(role)`-neighbour, and `from` may be it, so guess whether there already is a nominal
/// one (Pellet's check in `addEdge`). False if the edge is not to be processed further.
pub fn on_new_edge(
    c: &mut Completion<'_>,
    from: NodeId,
    role: RoleExpr,
    to: NodeId,
    ds: DepSet,
) -> bool {
    let inverse = role.inverse();
    let graph = c.graph();
    if !(graph.node(from).is_blockable()
        && graph.node(to).is_nominal()
        && graph.node(to).is_individual()
        && c.may_make_nominal(to)
        && c.roles().is_functional(inverse))
        || has_nominal_neighbors(c, to, inverse, 1, Terms::TOP)
    {
        return true;
    }
    // Without nominals or individuals in the KB the guess terms are not interned, and the
    // parentless root of a test (a nominal for the rules) is no nominal a node could be.
    if c.terms().find_min(1, inverse, Terms::TOP).is_none()
        || c.terms().find_max(1, inverse, Terms::TOP).is_none()
    {
        return true;
    }
    let min = graph
        .node(to)
        .min_card(c.terms(), c.roles(), inverse, Terms::TOP)
        .max(1);
    if min > 1 {
        return false;
    }
    let ds = ds
        .union(
            &c.graph()
                .node(to)
                .min_card_why(c.terms(), c.roles(), inverse, Terms::TOP),
        )
        .union(&c.roles().why_functional(inverse));
    let opened = c.open_branch(|number, mark| {
        Branch::guess(number, mark, to, (inverse, min, 1, Terms::TOP), ds)
    });
    opened && !c.graph().node(from).is_pruned()
}

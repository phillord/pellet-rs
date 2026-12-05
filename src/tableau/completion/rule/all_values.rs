//! `AllValuesRule`: the universal restriction `all(s, C)` at a node puts `C` on each of its
//! `s`-neighbours (edges seen from either end, so inverse roles need nothing more), and, for each
//! role chain `r1 o r2 o .. <= s`, `all(r2 o .., C)` on its `r1`-neighbours.
//!
//! It runs when either side is new: from [`Completion::add_type`] when the restriction arrives
//! ([`on_new_type`]) and from [`Completion::add_edge`] when an edge arrives ([`on_new_edge`]).
//! Pellet also re-runs it on every node after a restore; the undo trail makes that
//! unnecessary, because a restore returns to a state the rule had already closed over.
//!
//! Role chains are Pellet's: no automata. The restriction over a list of roles
//! ([`Term::AllChain`], Pellet's `all(list, C)`) is what a chain leaves on the neighbour, and
//! transitivity is the chain `t o t` in `getSubRoleChains`. The propagated terms are looked up in
//! the term arena, never created, so [`close_under_chains`] interns them before the tableau runs.
//!
//! One deliberate difference: for a restriction over a list `r1 o rest` Pellet also applies the
//! sub-role chains `a o b <= r1` of its first role, but with the filler `C` instead of
//! `all(rest, C)`, which loses `rest` (a chain inside a chain). Here the result is
//! `all(b o rest, C)`.
//!
//! The top object property relates every node to every node, so `all(top, C)` puts `C` (and
//! itself) on every individual (Pellet `applyAllValuesTop`): when it arrives ([`apply`]) and,
//! unlike Pellet, which only reaches the nodes that exist at that time, on each node made
//! afterwards ([`on_new_node`]). Pellet's top-role quirks in the EL classifier are not copied
//! (TASK-113). The role axioms behind a step (a sub-role, a sub-role chain) join the dependency set
//! of what it adds when the role box is tracing ([`RoleBox::with_tracing`]); over the top role
//! there is none, the built-in axioms being no part of the ontology.

use std::borrow::Cow;

use crate::kb::rbox::RoleBox;
use crate::reasoner::Unsupported;
use crate::tableau::completion::strategy::Completion;
use crate::tableau::depset::DepSet;
use crate::tableau::graph::NodeId;
use crate::tableau::label::Bucket;
use crate::terms::{RoleExpr, TermId, Terms};

/// How many terms closing a role box under its chains may add before it is called non-regular.
const CLOSURE_LIMIT: usize = 200_000;

/// How many roles, summed over the chains of the terms added, closing may intern before the box is
/// called non-regular: a chain that grows on every step makes few terms but each one longer, and
/// the sum of their lengths (not their number) is what fills the memory.
const CLOSURE_ROLES_LIMIT: usize = 4_000_000;

/// What `all(chain, C)` does at a node: to each neighbour over a role at or below the first of
/// the pair, add `all(rest, C)` (just `C` when `rest` is empty). The pairs are the chain itself
/// and, for each sub-role chain `a o tail <= first`, `a` with `tail o rest`. The third part is
/// that sub-role chain (none for the chain itself), which a tracing box explains with
/// [`RoleBox::why_chain`].
pub fn steps<'a>(
    roles: &'a RoleBox,
    chain: &'a [RoleExpr],
) -> impl Iterator<Item = (RoleExpr, Cow<'a, [RoleExpr]>, Option<&'a [RoleExpr]>)> {
    let (&first, rest) = chain.split_first().expect("a chain has a role");
    let own = std::iter::once((first, Cow::Borrowed(rest), None));
    let below = roles.sub_role_chains(first).iter().map(move |sub| {
        let (&a, tail) = sub.split_first().expect("a sub-role chain has roles");
        let after = if rest.is_empty() {
            Cow::Borrowed(tail)
        } else {
            Cow::Owned([tail, rest].concat())
        };
        (a, after, Some(&sub[..]))
    });
    own.chain(below)
}

/// Intern every restriction the rule can derive from the `all` terms from index `*closed` on
/// (and, in turn, from those), and advance `*closed` past them: the terms before it were closed
/// by an earlier call with the same role box. A chain that keeps producing new ones (a role box
/// that is not regular) is declined. `over_top` is set if one of the restrictions looked at has
/// a step over the top role.
pub fn close_under_chains(
    terms: &mut Terms,
    roles: &RoleBox,
    closed: &mut usize,
    over_top: &mut bool,
) -> Result<(), Unsupported> {
    let start = terms.len();
    let mut role_count = 0;
    while *closed < terms.len() {
        let end = terms.len();
        for (chain, filler) in terms.universals_from(*closed) {
            for (over, rest, _) in steps(roles, &chain) {
                *over_top |= roles.is_top(over);
                role_count += rest.len();
                terms.all_chain(&rest, filler);
            }
            if role_count > CLOSURE_ROLES_LIMIT {
                return Err(Unsupported::new("role chains that are not regular"));
            }
        }
        *closed = end;
        if terms.len() - start > CLOSURE_LIMIT {
            return Err(Unsupported::new("role chains that are not regular"));
        }
    }
    Ok(())
}

/// What a universal restriction puts on the neighbours over `over`: `concept`, if `whole` the
/// filler itself, and the role axioms that make `over` the role to look at.
struct Consequence {
    over: RoleExpr,
    whole: bool,
    concept: TermId,
    why: DepSet,
}

/// What a universal restriction over `chain` puts on a neighbour over each role: the pairs of
/// [`steps`] with the restriction looked up.
fn consequences(c: &Completion<'_>, chain: &[RoleExpr], filler: TermId) -> Vec<Consequence> {
    consequences_where(c, chain, filler, |_, _| true)
}

/// [`consequences`] of the steps for which `keep(over, whole)` holds, the others not looked up
/// (the lookup in the term arena is what a node with many restrictions spends its time on).
fn consequences_where(
    c: &Completion<'_>,
    chain: &[RoleExpr],
    filler: TermId,
    keep: impl Fn(RoleExpr, bool) -> bool,
) -> Vec<Consequence> {
    steps(c.roles(), chain)
        .filter(|(over, rest, _)| keep(*over, rest.is_empty()))
        .map(|(over, rest, sub_chain)| {
            let concept = c
                .terms()
                .find_universal(&rest, filler)
                .expect("close_under_chains interned it");
            // The step through a sub-role chain holds by that chain's axiom, and by the
            // sub-roles that lead up from it to the role of the restriction.
            let why =
                sub_chain.map_or_else(DepSet::empty, |sub| c.roles().why_chain(chain[0], sub));
            Consequence {
                over,
                whole: rest.is_empty(),
                concept,
                why,
            }
        })
        .collect()
}

/// A concept was added to `node`: apply it if it is a universal restriction.
pub fn on_new_type(c: &mut Completion<'_>, node: NodeId, concept: TermId) {
    if let Some((chain, filler)) = c.terms().universal(concept) {
        let ds = c
            .graph()
            .node(node)
            .depends(concept)
            .expect("a concept just added has a set")
            .clone();
        apply(c, node, chain, filler, &ds);
    }
}

/// `applyAllValues(x, av, ds)`: put what `all(chain, filler)` leaves on every neighbour of `x`
/// over the first role of each step.
fn apply(c: &mut Completion<'_>, x: NodeId, chain: &[RoleExpr], filler: TermId, ds: &DepSet) {
    // A step over a role the node has no neighbour for adds nothing.
    let has_neighbor = |over, _| {
        c.roles().is_top(over)
            || c.graph()
                .r_neighbor_edges(c.roles(), x, over)
                .next()
                .is_some()
    };
    for Consequence {
        over,
        whole,
        concept,
        why,
    } in consequences_where(c, chain, filler, has_neighbor)
    {
        let targets: Vec<_> = if c.roles().is_top(over) {
            // Every individual is a top-neighbour; no edge is involved.
            live_individuals(c)
                .map(|y| (y, DepSet::independent()))
                .collect()
        } else {
            c.graph()
                .r_neighbor_ends(c.roles(), x, over)
                .map(|(e, y)| (y, c.graph().neighbor_edge_ds(c.roles(), x, e, over)))
                .collect()
        };
        for (y, edge_ds) in targets {
            // An earlier addition can have merged `y` away (its edges are on what it was merged
            // into, which gets the restriction from the moved edge) or merged `x` away.
            if !c.graph().node(y).is_live() {
                continue;
            }
            // What is left of a chain only goes on to individuals.
            if whole || c.graph().node(y).is_individual() {
                c.add_type(y, concept, ds.union(&edge_ds).union(&why));
            }
            if !c.graph().node(x).is_live() {
                return;
            }
        }
    }
}

/// An edge from `x` to `y` was added: apply every universal restriction of each end that
/// covers it (Pellet `applyAllValues(subj, pred, obj, ds)`, for the edge and its inverse).
pub fn on_new_edge(c: &mut Completion<'_>, x: NodeId, role: RoleExpr, y: NodeId, ds: &DepSet) {
    along_edge(c, x, role, y, ds);
    if c.graph().node(y).is_individual() {
        along_edge(c, y, role.inverse(), x, ds);
    }
}

/// The restrictions of `subj` that reach `obj` over an edge labelled `pred`.
fn along_edge(c: &mut Completion<'_>, subj: NodeId, pred: RoleExpr, obj: NodeId, ds: &DepSet) {
    // The first end's additions may have merged an end of the edge away.
    if !c.graph().node(subj).is_live() || !c.graph().node(obj).is_live() {
        return;
    }
    // Adding to `obj` may add to `subj` (a self edge), so the bucket is re-read each time.
    let mut i = 0;
    while let Some(&av) = c.graph().node(subj).label().bucket(Bucket::All).get(i) {
        i += 1;
        let (chain, filler) = c
            .terms()
            .universal(av)
            .expect("the all bucket holds universal restrictions");
        // A plain restriction over a role that the edge's role is not below reaches nothing:
        // most of a node's restrictions are over other roles (GO has thousands), so say so
        // before the steps are made and the dependency looked up.
        if let [over] = *chain {
            if c.roles().sub_role_chains(over).is_empty()
                && (c.roles().is_top(over) || !c.roles().is_sub_role_of(pred, over))
            {
                continue;
            }
        }
        let av_ds = c.graph().node(subj).dependency(av);
        let obj_is_individual = c.graph().node(obj).is_individual();
        // Over the top role every node was reached when the restriction arrived or the node
        // was made.
        let reaches = |over, whole| {
            !c.roles().is_top(over)
                && c.roles().is_sub_role_of(pred, over)
                && (whole || obj_is_individual)
        };
        for Consequence {
            over, concept, why, ..
        } in consequences_where(c, chain, filler, reaches)
        {
            let ds = ds.union(&av_ds).union(&why);
            c.add_type(obj, concept, ds.union(&c.roles().why_sub(pred, over)));
            // The addition can merge `obj` or `subj` away; the edge is then on the node they
            // went into, which has the restriction from its own new edge.
            if !c.graph().node(obj).is_live() || !c.graph().node(subj).is_live() {
                return;
            }
        }
    }
}

/// The individuals that are not merged away.
fn live_individuals<'c>(c: &'c Completion<'_>) -> impl Iterator<Item = NodeId> + 'c {
    c.graph().node_ids().filter(|&n| {
        let node = c.graph().node(n);
        node.is_individual() && node.is_live()
    })
}

/// A new node `x`: give it what the universal restrictions over the top role elsewhere put on
/// every individual. (Pellet does not; it only reaches the nodes that exist when the restriction
/// arrives, or that an edge joins to the restriction's node.)
pub fn on_new_node(c: &mut Completion<'_>, x: NodeId) {
    // Without a restriction over the top role there is nothing to look for, and looking takes
    // every node at every new one: an ontology may name the role only as a super-property.
    if !c.roles().has_top() || !c.universals_over_top {
        return;
    }
    let mut found: Vec<(TermId, DepSet)> = Vec::new();
    for n in live_individuals(c).filter(|&n| n != x) {
        for &av in c.graph().node(n).label().bucket(Bucket::All) {
            let (chain, filler) = c
                .terms()
                .universal(av)
                .expect("an all bucket holds universals");
            for Consequence { over, concept, .. } in consequences(c, chain, filler) {
                if c.roles().is_top(over) {
                    found.push((concept, c.graph().node(n).dependency(av)));
                }
            }
        }
    }
    for (concept, ds) in found {
        c.add_type(x, concept, ds);
        if !c.graph().node(x).is_live() {
            return;
        }
    }
}

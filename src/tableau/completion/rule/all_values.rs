//! `AllValuesRule`: the universal restriction `all(s, C)` at a node puts `C` on each of its
//! `s`-neighbours (edges seen from either end, so inverse roles need nothing more), and, for each
//! transitive role `t` below `s`, `all(t, C)` on its `t`-neighbours.
//!
//! It runs when either side is new: from [`Completion::add_type`] when the restriction arrives
//! ([`on_new_type`]) and from [`Completion::add_edge`] when an edge arrives ([`on_new_edge`]).
//! Pellet also re-runs it on every node after a restore; the undo trail makes that
//! unnecessary, because a restore returns to a state the rule had already closed over.
//!
//! Transitivity is Pellet's chain `t o t` in `getSubRoleChains`. The propagated `all(t, C)` is
//! looked up in the term arena, never created, so [`close_under_transitivity`] interns them
//! before the tableau runs. Role chains beyond `t o t` and the top object property are not
//! covered.

use crate::kb::rbox::RoleBox;
use crate::tableau::completion::strategy::Completion;
use crate::tableau::depset::DepSet;
use crate::tableau::graph::NodeId;
use crate::tableau::label::Bucket;
use crate::terms::{RoleExpr, Term, TermId, Terms};

/// Intern `all(t, C)` for every `all(s, C)` and transitive role `t` below `s`, the concepts the
/// rule propagates. Only the terms from index `*closed` on are looked at, and `*closed` is
/// advanced past those: the terms before it were closed by an earlier call with the same role
/// box (what is interned here is closed already, or by the next call).
pub fn close_under_transitivity(terms: &mut Terms, roles: &RoleBox, closed: &mut usize) {
    let end = terms.len();
    for (s, filler) in terms.all_restrictions_from(*closed) {
        for t in roles.transitive_sub_roles(s) {
            terms.all(t, filler);
        }
    }
    *closed = end;
}

/// What `all(role, filler)` puts on a neighbour over each role: `filler` over `role` itself and
/// `all(t, filler)` over each transitive role `t` below it.
fn consequences(c: &Completion<'_>, role: RoleExpr, filler: TermId) -> Vec<(RoleExpr, TermId)> {
    let carried = c.roles().transitive_sub_roles(role).map(|t| {
        let all = c
            .terms()
            .find_all(t, filler)
            .expect("close_under_transitivity interned it");
        (t, all)
    });
    std::iter::once((role, filler)).chain(carried).collect()
}
/// A concept was added to `node`: apply any universal restriction in it (looking through
/// conjunctions, which the graph has already split into the label).
pub fn on_new_type(c: &mut Completion<'_>, node: NodeId, concept: TermId) {
    match c.terms().get(concept) {
        Term::All(role, filler) => {
            let ds = c
                .graph()
                .node(node)
                .depends(concept)
                .expect("a concept just added has a set")
                .clone();
            apply(c, node, *role, *filler, &ds);
        }
        Term::And(conjuncts) => {
            for &conjunct in conjuncts.iter() {
                on_new_type(c, node, conjunct);
            }
        }
        _ => {}
    }
}

/// `applyAllValues(x, av, ds)`: put `filler` on every `role`-neighbour of `x`, and `all(t, filler)`
/// on every `t`-neighbour for the transitive roles `t` below `role`.
fn apply(c: &mut Completion<'_>, x: NodeId, role: RoleExpr, filler: TermId, ds: &DepSet) {
    for (over, concept) in consequences(c, role, filler) {
        let targets: Vec<_> = c
            .graph()
            .r_neighbor_edges(c.roles(), x, over)
            .map(|e| {
                let edge = c.graph().edge(e);
                (edge.neighbor(x).expect("incident edge"), edge.ds.clone())
            })
            .collect();
        for (y, edge_ds) in targets {
            c.add_type(y, concept, ds.union(&edge_ds));
            if c.graph().node(x).is_merged() {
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
    // Adding to `obj` may add to `subj` (a self edge), so the bucket is re-read each time.
    let mut i = 0;
    while let Some(&av) = c.graph().node(subj).label().bucket(Bucket::All).get(i) {
        i += 1;
        let Term::All(role, filler) = *c.terms().get(av) else {
            unreachable!("the all bucket holds universal restrictions")
        };
        let av_ds = c.graph().node(subj).dependency(av);
        for (over, concept) in consequences(c, role, filler) {
            if c.roles().is_sub_role_of(pred, over) {
                c.add_type(obj, concept, ds.union(&av_ds));
            }
        }
    }
}

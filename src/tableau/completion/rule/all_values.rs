//! `SimpleAllValuesRule`: the universal restriction `all(r, C)` at a node puts `C` on each of
//! its `r`-neighbours.
//!
//! It runs when either side is new: from [`Completion::add_type`] when the restriction arrives
//! ([`on_new_type`]) and from [`Completion::add_edge`] when an edge arrives ([`on_new_edge`]).
//! Pellet also re-runs it on every node after a restore; the undo trail makes that
//! unnecessary, because a restore returns to a state the rule had already closed over.
//!
//! Only the simple variant exists: no transitive roles or role chains (`AllValuesRule` with
//! `getTransitiveSubRoles`), which come with TASK-18, and no special case for the top object
//! property.

use crate::tableau::completion::strategy::Completion;
use crate::tableau::depset::DepSet;
use crate::tableau::graph::NodeId;
use crate::tableau::label::Bucket;
use crate::terms::{RoleExpr, Term, TermId};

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

/// `applyAllValues(x, av, ds)`: put `filler` on every `role`-neighbour of `x`.
fn apply(c: &mut Completion<'_>, x: NodeId, role: RoleExpr, filler: TermId, ds: &DepSet) {
    let targets: Vec<_> = c
        .graph()
        .r_neighbor_edges(c.roles(), x, role)
        .map(|e| {
            let edge = c.graph().edge(e);
            (edge.neighbor(x).expect("incident edge"), edge.ds.clone())
        })
        .collect();
    for (y, edge_ds) in targets {
        c.add_type(y, filler, ds.union(&edge_ds));
        if c.graph().node(x).is_merged() {
            return;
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
        if c.roles().is_sub_role_of(pred, role) {
            let av_ds = c
                .graph()
                .node(subj)
                .depends(av)
                .expect("in the label")
                .clone();
            c.add_type(obj, filler, ds.union(&av_ds));
        }
    }
}

//! What a role's characteristics ask of the nodes and edges around it: `SelfRule`, the
//! self edges of reflexive roles (`applyUniversalRestrictions`), and the clashes of Pellet's
//! `checkReflexivitySymmetry` and `applyDisjointness`.
//!
//! None of these is swept over the nodes. Like Pellet they run when the fact they react to
//! arrives: a `self(r)` concept ([`on_new_type`], Pellet's `addType` and `SelfRule`), a fresh
//! node ([`apply_universal_restrictions`]) or an edge ([`on_new_edge`]).
//!
//! Where this differs from Pellet, in the sound direction: a self edge over a sub-role of `r`
//! counts against `not(self(r))` (Pellet looks at the edges and concepts of `r` itself), and the
//! clash of `not(self(r))` with an existing self edge depends on the concept as well as the
//! edge (Pellet's depends on the edge only).

use crate::tableau::clash::{Clash, ClashKind};
use crate::tableau::completion::strategy::Completion;
use crate::tableau::depset::DepSet;
use crate::tableau::graph::NodeId;
use crate::terms::{RoleExpr, Term, TermId};

/// `concept` was added to `node`: a `self(r)` makes the edge `node -r-> node` (Pellet
/// `SelfRule` and `addType`); a `not(self(r))` clashes with a self edge it already has.
pub fn on_new_type(c: &mut Completion<'_>, node: NodeId, concept: TermId) {
    match *c.terms().get(concept) {
        Term::SelfRestriction(role) => {
            let ds = c.graph().node(node).dependency(concept);
            c.add_edge(node, role, node, ds);
        }
        Term::Not(inner) => {
            if let Term::SelfRestriction(role) = *c.terms().get(inner) {
                let ds = c.graph().node(node).dependency(concept);
                clash_with_self_edge(c, node, role, &ds);
            }
        }
        _ => {}
    }
}

/// A `not(self(role))` at `node`, with dependency `ds`, against the self edges it has.
fn clash_with_self_edge(c: &mut Completion<'_>, node: NodeId, role: RoleExpr, ds: &DepSet) {
    let graph = c.graph();
    let clash = graph.edges_to(node, node).find_map(|e| {
        let edge = graph.edge(e);
        // A self edge is its own inverse, so it counts from either end.
        let roles = c.roles();
        let why = [edge.role, edge.role.inverse()]
            .into_iter()
            .find(|&r| roles.is_sub_role_of(r, role))
            .map(|r| roles.why_sub(r, role))?;
        Some(ds.union(&edge.ds).union(&why))
    });
    if let Some(ds) = clash {
        c.graph_mut().set_clash(Clash::unexplained(node, ds));
    }
}

/// A new node: the self edge of every reflexive role (Pellet `applyUniversalRestrictions`).
/// Beyond Pellet, which only uses the asserted ones, the roles above a reflexive role and those
/// a chain of reflexive roles entails are included (TASK-162, `RoleBox::entailed_reflexive_roles`).
pub fn apply_universal_restrictions(c: &mut Completion<'_>, node: NodeId) {
    for &role in c.roles().entailed_reflexive_roles() {
        let role = RoleExpr::Named(role);
        let ds = DepSet::independent().union(&c.roles().why_reflexive(role));
        c.add_edge(node, role, node, ds);
        if c.graph().node(node).is_merged() || c.is_closed() {
            return;
        }
    }
}

/// An edge `from -role-> to` was added (the edge restrictions of Pellet's
/// `applyPropertyRestrictions` that follow the all-values rule), seen from both ends.
pub fn on_new_edge(c: &mut Completion<'_>, from: NodeId, role: RoleExpr, to: NodeId, ds: &DepSet) {
    for (subj, pred, obj) in [(from, role, to), (to, role.inverse(), from)] {
        check_reflexivity_symmetry(c, subj, pred, obj, ds);
        if c.is_closed() {
            return;
        }
    }
}

/// `checkReflexivitySymmetry`: an asymmetric role with the edge in both directions, or a self
/// edge over an irreflexive role or against a `not(self(r))`.
fn check_reflexivity_symmetry(
    c: &mut Completion<'_>,
    subj: NodeId,
    pred: RoleExpr,
    obj: NodeId,
    ds: &DepSet,
) {
    let (roles, graph) = (c.roles(), c.graph());
    if roles.is_asymmetric(pred) {
        // Beyond Pellet, which only looks for a back edge below `pred` itself: the edge and its
        // back edge may be below different asymmetric super-roles, and the one edge may be below
        // both `s` and `inverse(s)` (TASK-139).
        for &s in roles.super_roles(pred) {
            if !roles.is_asymmetric(s) {
                continue;
            }
            let both_ways = roles.is_sub_role_of(pred, s.inverse());
            let back = if both_ways {
                None
            } else {
                graph
                    .r_successor_edges(roles, obj, s)
                    .find(|&e| graph.edge(e).to == subj)
            };
            if both_ways || back.is_some() {
                let mut ds = ds
                    .union(&roles.why_asymmetric(s))
                    .union(&roles.why_sub(pred, s));
                match back {
                    Some(e) => {
                        ds = ds
                            .union(&graph.edge(e).ds)
                            .union(&roles.why_sub(graph.edge(e).role, s));
                    }
                    None => ds = ds.union(&roles.why_sub(pred, s.inverse())),
                }
                c.graph_mut().set_clash(Clash::unexplained(subj, ds));
                return;
            }
        }
    }
    if subj != obj {
        return;
    }
    if roles.is_irreflexive(pred) {
        let ds = ds.union(&roles.why_irreflexive(pred));
        c.graph_mut().set_clash(Clash::unexplained(subj, ds));
        return;
    }
    // The edge is a self edge over every super-role: `not(self(s))` for one of them clashes.
    for &s in roles.super_roles(pred) {
        let terms = c.terms();
        let hit = terms
            .find_self(s)
            .and_then(|own| terms.find_not(own))
            .and_then(|not_self| c.graph().node(subj).depends(not_self));
        if let Some(not_self_ds) = hit {
            let ds = ds.union(not_self_ds).union(&roles.why_sub(pred, s));
            c.graph_mut().set_clash(Clash::unexplained(subj, ds));
            return;
        }
    }
}

/// `applyDisjointness`, for the new edge `subj -pred-> obj` and, as Pellet calls it, for its
/// inverse seen from `obj`: another edge between the same two nodes over a role disjoint with
/// `pred` is a clash.
pub fn apply_disjointness(
    c: &mut Completion<'_>,
    subj: NodeId,
    pred: RoleExpr,
    obj: NodeId,
    ds: &DepSet,
) {
    let (roles, graph) = (c.roles(), c.graph());
    let disjoint = roles.disjoint_roles(pred);
    if disjoint.is_empty() {
        return;
    }
    let other = graph
        .edges_to(subj, obj)
        .find(|&e| disjoint.contains(&graph.edge(e).role));
    if let Some(e) = other {
        let edge = graph.edge(e);
        let kind = ClashKind::DisjointProps(pred.role(), edge.role.role());
        let ds = ds
            .union(&edge.ds)
            .union(&roles.why_disjoint(pred, edge.role));
        c.graph_mut().set_clash(Clash::new(subj, kind, ds));
    }
}

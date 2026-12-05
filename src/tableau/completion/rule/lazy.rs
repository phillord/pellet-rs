//! The lazy rules ([`LazyRules`], TASK-188 and TASK-276). Like the all-values rule they run as
//! things arrive: a class or marker at a node gives markers to its neighbours
//! ([`on_new_type`], [`along_edge`]), and a node with a marker and the rule's condition gets what
//! the rule gives.

use crate::kb::lazy::LazyRules;
use crate::tableau::completion::strategy::Completion;
use crate::tableau::depset::DepSet;
use crate::tableau::graph::{Graph, NodeId};
use crate::terms::TermId;

/// A type to add, found while the graph was borrowed.
type Found = Vec<(NodeId, TermId, DepSet)>;

/// `class` is now in the label of `node`: mark the neighbours, and apply the rules it completes.
pub fn on_new_type(c: &mut Completion<'_>, node: NodeId, class: TermId) {
    let rules = c.roles().lazy_rules();
    if rules.is_empty() || !c.graph().node(node).is_live() {
        return;
    }
    let mut found = Found::new();
    let graph = c.graph();
    let label = graph.node(node).label();
    let ds = || label.depends(class).expect("just added");
    for (e, subject, role) in graph.seen_by_neighbours(node) {
        for &marker in rules.gives(role, class) {
            let subject_node = graph.node(subject);
            if subject_node.is_live() && !subject_node.has_type(marker) {
                found.push((subject, marker, graph.edge(e).ds.union(ds())));
            }
        }
    }
    // `class` as the marker of a rule.
    for rule in rules.waiting(class) {
        match rule.when {
            None => found.push((node, rule.then, ds().clone())),
            Some(when) => {
                if let Some(condition) = label.depends(when) {
                    found.push((node, rule.then, ds().union(condition)));
                }
            }
        }
    }
    // `class` as the condition of a rule: the markers are among the node's types.
    if rules.is_condition(class) {
        for marker in label.types() {
            for rule in rules.waiting(marker) {
                if rule.when == Some(class) {
                    let marked = label.depends(marker).expect("in the label");
                    found.push((node, rule.then, ds().union(marked)));
                }
            }
        }
    }
    add(c, found);
}

/// Put in `out` the markers `subject` gets over a new edge to `neighbour`, which `subject` sees
/// as `role`.
pub fn along_edge(
    c: &Completion<'_>,
    subject: NodeId,
    role: crate::terms::RoleExpr,
    neighbour: NodeId,
    edge_ds: &DepSet,
    out: &mut Found,
) {
    let rules = c.roles().lazy_rules();
    if !rules.watches(role) {
        return;
    }
    let label = c.graph().node(neighbour).label();
    for class in label.types() {
        for &marker in rules.gives(role, class) {
            let ds = label.depends(class).expect("in the label");
            out.push((subject, marker, edge_ds.union(ds)));
        }
    }
}

/// Whether a marker can cross an edge of `x`, either way. A node left unexpanded because the
/// cache knows its concept has none of what the concept entails but does not name, which a
/// neighbour may be waiting for, and does not apply its own rules for what the neighbour has.
pub fn may_cross(graph: &Graph, rules: &LazyRules, x: NodeId) -> bool {
    !rules.is_empty()
        && graph
            .seen_by_neighbours(x)
            .any(|(_, _, role)| rules.watches(role) || rules.watches(role.inverse()))
}

fn add(c: &mut Completion<'_>, found: Found) {
    for (node, class, ds) in found {
        // An earlier addition can have merged the node away; what it went into got its types.
        if c.graph().node(node).is_live() {
            c.add_type(node, class, ds);
        }
    }
}

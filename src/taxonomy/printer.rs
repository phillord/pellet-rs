//! Taxonomy printers (Pellet `taxonomy.printer`).
//!
//! [`tree`] is Pellet's `TreeTaxonomyPrinter` format. [`tsv`] is the
//! normalised oracle format of `oracle/PelletTsv.java`, for diffing against
//! the oracle's output.

use super::Taxonomy;
use std::collections::BTreeSet;
use std::fmt::{Display, Write};
use std::hash::Hash;

/// Pellet's indented tree: a blank line, the tree from top with each node's
/// equivalents joined by ` = ` and sorted, children sorted and indented by
/// three spaces, then a blank line. A node with several parents is printed
/// under each. The bottom node is printed last, only if it has equivalents
/// (unsatisfiable classes).
pub fn tree<T: Clone + Eq + Hash + Ord + Display>(taxonomy: &Taxonomy<T>) -> String {
    let mut out = String::from("\n");
    tree_node(taxonomy, taxonomy.top(), " ", &mut out);
    let bottom = taxonomy.node(taxonomy.bottom());
    if bottom.equivalents().len() > 1 {
        print_line(&mut out, " ", bottom.equivalents());
    }
    out.push('\n');
    out
}

fn print_line<T: Ord + Display>(out: &mut String, indent: &str, elements: &[T]) {
    let sorted: BTreeSet<&T> = elements.iter().collect();
    let names: Vec<String> = sorted.iter().map(|t| t.to_string()).collect();
    writeln!(out, "{indent}{}", names.join(" = ")).unwrap();
}

fn tree_node<T: Clone + Eq + Hash + Ord + Display>(
    taxonomy: &Taxonomy<T>,
    id: super::NodeId,
    indent: &str,
    out: &mut String,
) {
    if id == taxonomy.bottom() {
        return;
    }
    let node = taxonomy.node(id);
    print_line(out, indent, node.equivalents());
    // Children ordered by their sorted element sets, as Pellet does.
    let mut by_set: Vec<(Vec<&T>, super::NodeId)> = taxonomy
        .subs(node.name(), true)
        .into_iter()
        .map(|sub| {
            let mut elements: Vec<&T> = taxonomy.node(sub).equivalents().iter().collect();
            elements.sort();
            (elements, sub)
        })
        .collect();
    by_set.sort();
    let child_indent = format!("{indent}   ");
    for (_, sub) in by_set {
        tree_node(taxonomy, sub, &child_indent, out);
    }
}

/// The oracle TSV (see `oracle/PelletTsv.java`) for a consistent ontology:
/// `consistent TAB true`, then `unsat` lines (elements equivalent to bottom),
/// then `sub TAB a TAB b` for every satisfiable `a` and every `b` that is a
/// strict or equivalent super of it other than `a` and bottom. Sections in
/// that order, lines sorted bytewise within each. `iri` renders an element.
/// Individual `type` lines are not produced here.
pub fn tsv<T: Clone + Eq + Hash + Ord>(
    taxonomy: &Taxonomy<T>,
    iri: impl Fn(&T) -> String,
) -> String {
    let bottom = taxonomy.node(taxonomy.bottom());
    let mut unsat: Vec<String> = Vec::new();
    let mut sub: Vec<String> = Vec::new();
    for id in taxonomy.nodes() {
        let node = taxonomy.node(id);
        if id == taxonomy.bottom() {
            continue;
        }
        for a in node.equivalents() {
            let a_iri = iri(a);
            let mut supers = taxonomy.flattened_supers(a, false);
            supers.extend(taxonomy.equivalents(a));
            for b in supers.iter().filter(|b| !bottom.equivalents().contains(b)) {
                sub.push(format!("sub\t{a_iri}\t{}", iri(b)));
            }
        }
    }
    for t in bottom.equivalents().iter().skip(1) {
        unsat.push(format!("unsat\t{}", iri(t)));
    }
    unsat.sort();
    sub.sort();
    let mut out = String::from("consistent\ttrue\n");
    for line in unsat.iter().chain(&sub) {
        out.push_str(line);
        out.push('\n');
    }
    out
}

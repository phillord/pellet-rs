//! Taxonomy printers (Pellet `taxonomy.printer`).
//!
//! [`tree`] is Pellet's `TreeTaxonomyPrinter` format. [`tsv`] is the
//! normalised gold standard format of `gold-standard/PelletTsv.java`, for diffing against
//! the gold standard's output.

use super::Taxonomy;
use std::fmt::{Display, Write};
use std::hash::Hash;

/// Pellet's indented tree: a blank line, the tree from top with each node's
/// equivalents joined by ` = ` and sorted, children sorted and indented by
/// three spaces, then a blank line. A node with several parents is printed
/// under each. The bottom node is printed last, only if it has equivalents
/// (unsatisfiable classes).
pub fn tree<T: Clone + Eq + Hash + Ord + Display>(taxonomy: &Taxonomy<T>) -> String {
    tree_with(taxonomy, |t| t.to_string())
}

/// [`tree`] for elements that render through `name` (and are ordered by their rendering).
pub fn tree_with<T: Clone + Eq + Hash + Ord>(
    taxonomy: &Taxonomy<T>,
    name: impl Fn(&T) -> String,
) -> String {
    tree_annotated(taxonomy, name, |_| String::new())
}

/// [`tree_with`] where `annotate` gives text appended to each node's line (Pellet's
/// `ClassTreePrinter` appends ` - (instances)` after `realize`). The bottom node is not annotated.
pub fn tree_annotated<T: Clone + Eq + Hash + Ord>(
    taxonomy: &Taxonomy<T>,
    name: impl Fn(&T) -> String,
    annotate: impl Fn(&T) -> String,
) -> String {
    let mut out = String::from("\n");
    tree_nodes(taxonomy, &name, &annotate, taxonomy.top(), &mut out);
    let bottom = taxonomy.node(taxonomy.bottom());
    if bottom.equivalents().len() > 1 {
        print_line(&mut out, " ", &sorted_names(bottom.equivalents(), &name));
    }
    out.push('\n');
    out
}

fn sorted_names<T>(elements: &[T], name: &impl Fn(&T) -> String) -> Vec<String> {
    let mut names: Vec<String> = elements.iter().map(name).collect();
    names.sort();
    names.dedup();
    names
}

fn print_line(out: &mut String, indent: &str, names: &[String]) {
    writeln!(out, "{indent}{}", names.join(" = ")).unwrap();
}

/// Print the tree below `top` depth first, with an explicit stack: a chain of
/// subclasses may be far deeper than the thread stack allows recursion.
fn tree_nodes<T: Clone + Eq + Hash + Ord>(
    taxonomy: &Taxonomy<T>,
    name: &impl Fn(&T) -> String,
    annotate: &impl Fn(&T) -> String,
    top: super::NodeId,
    out: &mut String,
) {
    let mut pending = vec![(top, 0)];
    while let Some((id, depth)) = pending.pop() {
        if id == taxonomy.bottom() {
            continue;
        }
        let node = taxonomy.node(id);
        let indent = " ".repeat(1 + 3 * depth);
        let mut line = sorted_names(node.equivalents(), name).join(" = ");
        line.push_str(&annotate(node.name()));
        writeln!(out, "{indent}{line}").unwrap();
        // Children ordered by their sorted element names, as Pellet does.
        let mut by_names: Vec<(Vec<String>, super::NodeId)> = taxonomy
            .subs(node.name(), true)
            .into_iter()
            .map(|sub| (sorted_names(taxonomy.node(sub).equivalents(), name), sub))
            .collect();
        by_names.sort();
        // Popped last-first, so the first child is printed first.
        pending.extend(by_names.into_iter().rev().map(|(_, sub)| (sub, depth + 1)));
    }
}

/// The gold standard TSV (see `gold-standard/PelletTsv.java`) for a consistent ontology:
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

//! Data property axioms that need no data ranges, through the public reasoner (TASK-22): disjoint
//! data properties, from ontology text to an answer. A data property with `rdfs:Literal` as range
//! is a role over unconstrained literals, and disjoint data properties are disjoint roles.

mod common;

use horned_owl::io::{ofn, ParserConfiguration};
use horned_owl::model::{Build, RcStr};
use pellet::reasoner::{GoldStandardAdapter, Ontology, Reasoner};

const NS: &str = "http://example.org/t#";

fn parse(body: &str) -> Ontology {
    let text = format!("Prefix(:=<{NS}>)\nOntology(<http://example.org/t>\n{body}\n)");
    ofn::reader::read(
        &mut text.as_bytes(),
        ParserConfiguration::new(Build::<RcStr>::new()),
    )
    .unwrap()
    .0
}

fn unsat(body: &str, class: &str) -> bool {
    GoldStandardAdapter::default()
        .is_unsatisfiable(&parse(body), &format!("{NS}{class}"))
        .unwrap()
}

#[test]
fn disjoint_data_properties_cannot_share_a_value() {
    let both = "SubClassOf(:A DataMinCardinality(1 :p)) SubClassOf(:A DataMinCardinality(1 :q))";
    // Two values, one for each property.
    assert!(!unsat(
        &format!("{both} DisjointDataProperties(:p :q)"),
        "A"
    ));
    // A common functional super property gives one value to both.
    let shared = "SubDataPropertyOf(:p :r) SubDataPropertyOf(:q :r) FunctionalDataProperty(:r)";
    assert!(!unsat(&format!("{both} {shared}"), "A"));
    assert!(unsat(
        &format!("{both} {shared} DisjointDataProperties(:p :q)"),
        "A"
    ));
    // A data property is not disjoint with itself, or with its sub property.
    assert!(unsat(
        "SubClassOf(:A DataMinCardinality(1 :p)) SubDataPropertyOf(:p :q) \
         DisjointDataProperties(:p :q)",
        "A"
    ));
    assert!(!unsat(
        "SubClassOf(:A DataMinCardinality(1 :p)) DisjointDataProperties(:q :r)",
        "A"
    ));
}

#[test]
fn disjointness_of_three_data_properties_is_pairwise() {
    let body = "SubClassOf(:A DataMinCardinality(1 :p)) SubDataPropertyOf(:p :r) \
                DisjointDataProperties(:q :r :s)";
    assert!(!unsat(body, "A"));
    assert!(unsat(&body.replace(":q :r :s", ":p :r :s"), "A"));
}

/// Two disjoint properties, each with a minimum over the same `n` values, need `2n` values
/// between them (TASK-315: the solver holds the inequalities as a clique for each minimum and
/// a bipartite block for the disjointness, not as the 2n^2 pairs).
fn disjoint_minimums(n: usize, values: usize) -> bool {
    let range = format!(
        "DatatypeRestriction(xsd:integer xsd:minInclusive \"1\"^^xsd:integer \
         xsd:maxInclusive \"{values}\"^^xsd:integer)"
    );
    let body = format!(
        "SubClassOf(:A DataMinCardinality({n} :p {range})) \
         SubClassOf(:A DataMinCardinality({n} :q {range})) DisjointDataProperties(:p :q)"
    );
    let text = format!(
        "Prefix(:=<{NS}>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
         Ontology(<http://example.org/t>\n{body}\n)"
    );
    let o = ofn::reader::read(
        &mut text.as_bytes(),
        ParserConfiguration::new(Build::<RcStr>::new()),
    )
    .unwrap()
    .0;
    GoldStandardAdapter::default()
        .is_unsatisfiable(&o, &format!("{NS}A"))
        .unwrap()
}

#[test]
fn disjoint_minimums_over_finite_ranges_are_counted_together() {
    // 2n values for the 2n successors: just enough, and one too few.
    assert!(!disjoint_minimums(500, 1000));
    assert!(disjoint_minimums(500, 999));
    // With 1500 values over only 1000 for each, the other property's values do not matter.
    assert!(!disjoint_minimums(1000, 2000));
    assert!(disjoint_minimums(1000, 1999));
}

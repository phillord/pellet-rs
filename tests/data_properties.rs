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

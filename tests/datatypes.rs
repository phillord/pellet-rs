//! Data ranges and data restrictions through the public reasoner (TASK-70): from ontology text
//! to an answer, with the tableau's literal nodes and data rules.

use horned_owl::io::{ofn, ParserConfiguration};
use horned_owl::model::{Build, RcStr};
use pellet::reasoner::{GoldStandardAdapter, Ontology, Reasoner};

const NS: &str = "http://example.org/t#";

fn parse(body: &str) -> Ontology {
    let text = format!(
        "Prefix(:=<{NS}>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
         Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\nPrefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\nOntology(<http://example.org/t>\n{body}\n)"
    );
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

fn consistent(body: &str) -> bool {
    GoldStandardAdapter::default()
        .is_consistent(&parse(body))
        .unwrap()
}

fn subclass(body: &str, sub: &str, sup: &str) -> bool {
    GoldStandardAdapter::default()
        .is_subclass_of(&parse(body), &format!("{NS}{sub}"), &format!("{NS}{sup}"))
        .unwrap()
}

fn declined(body: &str) -> bool {
    GoldStandardAdapter::default()
        .is_consistent(&parse(body))
        .is_err()
}

#[test]
fn some_values_from_a_range_needs_a_value_in_it() {
    assert!(!unsat(
        "SubClassOf(:A DataSomeValuesFrom(:p xsd:integer))",
        "A"
    ));
    assert!(unsat(
        "SubClassOf(:A DataSomeValuesFrom(:p DataIntersectionOf(xsd:integer xsd:string)))",
        "A"
    ));
    assert!(unsat(
        "SubClassOf(:A DataSomeValuesFrom(:p DataIntersectionOf(xsd:integer DataComplementOf(xsd:decimal))))",
        "A"
    ));
    assert!(!unsat(
        "SubClassOf(:A DataSomeValuesFrom(:p DataIntersectionOf(xsd:decimal DataComplementOf(xsd:integer))))",
        "A"
    ));
}

#[test]
fn universal_restrictions_and_ranges_meet_the_values() {
    let facet = "DatatypeRestriction(xsd:integer xsd:minInclusive \"5\"^^xsd:integer)";
    let low = "DatatypeRestriction(xsd:integer xsd:maxInclusive \"3\"^^xsd:integer)";
    let body = format!(
        "SubClassOf(:A DataSomeValuesFrom(:p {facet})) SubClassOf(:A DataAllValuesFrom(:p {low}))"
    );
    assert!(unsat(&body, "A"));
    // A data property range is a universal restriction on every value.
    let body = format!("SubClassOf(:A DataSomeValuesFrom(:p {facet})) DataPropertyRange(:p {low})");
    assert!(unsat(&body, "A"));
    let ok =
        format!("SubClassOf(:A DataSomeValuesFrom(:p {facet})) DataPropertyRange(:p xsd:integer)");
    assert!(!unsat(&ok, "A"));
}

#[test]
fn a_range_with_no_values_left_is_empty() {
    assert!(unsat(
        "SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer \
         xsd:minExclusive \"1\"^^xsd:integer xsd:maxExclusive \"2\"^^xsd:integer)))",
        "A"
    ));
    assert!(!unsat(
        "SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:decimal \
         xsd:minExclusive \"1\"^^xsd:integer xsd:maxExclusive \"2\"^^xsd:integer)))",
        "A"
    ));
    assert!(unsat(
        "SubClassOf(:A DataSomeValuesFrom(:p DataComplementOf(rdfs:Literal)))",
        "A"
    ));
}

#[test]
fn has_value_and_one_of() {
    let one = "\"1\"^^xsd:integer";
    assert!(!unsat(
        &format!("SubClassOf(:A DataHasValue(:p {one}))"),
        "A"
    ));
    // The value is not in the range of the property.
    assert!(unsat(
        &format!("SubClassOf(:A DataHasValue(:p {one})) DataPropertyRange(:p xsd:string)"),
        "A"
    ));
    // One value in two spellings, in a functional property, is one value.
    assert!(!unsat(
        "SubClassOf(:A DataHasValue(:p \"1\"^^xsd:integer)) SubClassOf(:A DataHasValue(:p \"1.0\"^^xsd:decimal)) \
         FunctionalDataProperty(:p)",
        "A"
    ));
    // Two values in a functional property.
    assert!(unsat(
        "SubClassOf(:A DataHasValue(:p \"1\"^^xsd:integer)) SubClassOf(:A DataHasValue(:p \"2\"^^xsd:integer)) \
         FunctionalDataProperty(:p)",
        "A"
    ));
    // `DataOneOf` choices.
    assert!(!unsat(
        "SubClassOf(:A DataSomeValuesFrom(:p DataOneOf(\"1\"^^xsd:integer \"2\"^^xsd:integer))) \
         SubClassOf(:A DataAllValuesFrom(:p DataOneOf(\"2\"^^xsd:integer \"3\"^^xsd:integer)))",
        "A"
    ));
    assert!(unsat(
        "SubClassOf(:A DataSomeValuesFrom(:p DataOneOf(\"1\"^^xsd:integer \"2\"^^xsd:integer))) \
         SubClassOf(:A DataAllValuesFrom(:p DataOneOf(\"3\"^^xsd:integer \"4\"^^xsd:integer)))",
        "A"
    ));
}

#[test]
fn cardinalities_count_the_values_of_the_range() {
    let small = "DatatypeRestriction(xsd:integer xsd:minInclusive \"1\"^^xsd:integer xsd:maxInclusive \"3\"^^xsd:integer)";
    // Three values fit, four do not.
    assert!(!unsat(
        &format!("SubClassOf(:A DataMinCardinality(3 :p {small}))"),
        "A"
    ));
    assert!(unsat(
        &format!("SubClassOf(:A DataMinCardinality(4 :p {small}))"),
        "A"
    ));
    // The range from a universal restriction is counted too.
    assert!(unsat(
        &format!(
            "SubClassOf(:A DataMinCardinality(4 :p)) SubClassOf(:A DataAllValuesFrom(:p {small}))"
        ),
        "A"
    ));
    assert!(unsat(
        &format!("SubClassOf(:A DataMinCardinality(4 :p)) DataPropertyRange(:p {small})"),
        "A"
    ));
    // Max cardinality merges values, which have to agree.
    assert!(!unsat(
        &format!("SubClassOf(:A DataMinCardinality(3 :p {small})) SubClassOf(:A DataMaxCardinality(3 :p))"),
        "A"
    ));
    assert!(unsat(
        &format!("SubClassOf(:A DataMinCardinality(3 :p {small})) SubClassOf(:A DataMaxCardinality(2 :p))"),
        "A"
    ));
    // Booleans and strings.
    assert!(unsat(
        "SubClassOf(:A DataMinCardinality(3 :p xsd:boolean))",
        "A"
    ));
    assert!(!unsat(
        "SubClassOf(:A DataMinCardinality(2 :p xsd:boolean))",
        "A"
    ));
    assert!(!unsat(
        "SubClassOf(:A DataMinCardinality(100 :p xsd:string))",
        "A"
    ));
}

#[test]
fn disjoint_data_properties_need_different_values() {
    let small = "DatatypeRestriction(xsd:integer xsd:minInclusive \"1\"^^xsd:integer xsd:maxInclusive \"1\"^^xsd:integer)";
    let both = format!(
        "SubClassOf(:A DataSomeValuesFrom(:p {small})) SubClassOf(:A DataSomeValuesFrom(:q {small}))"
    );
    assert!(!unsat(&both, "A"));
    assert!(unsat(&format!("{both} DisjointDataProperties(:p :q)"), "A"));
    let wider = "DatatypeRestriction(xsd:integer xsd:minInclusive \"1\"^^xsd:integer xsd:maxInclusive \"2\"^^xsd:integer)";
    let body = format!(
        "SubClassOf(:A DataSomeValuesFrom(:p {wider})) SubClassOf(:A DataSomeValuesFrom(:q {small})) \
         DisjointDataProperties(:p :q)"
    );
    assert!(!unsat(&body, "A"));
}

#[test]
fn subsumption_between_data_restrictions() {
    let body = "SubClassOf(:A DataSomeValuesFrom(:p xsd:byte)) \
                EquivalentClasses(:B DataSomeValuesFrom(:p xsd:integer)) \
                EquivalentClasses(:C DataAllValuesFrom(:p xsd:integer))";
    assert!(subclass(body, "A", "B"));
    assert!(!subclass(body, "B", "A"));
    assert!(!subclass(body, "A", "C"));
    let body = "SubClassOf(:A DataAllValuesFrom(:p xsd:byte)) \
                EquivalentClasses(:C DataAllValuesFrom(:p xsd:integer))";
    assert!(!subclass(body, "C", "A"));
    assert!(subclass(body, "A", "C"));
}

#[test]
fn data_assertions_are_values_of_the_individual() {
    let base = "ClassAssertion(:A :i) DataPropertyAssertion(:p :i \"5\"^^xsd:integer)";
    assert!(consistent(base));
    assert!(consistent(&format!(
        "{base} SubClassOf(:A DataAllValuesFrom(:p xsd:integer))"
    )));
    assert!(!consistent(&format!(
        "{base} SubClassOf(:A DataAllValuesFrom(:p xsd:string))"
    )));
    assert!(!consistent(&format!(
        "{base} FunctionalDataProperty(:p) DataPropertyAssertion(:p :i \"6\"^^xsd:integer)"
    )));
    assert!(consistent(&format!(
        "{base} FunctionalDataProperty(:p) DataPropertyAssertion(:p :i \"5.0\"^^xsd:decimal)"
    )));
    // Negative assertions.
    assert!(!consistent(&format!(
        "{base} NegativeDataPropertyAssertion(:p :i \"5\"^^xsd:integer)"
    )));
    assert!(consistent(&format!(
        "{base} NegativeDataPropertyAssertion(:p :i \"6\"^^xsd:integer)"
    )));
    // A cardinality of the individual.
    assert!(!consistent(&format!(
        "{base} SubClassOf(:A DataMaxCardinality(0 :p))"
    )));
    assert!(!consistent(&format!(
        "{base} DataPropertyAssertion(:p :i \"6\"^^xsd:integer) SubClassOf(:A DataMaxCardinality(1 :p))"
    )));
}

#[test]
fn unsupported_datatypes_and_invalid_literals_are_declined() {
    assert!(declined("SubClassOf(:A DataSomeValuesFrom(:p xsd:float))"));
    assert!(declined(
        "SubClassOf(:A DataSomeValuesFrom(:p xsd:dateTime))"
    ));
    assert!(declined(
        "SubClassOf(:A DataHasValue(:p \"abc\"^^xsd:integer))"
    ));
    assert!(declined(
        "SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:string xsd:pattern \"a*\")))"
    ));
    assert!(declined(
        "SubClassOf(:A DataSomeValuesFrom(:p <http://example.org/t#mine>))"
    ));
    assert!(declined("DatatypeDefinition(:mine xsd:integer)"));
}

#[test]
fn owl_real_and_rational() {
    assert!(!unsat(
        "SubClassOf(:A DataSomeValuesFrom(:p DataIntersectionOf(owl:rational DataComplementOf(xsd:decimal))))",
        "A"
    ));
    assert!(!unsat(
        "SubClassOf(:A DataHasValue(:p \"1/3\"^^owl:rational))",
        "A"
    ));
    assert!(unsat(
        "SubClassOf(:A DataHasValue(:p \"1/3\"^^owl:rational)) DataPropertyRange(:p xsd:decimal)",
        "A"
    ));
    assert!(!unsat(
        "SubClassOf(:A DataHasValue(:p \"1/2\"^^owl:rational)) DataPropertyRange(:p xsd:decimal)",
        "A"
    ));
}

/// `gold-standard/datatype-repros`: where Pellet answers wrongly. The answers here are the
/// entailed ones; Pellet's are in the comments (see docs/architecture.md, 15.4).
fn repro(file: &str) -> Ontology {
    let path = format!(
        "{}/gold-standard/datatype-repros/{file}.ofn",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(path).unwrap();
    ofn::reader::read(
        &mut text.as_bytes(),
        ParserConfiguration::new(Build::<RcStr>::new()),
    )
    .unwrap()
    .0
}

fn repro_unsat(file: &str, class: &str) -> bool {
    GoldStandardAdapter::default()
        .is_unsatisfiable(&repro(file), &format!("{NS}{class}"))
        .unwrap()
}

#[test]
fn where_pellet_is_wrong() {
    // Pellet merges the literals "a" and -2 of a functional property, as values of different
    // Java classes are not different there, and finds C3 satisfiable.
    assert!(repro_unsat(
        "functional-merges-values-of-different-types",
        "C3"
    ));
    // A boolean and its complement on one literal: Pellet finds C1 satisfiable.
    assert!(repro_unsat(
        "boolean-and-its-complement-on-one-literal",
        "C1"
    ));
    // xsd:nonNegativeInteger and owl:rational have different primitive datatypes in Pellet,
    // which finds C2 satisfiable.
    assert!(repro_unsat(
        "rational-and-integer-have-different-primitives",
        "C2"
    ));
    // Every individual has the value -2 of d1, so a negative assertion of it is inconsistent;
    // Pellet says consistent.
    assert!(!GoldStandardAdapter::default()
        .is_consistent(&repro("negative-assertion-after-one-of"))
        .unwrap());
}

//! Data ranges and data restrictions through the public reasoner (TASK-70): from ontology text
//! to an answer, with the tableau's literal nodes and data rules.

use horned_owl::io::{ofn, ParserConfiguration};
use horned_owl::model::{Build, RcStr};
use pellet::reasoner::{GoldStandardAdapter, Ontology, Reasoner};

const NS: &str = "http://example.org/t#";

fn parse(body: &str) -> Ontology {
    let text = format!(
        "Prefix(:=<{NS}>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
         Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\nPrefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\nPrefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\nOntology(<http://example.org/t>\n{body}\n)"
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
    assert!(declined("SubClassOf(:A DataSomeValuesFrom(:p xsd:double))"));
    assert!(declined(
        "SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:token xsd:length \"3\"^^xsd:integer)))"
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

fn some(range: &str) -> String {
    format!("SubClassOf(:A DataSomeValuesFrom(:p {range}))")
}

#[test]
fn the_string_types_nest() {
    // Each type is a subtype of the one before it, and each has strings that are not in the next.
    let chain = [
        "xsd:string",
        "xsd:normalizedString",
        "xsd:token",
        "xsd:NMTOKEN",
        "xsd:Name",
        "xsd:NCName",
        "xsd:language",
    ];
    for pair in chain.windows(2) {
        let (wide, narrow) = (pair[0], pair[1]);
        let body = format!(
            "SubClassOf(:A DataSomeValuesFrom(:p {narrow})) DataPropertyRange(:p DataComplementOf({wide}))"
        );
        assert!(unsat(&body, "A"), "{narrow} in {wide}");
        let body = some(&format!(
            "DataIntersectionOf({wide} DataComplementOf({narrow}))"
        ));
        assert!(!unsat(&body, "A"), "{wide} not in {narrow}");
        let body = some(&format!(
            "DataIntersectionOf({narrow} DataComplementOf({wide}))"
        ));
        assert!(unsat(&body, "A"), "{narrow} less {wide}");
    }
    // A plain literal with a language tag is no string of any of them.
    assert!(unsat(
        &some("DataIntersectionOf(rdf:PlainLiteral DataComplementOf(xsd:string) xsd:token)"),
        "A"
    ));
    assert!(!unsat(
        &some("DataIntersectionOf(rdf:PlainLiteral DataComplementOf(xsd:string))"),
        "A"
    ));
}

#[test]
fn string_values_are_in_their_types() {
    let has = |lit: &str, ty: &str| {
        format!(
            "SubClassOf(:A DataHasValue(:p \"{lit}\"^^{ty})) SubClassOf(:A DataAllValuesFrom(:p {ty}))"
        )
    };
    // A literal that is not in the lexical space of its datatype is declined.
    for (lit, ty, ok) in [
        ("abc", "xsd:NCName", true),
        ("a:b", "xsd:NCName", false),
        ("a:b", "xsd:Name", true),
        ("1a", "xsd:Name", false),
        ("1a", "xsd:NMTOKEN", true),
        ("a b", "xsd:NMTOKEN", false),
        ("en-GB", "xsd:language", true),
        ("toolongtag", "xsd:language", false),
        ("", "xsd:token", true),
    ] {
        assert_eq!(!declined(&has(lit, ty)), ok, "{lit} {ty}");
    }
    // White space is replaced or collapsed before the value is taken.
    assert!(!unsat(
        "SubClassOf(:A DataHasValue(:p \"a  b \"^^xsd:token)) DataPropertyRange(:p DataOneOf(\"a b\"^^xsd:string))",
        "A"
    ));
    assert!(unsat(
        "SubClassOf(:A DataHasValue(:p \"a\tb\"^^xsd:string)) DataPropertyRange(:p DataOneOf(\"a b\"^^xsd:string))",
        "A"
    ));
}

#[test]
fn dates_and_times() {
    let dt = |s: &str| format!("\"{s}\"^^xsd:dateTime");
    let after = |s: &str| {
        format!(
            "DatatypeRestriction(xsd:dateTime xsd:minExclusive {})",
            dt(s)
        )
    };
    let before = |s: &str| {
        format!(
            "DatatypeRestriction(xsd:dateTime xsd:maxExclusive {})",
            dt(s)
        )
    };
    // Between two moments, or none.
    let both =
        |lo: &str, hi: &str| some(&format!("DataIntersectionOf({} {})", after(lo), before(hi)));
    assert!(!unsat(
        &both("2000-01-01T00:00:00Z", "2000-01-01T00:00:01Z"),
        "A"
    ));
    assert!(unsat(
        &both("2000-01-01T00:00:00Z", "2000-01-01T00:00:00Z"),
        "A"
    ));
    assert!(unsat(
        &both("2000-01-02T00:00:00Z", "2000-01-01T00:00:00Z"),
        "A"
    ));
    // The same moment in two zones is one value.
    assert!(unsat(
        &format!(
            "SubClassOf(:A DataHasValue(:p {})) DataPropertyRange(:p DataComplementOf(DataOneOf({})))",
            dt("2000-01-01T12:00:00Z"),
            dt("2000-01-01T14:00:00+02:00")
        ),
        "A"
    ));
    // Without a zone it is another value.
    assert!(!unsat(
        &format!(
            "SubClassOf(:A DataHasValue(:p {})) DataPropertyRange(:p DataComplementOf(DataOneOf({})))",
            dt("2000-01-01T12:00:00Z"),
            dt("2000-01-01T12:00:00")
        ),
        "A"
    ));
    // A zoned and an unzoned time are compared only when fourteen hours apart.
    assert!(unsat(
        &format!(
            "SubClassOf(:A DataHasValue(:p {})) DataPropertyRange(:p {})",
            dt("2000-01-01T10:00:00"),
            after("2000-01-01T00:00:00Z")
        ),
        "A"
    ));
    assert!(!unsat(
        &format!(
            "SubClassOf(:A DataHasValue(:p {})) DataPropertyRange(:p {})",
            dt("2000-01-01T14:00:01"),
            after("2000-01-01T00:00:00Z")
        ),
        "A"
    ));
    // dateTimeStamp has a zone, a dateTime need not, and they are different from date.
    assert!(unsat(
        "SubClassOf(:A DataSomeValuesFrom(:p DataIntersectionOf(xsd:dateTimeStamp DataComplementOf(xsd:dateTime))))",
        "A"
    ));
    assert!(!unsat(
        "SubClassOf(:A DataSomeValuesFrom(:p DataIntersectionOf(xsd:dateTime DataComplementOf(xsd:dateTimeStamp))))",
        "A"
    ));
    assert!(unsat(
        "SubClassOf(:A DataSomeValuesFrom(:p DataIntersectionOf(xsd:dateTime xsd:date)))",
        "A"
    ));
    assert!(declined(
        "SubClassOf(:A DataHasValue(:p \"2000-02-30\"^^xsd:date))"
    ));
    assert!(!unsat(
        "SubClassOf(:A DataHasValue(:p \"2000-02-29\"^^xsd:date)) DataPropertyRange(:p xsd:date)",
        "A"
    ));
    // A facet needs a value of the datatype.
    assert!(declined(&some(
        "DatatypeRestriction(xsd:dateTime xsd:minInclusive \"2000-01-01\"^^xsd:date)"
    )));
}

#[test]
fn durations_uris_and_binary() {
    let one_value = |a: &str, b: &str, ty: &str| {
        unsat(
            &format!(
                "SubClassOf(:A DataHasValue(:p \"{a}\"^^{ty})) DataPropertyRange(:p DataComplementOf(DataOneOf(\"{b}\"^^{ty})))"
            ),
            "A",
        )
    };
    assert!(one_value("P1Y", "P12M", "xsd:duration"));
    assert!(!one_value("P1M", "P30D", "xsd:duration"));
    assert!(one_value("0aFF", "0AFf", "xsd:hexBinary"));
    assert!(one_value("SGVsbG8=", "SGVs bG8=", "xsd:base64Binary"));
    assert!(!one_value("a", "b", "xsd:anyURI"));
    // Different datatypes, different primitive ones.
    assert!(unsat(
        &some("DataIntersectionOf(xsd:hexBinary xsd:base64Binary)"),
        "A"
    ));
    assert!(unsat(
        &some("DataIntersectionOf(xsd:anyURI xsd:string)"),
        "A"
    ));
    // Infinitely many values, so a cardinality over them is met.
    assert!(!unsat(
        "SubClassOf(:A DataMinCardinality(100 :p xsd:duration))",
        "A"
    ));
    // Ill-typed literals.
    assert!(unsat(
        "SubClassOf(:A DataSomeValuesFrom(:p xsd:hexBinary)) DataPropertyRange(:p DataComplementOf(xsd:hexBinary))",
        "A"
    ));
    assert!(consistent(
        "DataPropertyAssertion(:p :i \"P1Y\"^^xsd:duration)"
    ));
    assert!(declined(
        "DataPropertyAssertion(:p :i \"1Y\"^^xsd:duration)"
    ));
    assert!(declined(
        "DataPropertyAssertion(:p :i \"abc\"^^xsd:hexBinary)"
    ));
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
    // Every intersection with xsd:NMTOKEN is empty in Pellet, though "a" is a NMTOKEN and a token.
    assert!(!repro_unsat("nmtoken-intersections-are-empty", "A"));
    // Two unzoned bounds less than 28 hours apart: Pellet throws a NullPointerException.
    assert!(!repro_unsat("unzoned-datetime-range-throws", "A"));
    // Pellet cannot exclude a value with a time zone ("not supported", logged) and finds A
    // satisfiable; 12:00Z is 14:00+02:00.
    assert!(repro_unsat("zoned-datetime-complement-ignored", "A"));
    // Pellet's complement of a duration removes nothing, and A is satisfiable there.
    assert!(repro_unsat("duration-complement-ignored", "A"));
    // A deviation, not a defect: xsd:token collapses white space, so "a  b" is "a b" and not the
    // string "a  b". Pellet takes the lexical form as it is and finds A satisfiable.
    assert!(repro_unsat("token-value-keeps-its-white-space", "A"));
    // Every individual has the value -2 of d1, so a negative assertion of it is inconsistent;
    // Pellet says consistent.
    assert!(!GoldStandardAdapter::default()
        .is_consistent(&repro("negative-assertion-after-one-of"))
        .unwrap());
}

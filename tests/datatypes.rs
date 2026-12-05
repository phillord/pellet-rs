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
    assert!(declined("SubClassOf(:A DataSomeValuesFrom(:p xsd:QName))"));
    assert!(declined(
        "SubClassOf(:A DataHasValue(:p \"1.5f\"^^xsd:double))"
    ));
    // A length applies to strings, URIs and binary data, not to a duration.
    assert!(declined(
        "SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:duration xsd:length \"3\"^^xsd:integer)))"
    ));
    assert!(declined(
        "SubClassOf(:A DataHasValue(:p \"abc\"^^xsd:integer))"
    ));
    // A pattern on a number is declined, as a facet that does not apply.
    assert!(declined(
        "SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:integer xsd:pattern \"1*\")))"
    ));
    assert!(declined(
        "SubClassOf(:A DataSomeValuesFrom(:p <http://example.org/t#mine>))"
    ));
    // A definition of a datatype the reasoner cannot evaluate is declined with it.
    assert!(declined("DatatypeDefinition(:mine xsd:QName)"));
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

/// A range of strings, URIs or binary data with some length facets.
fn lengths(ty: &str, facets: &[(&str, u32)]) -> String {
    let facets: Vec<String> = facets
        .iter()
        .map(|(name, n)| format!("xsd:{name} \"{n}\"^^xsd:integer"))
        .collect();
    format!("DatatypeRestriction({ty} {})", facets.join(" "))
}

/// Whether `A`, which has a value in `range` and has all values in `all`, is unsatisfiable.
fn no_value_in_both(range: &str, all: &str) -> bool {
    unsat(
        &format!(
            "SubClassOf(:A ObjectIntersectionOf(DataSomeValuesFrom(:p {range}) DataAllValuesFrom(:p {all})))"
        ),
        "A",
    )
}

#[test]
fn length_facets_cut_the_string_types() {
    let s = |facets: &[(&str, u32)]| lengths("xsd:string", facets);
    // Lengths meet and part like intervals.
    assert!(no_value_in_both(
        &s(&[("length", 3)]),
        &s(&[("minLength", 5)])
    ));
    assert!(!no_value_in_both(
        &s(&[("length", 3)]),
        &s(&[("minLength", 3)])
    ));
    assert!(no_value_in_both(
        &s(&[("minLength", 2)]),
        &s(&[("maxLength", 1)])
    ));
    assert!(unsat(
        &some(&format!(
            "DataIntersectionOf({} {})",
            s(&[("minLength", 3), ("maxLength", 2)]),
            "xsd:string"
        )),
        "A"
    ));
    // Facets of one restriction meet, whichever order they are in.
    assert!(unsat(&some(&s(&[("minLength", 3), ("length", 2)])), "A"));
    assert!(!unsat(
        &some(&s(&[("minLength", 2), ("maxLength", 2)])),
        "A"
    ));
    // A complement takes the lengths away.
    let not = |r: &str| format!("DataComplementOf({r})");
    let between = |inner: String, outer: String| {
        some(&format!("DataIntersectionOf({inner} {})", not(&outer)))
    };
    assert!(unsat(
        &between(s(&[("maxLength", 2)]), s(&[("maxLength", 5)])),
        "A"
    ));
    assert!(!unsat(
        &between(s(&[("maxLength", 5)]), s(&[("maxLength", 2)])),
        "A"
    ));
    assert!(!unsat(
        &between(s(&[("minLength", 1)]), s(&[("length", 1)])),
        "A"
    ));
    // Lengths count characters, not bytes.
    assert!(!no_value_in_both(
        &s(&[("length", 1)]),
        "DataOneOf(\"\u{1F600}\"^^xsd:string)"
    ));
    // The string types keep their own lengths: the empty string is a token and no name.
    let t = |ty: &str, n| lengths(ty, &[("length", n)]);
    assert!(!unsat(&some(&t("xsd:token", 0)), "A"));
    assert!(unsat(&some(&t("xsd:NMTOKEN", 0)), "A"));
    assert!(unsat(
        &some(&format!(
            "DataIntersectionOf({} xsd:Name)",
            t("xsd:token", 0)
        )),
        "A"
    ));
    // Tokens collapse their white space first, so "a  b" has three characters.
    assert!(!unsat(
        "SubClassOf(:A ObjectIntersectionOf(DataHasValue(:p \"a  b\"^^xsd:token) DataAllValuesFrom(:p DatatypeRestriction(xsd:string xsd:length \"3\"^^xsd:integer))))",
        "A"
    ));
    assert!(unsat(
        "SubClassOf(:A ObjectIntersectionOf(DataHasValue(:p \"a  b\") DataAllValuesFrom(:p DatatypeRestriction(xsd:string xsd:length \"3\"^^xsd:integer))))",
        "A"
    ));
    // Data assertions are in the ranges of their property.
    let range = lengths("xsd:string", &[("maxLength", 3)]);
    assert!(consistent(&format!(
        "DataPropertyRange(:p {range}) DataPropertyAssertion(:p :i \"abc\")"
    )));
    assert!(!consistent(&format!(
        "DataPropertyRange(:p {range}) DataPropertyAssertion(:p :i \"abcd\")"
    )));
    // A length is a non-negative integer.
    assert!(declined(&some(
        "DatatypeRestriction(xsd:string xsd:length \"-1\"^^xsd:integer)"
    )));
    assert!(declined(&some(
        "DatatypeRestriction(xsd:string xsd:length \"x\"^^xsd:string)"
    )));
    // Nothing else of a string is a number.
    assert!(declined(&some(
        "DatatypeRestriction(xsd:string xsd:minInclusive \"1\"^^xsd:integer)"
    )));
}

#[test]
fn length_facets_count_the_strings_there_are() {
    let min = |n: u32, range: &str| format!("SubClassOf(:A DataMinCardinality({n} :p {range}))");
    let s = |ty: &str, n| lengths(ty, &[("length", n)]);
    // One string without characters.
    assert!(!unsat(&min(1, &s("xsd:string", 0)), "A"));
    assert!(unsat(&min(2, &s("xsd:string", 0)), "A"));
    assert!(unsat(&min(2, &s("xsd:token", 0)), "A"));
    // Many of one character, and of every other length.
    assert!(!unsat(&min(100, &s("xsd:string", 1)), "A"));
    assert!(!unsat(&min(100, &s("xsd:string", 7)), "A"));
    assert!(!unsat(
        &min(100, &lengths("xsd:string", &[("maxLength", 1)])),
        "A"
    ));
    // Three strings of one character have a line end in them, and none is a normalised string.
    let ends = |n| {
        min(
            n,
            &format!(
                "DataIntersectionOf({} DataComplementOf(xsd:normalizedString))",
                s("xsd:string", 1)
            ),
        )
    };
    assert!(!unsat(&ends(3), "A"));
    assert!(unsat(&ends(4), "A"));
    // A maximum meets a range with one value, and one it has not.
    let max_one = "DataMaxCardinality(1 :p)";
    let two = format!(
        "SubClassOf(:A ObjectIntersectionOf({max_one} DataSomeValuesFrom(:p {}) DataSomeValuesFrom(:p DataOneOf(\"a\"))))",
        s("xsd:string", 0)
    );
    assert!(unsat(&two, "A"));
    let one = format!(
        "SubClassOf(:A ObjectIntersectionOf({max_one} DataSomeValuesFrom(:p {}) DataSomeValuesFrom(:p DataOneOf(\"\"))))",
        s("xsd:string", 0)
    );
    assert!(!unsat(&one, "A"));
    // Every value of a property is in a range that has one value, so two do not exist.
    let range = lengths("xsd:string", &[("maxLength", 0)]);
    assert!(unsat(
        &format!(
            "SubClassOf(:A ObjectIntersectionOf(DataMinCardinality(2 :p) DataAllValuesFrom(:p {range})))"
        ),
        "A"
    ));
}

#[test]
fn length_facets_of_uris_and_binary_data() {
    // Binary lengths are in octets, URI lengths in characters.
    let has = |value: &str, ty: &str, facets: &[(&str, u32)]| {
        no_value_in_both(
            &format!("DataOneOf(\"{value}\"^^{ty})"),
            &lengths(ty, facets),
        )
    };
    assert!(!has("0AFF", "xsd:hexBinary", &[("length", 2)]));
    assert!(has("0AFF", "xsd:hexBinary", &[("length", 1)]));
    assert!(has("", "xsd:hexBinary", &[("minLength", 1)]));
    assert!(!has("", "xsd:hexBinary", &[("length", 0)]));
    assert!(!has("SGVsbG8=", "xsd:base64Binary", &[("length", 5)]));
    assert!(has("SGVsbG8=", "xsd:base64Binary", &[("length", 8)]));
    assert!(!has("http://a.b/c", "xsd:anyURI", &[("length", 12)]));
    assert!(has("http://a.b/c", "xsd:anyURI", &[("maxLength", 11)]));
    for ty in ["xsd:hexBinary", "xsd:base64Binary", "xsd:anyURI"] {
        let r = |facets: &[(&str, u32)]| lengths(ty, facets);
        let min = |n: u32, range: &str| {
            unsat(
                &format!("SubClassOf(:A DataMinCardinality({n} :p {range}))"),
                "A",
            )
        };
        assert!(min(2, &r(&[("length", 0)])), "{ty}: one empty value");
        assert!(!min(1, &r(&[("length", 0)])), "{ty}");
        assert!(!min(2, &r(&[("length", 1)])), "{ty}");
        assert!(
            unsat(&some(&r(&[("minLength", 3), ("maxLength", 2)])), "A"),
            "{ty}"
        );
        let not_more = format!(
            "DataIntersectionOf({} DataComplementOf({}))",
            r(&[("maxLength", 2)]),
            r(&[("maxLength", 5)])
        );
        assert!(unsat(&some(&not_more), "A"), "{ty}");
    }
    // Two octets are 65536 values, one octet 256.
    let octet = lengths("xsd:hexBinary", &[("length", 1)]);
    let both = "DataOneOf(\"00\"^^xsd:hexBinary \"0000\"^^xsd:hexBinary)";
    assert!(!unsat(
        &some(&format!("DataIntersectionOf({octet} {both})")),
        "A"
    ));
    assert!(unsat(
        &format!("SubClassOf(:A DataMinCardinality(2 :p DataIntersectionOf({octet} {both})))"),
        "A"
    ));
    // A single octet is not a base64 value, and the datatypes stay apart.
    assert!(unsat(
        &some(&format!(
            "DataIntersectionOf({} {})",
            lengths("xsd:hexBinary", &[("maxLength", 9)]),
            lengths("xsd:base64Binary", &[("maxLength", 9)])
        )),
        "A"
    ));
}

#[test]
fn language_ranges_filter_the_tags() {
    let lang = |r: &str| {
        format!("DatatypeRestriction(rdf:PlainLiteral rdf:langRange \"{r}\"^^xsd:string)")
    };
    let value = |v: &str, range: &str| no_value_in_both(&format!("DataOneOf({v})"), &lang(range));
    // Basic filtering: a range matches itself and the tags that extend it by subtags.
    assert!(!value("\"x\"@en", "en"));
    assert!(!value("\"x\"@en-US", "en"));
    assert!(!value("\"x\"@en-US", "EN-us"));
    assert!(value("\"x\"@en-US", "de"));
    assert!(value("\"x\"@eng", "en"));
    assert!(value("\"x\"@en", "en-us"));
    // `*` is every tag, and no string without one is in a range.
    assert!(!value("\"x\"@fr", "*"));
    assert!(value("\"x\"", "*"));
    assert!(value("\"x\"", "en"));
    let meet = |a: &str, b: &str| {
        unsat(
            &some(&format!("DataIntersectionOf({} {})", lang(a), lang(b))),
            "A",
        )
    };
    assert!(meet("en", "de"));
    assert!(!meet("en", "en-us"));
    assert!(!meet("en-us", "en"));
    assert!(!meet("*", "en"));
    let less = |a: &str, b: &str| {
        unsat(
            &some(&format!(
                "DataIntersectionOf({} DataComplementOf({}))",
                lang(a),
                lang(b)
            )),
            "A",
        )
    };
    assert!(less("en", "en"));
    assert!(less("en-us", "en"));
    assert!(!less("en", "en-us"), "en-gb");
    assert!(less("en", "*"));
    assert!(!less("*", "en"));
    // The tags are unbounded, so there are values to spare, but the strings of no tag are not
    // among them, and a length does not change that.
    let min = |n: u32, range: &str| {
        unsat(
            &format!("SubClassOf(:A DataMinCardinality({n} :p {range}))"),
            "A",
        )
    };
    assert!(!min(50, &lang("en")));
    assert!(!min(
        3,
        &format!(
            "DataIntersectionOf({} {})",
            lang("en"),
            lengths("rdf:PlainLiteral", &[("length", 0)])
        )
    ));
    assert!(min(
        2,
        &format!("DataIntersectionOf({} xsd:string)", lang("en"))
    ));
    // With a length, and the string types.
    let both = |len: u32| {
        no_value_in_both(
            "DataOneOf(\"xyz\"@fr)",
            &format!(
                "DataIntersectionOf({} {})",
                lang("*"),
                lengths("rdf:PlainLiteral", &[("length", len)])
            ),
        )
    };
    assert!(!both(3));
    assert!(both(2));
    // The written form of a plain literal is `text@tag`.
    assert!(!value("\"x@en-US\"^^rdf:PlainLiteral", "en"));
    assert!(value("\"x@en-US\"^^rdf:PlainLiteral", "de"));
    assert!(value("\"x@\"^^rdf:PlainLiteral", "en"));
    assert!(declined(
        "DataPropertyAssertion(:p :i \"no tag\"^^rdf:PlainLiteral)"
    ));
    // Only plain literals have tags; a range must be a basic language range.
    assert!(declined(&some(
        "DatatypeRestriction(xsd:string rdf:langRange \"en\"^^xsd:string)"
    )));
    for bad in ["", "en-", "*-us", "e n", "toolongsubtag"] {
        assert!(declined(&some(&lang(bad))), "{bad}");
    }
    assert!(declined(&some(
        "DatatypeRestriction(rdf:PlainLiteral rdf:langRange \"1\"^^xsd:integer)"
    )));
}

/// `xsd:pattern` on the string types (TASK-223): Pellet throws on it, these answer.
fn pat(ty: &str, patterns: &[&str]) -> String {
    let facets: String = patterns
        .iter()
        .map(|p| format!(" xsd:pattern \"{}\"^^xsd:string", p.replace('\\', "\\\\")))
        .collect();
    format!("DatatypeRestriction({ty}{facets})")
}

fn range_unsat(range: &str) -> bool {
    unsat(&some(range), "A")
}

#[test]
fn patterns_cut_the_strings() {
    // A pattern is matched as a whole.
    let ab = pat("xsd:string", &["a(b|c)"]);
    assert!(!range_unsat(&ab));
    assert!(range_unsat(&format!(
        "DataIntersectionOf({ab} DataOneOf(\"a\"^^xsd:string))"
    )));
    assert!(range_unsat(&format!(
        "DataIntersectionOf({ab} DataOneOf(\"abc\"^^xsd:string))"
    )));
    assert!(!range_unsat(&format!(
        "DataIntersectionOf({ab} DataOneOf(\"ac\"^^xsd:string))"
    )));
    // Two patterns in one restriction are both required.
    assert!(!range_unsat(&pat("xsd:string", &["a*", ".{2}"])));
    assert!(range_unsat(&pat("xsd:string", &["a*", "b+"])));
    assert!(range_unsat(&pat("xsd:string", &["a+", "(ab)*"])));
    // A pattern and a length.
    let sized = |lo, hi| {
        format!(
            "DatatypeRestriction(xsd:string xsd:pattern \"a*\"^^xsd:string xsd:minLength \"{lo}\"^^xsd:integer xsd:maxLength \"{hi}\"^^xsd:integer)"
        )
    };
    assert!(!range_unsat(&sized(2, 5)));
    assert!(range_unsat(&sized(5, 2)));
    // The complement of a pattern and of its datatype.
    assert!(range_unsat(&format!(
        "DataIntersectionOf({ab} DataComplementOf({ab}))"
    )));
    assert!(range_unsat(&format!(
        "DataIntersectionOf({} DataComplementOf({}))",
        pat("xsd:string", &["a+"]),
        pat("xsd:string", &["a*"])
    )));
    assert!(!range_unsat(&format!(
        "DataIntersectionOf({} DataComplementOf({}))",
        pat("xsd:string", &["a*"]),
        pat("xsd:string", &["a+"])
    )));
    // Classes, subtraction and escapes.
    assert!(range_unsat(&pat("xsd:string", &["[a-c-[a-c]]"])));
    assert!(!range_unsat(&pat("xsd:string", &["[a-c-[b]]+"])));
    assert!(range_unsat(&format!(
        "DataIntersectionOf({} DataOneOf(\"b\"^^xsd:string))",
        pat("xsd:string", &["[a-c-[b]]"])
    )));
    assert!(range_unsat(&format!(
        "DataIntersectionOf({} DataOneOf(\"a1\"^^xsd:string))",
        pat("xsd:string", &["\\p{L}+"])
    )));
    assert!(!range_unsat(&format!(
        "DataIntersectionOf({} DataOneOf(\"a1\"^^xsd:string))",
        pat("xsd:string", &["\\p{L}\\d"])
    )));
    // The syntax of a pattern is checked.
    assert!(declined(&some(&pat("xsd:string", &["(a"]))));
    assert!(declined(&some(&pat("xsd:string", &["a{3,2}"]))));
    // Only a string is a pattern.
    assert!(declined(&some(
        "DatatypeRestriction(xsd:string xsd:pattern \"1\"^^xsd:integer)"
    )));
}

#[test]
fn patterns_meet_the_string_types() {
    // A pattern that only a string with a space in it matches is no token of one space.
    let spaced = pat("xsd:token", &["a b"]);
    assert!(!range_unsat(&spaced));
    assert!(range_unsat(&pat("xsd:token", &["a  b"])));
    assert!(!range_unsat(&pat("xsd:normalizedString", &["a  b"])));
    assert!(range_unsat(&pat("xsd:normalizedString", &["a\\tb"])));
    assert!(!range_unsat(&pat("xsd:string", &["a\\tb"])));
    // Names, no names and languages.
    assert!(!range_unsat(&pat("xsd:Name", &["a:b"])));
    assert!(range_unsat(&pat("xsd:NCName", &["a:b"])));
    assert!(range_unsat(&pat("xsd:Name", &["[0-9]+"])));
    assert!(!range_unsat(&pat("xsd:NMTOKEN", &["[0-9]+"])));
    assert!(!range_unsat(&pat("xsd:language", &["en-GB"])));
    assert!(range_unsat(&pat("xsd:language", &["en-GBR123456"])));
    assert!(range_unsat(&pat("xsd:language", &["\\d+"])));
    // Strings of one type but not another.
    assert!(!range_unsat(&format!(
        "DataIntersectionOf({} DataComplementOf(xsd:NCName))",
        pat("xsd:Name", &["a+(:a+)?"])
    )));
    assert!(range_unsat(&format!(
        "DataIntersectionOf({} DataComplementOf(xsd:NCName))",
        pat("xsd:Name", &["a+"])
    )));
    assert!(range_unsat(&format!(
        "DataIntersectionOf({} DataComplementOf(xsd:NCName))",
        pat("xsd:Name", &["a+(:a+)?", "[^:]*"])
    )));
}

#[test]
fn patterns_count_the_strings() {
    // a(b|c) has two values: a cardinality of three cannot be met, two can.
    let ab = pat("xsd:string", &["a(b|c)"]);
    let body = |n| {
        format!(
            "SubClassOf(:A DataMinCardinality({n} :p {ab})) SubClassOf(:A DataMaxCardinality(1 :p xsd:string))"
        )
    };
    assert!(unsat(&body(2), "A"));
    let atleast = |n| format!("SubClassOf(:A DataMinCardinality({n} :p {ab}))");
    assert!(!unsat(&atleast(2), "A"));
    assert!(unsat(&atleast(3), "A"));
    // An infinite language and a finite one by length.
    let star = pat("xsd:string", &["a*"]);
    assert!(!unsat(
        &format!("SubClassOf(:A DataMinCardinality(1000 :p {star}))"),
        "A"
    ));
    let short = "DatatypeRestriction(xsd:string xsd:pattern \"a*\"^^xsd:string xsd:maxLength \"3\"^^xsd:integer)";
    assert!(!unsat(
        &format!("SubClassOf(:A DataMinCardinality(4 :p {short}))"),
        "A"
    ));
    assert!(unsat(
        &format!("SubClassOf(:A DataMinCardinality(5 :p {short}))"),
        "A"
    ));
    // An excluded value uses one up.
    let other = format!("DataIntersectionOf({ab} DataComplementOf(DataOneOf(\"ab\"^^xsd:string)))");
    assert!(!unsat(
        &format!("SubClassOf(:A DataMinCardinality(1 :p {other}))"),
        "A"
    ));
    assert!(unsat(
        &format!("SubClassOf(:A DataMinCardinality(2 :p {other}))"),
        "A"
    ));
}

#[test]
fn patterns_on_plain_literals_and_data_properties() {
    // A plain literal may have a tag, so a pattern leaves infinitely many literals.
    let plain = pat("rdf:PlainLiteral", &["a(b|c)"]);
    assert!(!unsat(
        &format!("SubClassOf(:A DataMinCardinality(100 :p {plain}))"),
        "A"
    ));
    assert!(range_unsat(&format!(
        "DataIntersectionOf({plain} DataOneOf(\"abc\"^^xsd:string))"
    )));
    // The W3C test: values that the pattern lacks make the individual inconsistent.
    let body = format!(
        "DisjointDataProperties(:dp1 :dp2) SubClassOf(:A DataSomeValuesFrom(:dp2 {})) ClassAssertion(:A :a) DataPropertyAssertion(:dp1 :a \"ab\"^^xsd:string) DataPropertyAssertion(:dp1 :a \"ac\"^^xsd:string)",
        pat("xsd:string", &["a(b|c)"])
    );
    assert!(!consistent(&body));
    let body = body.replace("\"ac\"", "\"ad\"");
    assert!(consistent(&body));
    // A data property range with a pattern.
    assert!(!consistent(&format!(
        "DataPropertyRange(:p {}) DataPropertyAssertion(:p :i \"ax\"^^xsd:string)",
        pat("xsd:string", &["a(b|c)"])
    )));
    assert!(consistent(&format!(
        "DataPropertyRange(:p {}) DataPropertyAssertion(:p :i \"ab\"^^xsd:string)",
        pat("xsd:string", &["a(b|c)"])
    )));
    // A named datatype made with a pattern.
    let code = |value: &str| {
        format!(
            "DatatypeDefinition(:code {}) DataPropertyRange(:p :code) DataPropertyAssertion(:p :i \"{value}\"^^xsd:string)",
            pat("xsd:string", &["[a-z]{2}[0-9]"])
        )
    };
    assert!(consistent(&code("ab1")));
    assert!(!consistent(&code("ab")));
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
    // The same moment in two zones is two values (OWL 2 4.7), however `Z` is written.
    let other_than = |a: &str, b: &str| {
        unsat(
            &format!(
                "SubClassOf(:A DataHasValue(:p {})) DataPropertyRange(:p DataComplementOf(DataOneOf({})))",
                dt(a),
                dt(b)
            ),
            "A",
        )
    };
    assert!(!other_than(
        "2000-01-01T12:00:00Z",
        "2000-01-01T14:00:00+02:00"
    ));
    assert!(other_than(
        "2000-01-01T12:00:00Z",
        "2000-01-01T12:00:00+00:00"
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
    assert!(!consistent(
        "DataPropertyAssertion(:p :i \"1Y\"^^xsd:duration)"
    ));
    assert!(declined(
        "DataPropertyAssertion(:p :i \"abc\"^^xsd:hexBinary)"
    ));
}

#[test]
fn an_ill_typed_literal_in_a_data_assertion_is_inconsistent() {
    // Pellet finds these inconsistent too.
    for literal in [
        "\"abc\"^^xsd:integer",
        "\"300\"^^xsd:byte",
        "\"1.5\"^^xsd:int",
        "\"x\"^^xsd:float",
        "\"2000-13-01T00:00:00\"^^xsd:dateTime",
        "\"2000-01-01T00:00:00\"^^xsd:dateTimeStamp",
        "\"2001-02-29\"^^xsd:date",
        "\"1Y\"^^xsd:duration",
        "\"a b\"^^xsd:anyURI",
        "\"1\"^^owl:real",
        "\"1/0\"^^owl:rational",
        // Pellet accepts the next two (a deviation).
        "\"1e3\"^^xsd:decimal",
        "\"1.5f\"^^xsd:double",
    ] {
        for axiom in ["DataPropertyAssertion", "NegativeDataPropertyAssertion"] {
            for property in [":p", "owl:topDataProperty", "owl:bottomDataProperty"] {
                let body = format!("{axiom}({property} :i {literal})");
                assert!(!consistent(&body), "{body}");
            }
        }
    }
}

#[test]
fn other_ill_typed_literals_are_declined() {
    // Datatypes whose ill typed literals Pellet does not find inconsistent.
    for literal in [
        "\"maybe\"^^xsd:boolean",
        "\"abc\"^^xsd:hexBinary",
        "\"a\"^^xsd:base64Binary",
        "\"a b\"^^xsd:NCName",
        "\"<a>\"^^rdf:XMLLiteral",
        "\"abc\"^^rdf:PlainLiteral",
    ] {
        assert!(
            declined(&format!("DataPropertyAssertion(:p :i {literal})")),
            "{literal}"
        );
    }
    // Anywhere but a data assertion, where Pellet throws or does not follow the semantics.
    let bad = "\"abc\"^^xsd:integer";
    for body in [
        format!("ClassAssertion(DataHasValue(:p {bad}) :i)"),
        format!("ClassAssertion(ObjectUnionOf(DataHasValue(:p {bad}) :B) :i)"),
        format!("DataPropertyRange(:p DataOneOf({bad}))"),
        format!("DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(DataPropertyAtom(:p Variable(:x) {bad})))"),
    ] {
        assert!(declined(&body), "{body}");
    }
    // An annotation has no meaning here.
    assert!(consistent(&format!(
        "AnnotationAssertion(rdfs:comment :i {bad})"
    )));
}

#[test]
fn literals_of_a_union_or_intersection_are_of_an_unknown_datatype() {
    for definition in [
        "DataUnionOf(xsd:integer xsd:string)",
        "DataIntersectionOf(xsd:integer DatatypeRestriction(xsd:integer xsd:minInclusive \"0\"^^xsd:integer))",
        "DataComplementOf(DataUnionOf(xsd:integer xsd:string))",
        ":u",
    ] {
        let body = format!(
            "DatatypeDefinition(:u DataUnionOf(xsd:boolean xsd:string)) \
             DatatypeDefinition(:t {definition}) DataPropertyAssertion(:p :i \"3\"^^:t)"
        );
        assert!(consistent(&body), "{body}");
        // As Pellet reads it, it is in no range of integers, nor (but for the complement,
        // which every unknown value is in) in its own datatype.
        assert!(
            !consistent(&format!("{body} DataPropertyRange(:p xsd:integer)")),
            "{body}"
        );
        assert_eq!(
            consistent(&format!("{body} DataPropertyRange(:p :t)")),
            definition.starts_with("DataComplementOf"),
            "{body}"
        );
    }
    // A cycle is still declined.
    assert!(declined(
        "DatatypeDefinition(:t DataUnionOf(:t xsd:string)) DataPropertyAssertion(:p :i \"3\"^^:t)"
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

/// OWL 2 4.2 and 4.7: values that are equal but not identical. The facets compare by equality;
/// counting and identity keep them apart. HermiT agrees; Pellet's answers are in the comments.
#[test]
fn value_spaces_where_pellet_counts_otherwise() {
    let consistent = |file: &str| {
        GoldStandardAdapter::default()
            .is_consistent(&repro(file))
            .unwrap()
    };
    // Pellet compares the bounds in the total order, with -0.0 below 0.0, so it has one value
    // in [0.0, 0.0] and -0.0 outside [0.0, INF].
    assert!(consistent("float-zero-range-has-two-values"));
    assert!(consistent("double-negative-zero-is-not-below-zero"));
    assert!(!consistent("float-zero-is-not-above-negative-zero"));
    // Pellet takes one instant written with two offsets as one value of a functional property.
    assert!(!consistent(
        "datetime-offsets-are-two-values-of-a-functional-property"
    ));
    // As Pellet: two values at one instant.
    assert!(consistent("datetime-instant-has-two-values"));
}

/// XSD 1.1: dates a day apart whose offsets make them start at one instant are equal but not
/// identical, as are gDay and gMonthDay. Pellet takes them as one value here; HermiT has no
/// such datatypes.
#[test]
fn days_that_start_at_one_instant_are_two_values() {
    assert!(repro_unsat(
        "date-offsets-a-day-apart-are-two-values-of-a-functional-property",
        "A"
    ));
    assert!(!repro_unsat(
        "date-offsets-a-day-apart-meet-a-minimum-of-two",
        "A"
    ));
}

#[test]
fn where_pellet_is_wrong() {
    // Pellet merges the literals "a" and -2 of a functional property, as values of different
    // Java classes are not different there, and finds C3 satisfiable.
    assert!(repro_unsat(
        "functional-merges-values-of-different-types",
        "C3"
    ));
    // "1e3" is no decimal, so the assertion of it holds in no model; Pellet accepts it (TASK-291).
    assert!(!GoldStandardAdapter::default()
        .is_consistent(&repro("lenient-number-form-is-ill-typed"))
        .unwrap());
    // Two rdf:XMLLiteral literals that differ in the order of attributes and the spelling of
    // the tags are one value (TASK-222; WebOnt-miscellaneous-202). Pellet compares the lexical
    // forms, takes them as two values of a functional property, and finds A unsatisfiable.
    assert!(!repro_unsat("xmlliteral-attribute-order-is-one-value", "A"));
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
    // Not a Pellet error, though once taken for one: 12:00Z and 14:00+02:00 are one instant
    // but two values, so excluding the one leaves the other (TASK-288).
    assert!(!repro_unsat("zoned-datetime-complement-ignored", "A"));
    // A literal of a synonym of `xsd:integer` is in the synonym; Pellet says it is in no range
    // and finds the ontology inconsistent (TASK-284).
    assert!(GoldStandardAdapter::default()
        .is_consistent(&repro("datatype-synonym-literal-is-in-its-range"))
        .unwrap());
    // Exactly fourteen hours from an unzoned bound, a zoned time is not ordered with it, so not
    // at an inclusive bound; Pellet takes it in (TASK-284).
    let boundary = "datetime-fourteen-hours-from-an-unzoned-bound";
    assert!(repro_unsat(boundary, "C0"));
    assert!(repro_unsat(boundary, "C1"));
    assert!(!repro_unsat(boundary, "C2"));
    // Pellet's complement of a duration removes nothing, and A is satisfiable there.
    assert!(repro_unsat("duration-complement-ignored", "A"));
    // A deviation, not a defect: xsd:token collapses white space, so "a  b" is "a b" and not the
    // string "a  b". Pellet takes the lexical form as it is and finds A satisfiable.
    assert!(repro_unsat("token-value-keeps-its-white-space", "A"));
    // Signed zeros (deviation, see architecture.md 15.4): `0.0` and `-0.0` are two values here,
    // equal for the facets (`value_spaces_where_pellet_counts_otherwise`). Pellet finds C0 satisfiable for a functional property with both
    // (it merges them), and finds the double C0 unsatisfiable but the float C1 satisfiable
    // for two values out of `{0.0, -0.0}`.
    assert!(repro_unsat("signed-zeros-merge-on-functional", "C0"));
    assert!(!repro_unsat("double-one-of-zeros-count-as-one", "C0"));
    assert!(!repro_unsat("double-one-of-zeros-count-as-one", "C1"));
    // `:v` is defined as the complement of `:u`, a defined datatype too. Pellet expands one level
    // (`TODO: Handle nesting and cycles`), so "a" is in `:v` there and C0 is satisfiable.
    assert!(repro_unsat(
        "nested-datatype-definitions-expand-one-level",
        "C0"
    ));
    // The top data property relates every individual to every literal: not every literal is an
    // integer, a finite range has only its values, and an infinite one more than one. Pellet
    // takes it as a plain data property above the others and finds all three satisfiable.
    assert!(repro_unsat("top-data-property-is-a-plain-role", "C0"));
    assert!(repro_unsat("top-data-property-is-a-plain-role", "C1"));
    assert!(repro_unsat("top-data-property-is-a-plain-role", "C2"));
    // Pellet's `decrement` and `increment` leave an infinity alone, so `maxExclusive INF` includes
    // INF and `minExclusive -INF` includes -INF; it finds both classes satisfiable.
    assert!(repro_unsat("floating-exclusive-bound-at-infinity", "C0"));
    assert!(repro_unsat("floating-exclusive-bound-at-infinity", "C1"));
    // gMonth has twelve values, so nothing is below `--01`; Pellet takes the months to be dense and
    // finds C0 satisfiable (TASK-234).
    assert!(repro_unsat("gmonth-has-nothing-below-january", "C0"));
    // `--01Z` is a gMonth (month, then an optional zone). Pellet finds it ill typed, so the
    // ontology inconsistent (TASK-234).
    assert!(GoldStandardAdapter::default()
        .is_consistent(&repro("gmonth-with-bare-z-is-ill-typed"))
        .unwrap());
    // Every individual has the value -2 of d1, so a negative assertion of it is inconsistent;
    // Pellet says consistent.
    assert!(!GoldStandardAdapter::default()
        .is_consistent(&repro("negative-assertion-after-one-of"))
        .unwrap());
    // Pellet finds C2 satisfiable although four of the axioms alone make it unsatisfiable (Pellet
    // agrees on those four): a `C2` has no `d0` value, so it is in `C4`, which has two
    // `r1`-successors in `C0`, and then it has a `byte` value of `d0` (TASK-168).
    assert!(repro_unsat(
        "unsat-missed-with-data-max-zero-and-qualified-minimum",
        "C2"
    ));
    // Values 5 and 6 of `d` and at most one value: Pellet merges the literal whose range has the
    // single value 5 into the other and finds C satisfiable (HermiT: unsatisfiable). With
    // `DataOneOf` for both it finds C unsatisfiable (TASK-168, `Literal.checkClash`).
    assert!(repro_unsat(
        "max-one-over-a-value-and-a-single-value-range",
        "C"
    ));
    assert!(repro_unsat("max-one-over-two-single-value-ranges", "C"));
    // gYear, gYearMonth and date are discrete (TASK-165). Pellet takes every date and time kind to
    // be dense and finds C0, C2, C3, C4 and C7 satisfiable (C5 and C6 are controls that both
    // find satisfiable): nothing is strictly between the years 2000 and 2001 or the months 2000-12
    // and 2001-01, a range of the two years 2000 and 2001 has four values (two without a zone, and the
    // zoned 2000-14:00 and 2001+14:00 that are surely not before 2000 and not after 2001), nothing
    // is between the zoned years 2000-14:00 and 2001+14:00, and years are big integers.
    for c in ["C0", "C2", "C3", "C4", "C7"] {
        assert!(
            repro_unsat("discrete-dates-and-years-are-dense-in-pellet", c),
            "{c}"
        );
    }
    for c in ["C5", "C6"] {
        assert!(
            !repro_unsat("discrete-dates-and-years-are-dense-in-pellet", c),
            "{c}"
        );
    }
    // An anyURI is its string, not `java.net.URI.normalize()` of it: Pellet removes the dot
    // segment, "http://x/a/./b" is "http://x/a/b" there, and finds C0 unsatisfiable.
    assert!(!repro_unsat("anyuri-dot-segments-are-removed", "C0"));
    // Pellet throws UnsupportedOperationException for the date range at all.
    assert!(repro_unsat("date-range-between-adjacent-days-throws", "C0"));
}

/// `gold-standard/datatype-repros`: facets Pellet throws on (`UnsupportedOperationException`).
#[test]
fn facets_pellet_throws_on() {
    for (file, unsat_classes, sat_classes) in [
        (
            "string-length-facets-throw",
            &["C0", "C1"][..],
            &["C2", "C3"][..],
        ),
        (
            "binary-and-uri-length-facets-throw",
            &["C0", "C1", "C2"][..],
            &["C3", "C4"][..],
        ),
        (
            "lang-range-facets-throw",
            &["C0", "C1", "C2"][..],
            &["C3"][..],
        ),
        (
            "string-pattern-throws",
            &["C1", "C2", "C3"][..],
            &["C0"][..],
        ),
    ] {
        for c in unsat_classes {
            assert!(repro_unsat(file, c), "{file} {c}");
        }
        for c in sat_classes {
            assert!(!repro_unsat(file, c), "{file} {c}");
        }
    }
}

#[test]
fn floats_and_doubles_are_ordered_finite_sets_with_nan() {
    let range = |ty: &str, facets: &str| {
        format!("SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction({ty} {facets})))")
    };
    let sat = |ty: &str, facets: &str| !unsat(&range(ty, facets), "A");
    // The floats are finite: the next one above 1 is 1.0000001, and nothing is between.
    let one = "\"1.0\"^^xsd:float";
    let next = "\"1.0000001\"^^xsd:float";
    assert!(sat("xsd:float", &format!("xsd:minExclusive {one}")));
    assert!(unsat(
        &format!(
            "SubClassOf(:A DataMinCardinality(3 :p DatatypeRestriction(xsd:float xsd:minInclusive {one} xsd:maxInclusive {next})))"
        ),
        "A"
    ));
    assert!(!unsat(
        &format!(
            "SubClassOf(:A DataMinCardinality(2 :p DatatypeRestriction(xsd:float xsd:minInclusive {one} xsd:maxInclusive {next})))"
        ),
        "A"
    ));
    // Float and double are different primitives, and different from the numbers.
    assert!(unsat(
        "SubClassOf(:A DataSomeValuesFrom(:p DataIntersectionOf(xsd:float xsd:double)))",
        "A"
    ));
    assert!(unsat(
        "SubClassOf(:A DataSomeValuesFrom(:p DataIntersectionOf(xsd:double xsd:decimal)))",
        "A"
    ));
    // INF is the top, NaN is no number: a facet leaves it out, and nothing is above INF.
    assert!(!sat("xsd:double", "xsd:minExclusive \"INF\"^^xsd:double"));
    assert!(!sat("xsd:double", "xsd:minInclusive \"NaN\"^^xsd:double"));
    assert!(sat("xsd:double", "xsd:minInclusive \"INF\"^^xsd:double"));
    assert!(unsat(
        "SubClassOf(:A DataAllValuesFrom(:p DatatypeRestriction(xsd:double xsd:minInclusive \"0\"^^xsd:double))) \
         SubClassOf(:A DataHasValue(:p \"NaN\"^^xsd:double))",
        "A"
    ));
    // The complement of the numbers is NaN alone, and a literal of that value is one value.
    assert!(!unsat(
        "SubClassOf(:A ObjectIntersectionOf(DataSomeValuesFrom(:p DataComplementOf(DatatypeRestriction(xsd:double xsd:minInclusive \"-INF\"^^xsd:double))) DataMaxCardinality(1 :p)))",
        "A"
    ));
    assert!(unsat(
        "SubClassOf(:A DataMinCardinality(2 :p DataIntersectionOf(xsd:double DataComplementOf(DatatypeRestriction(xsd:double xsd:minInclusive \"-INF\"^^xsd:double)))))",
        "A"
    ));
    assert!(unsat(
        "SubClassOf(:A DataMinCardinality(2 :p DataOneOf(\"NaN\"^^xsd:double \"NaN\"^^xsd:double)))",
        "A"
    ));
    // Spellings of one value.
    assert!(unsat(
        "SubClassOf(:A DataMinCardinality(2 :p DataOneOf(\"1\"^^xsd:double \"1.0E0\"^^xsd:double)))",
        "A"
    ));
    // An invalid literal is declined, as for the other datatypes.
    assert!(declined(
        "SubClassOf(:A DataHasValue(:p \"inf\"^^xsd:double))"
    ));
}

#[test]
fn defined_datatypes_are_the_ranges_they_name() {
    let small = "DatatypeDefinition(:small DatatypeRestriction(xsd:integer \
                 xsd:minInclusive \"1\"^^xsd:integer xsd:maxInclusive \"5\"^^xsd:integer))";
    // In any order, and used as a range, a restriction filler and a cardinality filler.
    assert!(unsat(
        &format!("{small} DataPropertyRange(:p :small) SubClassOf(:A DataHasValue(:p \"7\"^^xsd:integer))"),
        "A"
    ));
    assert!(!unsat(
        &format!("{small} DataPropertyRange(:p :small) SubClassOf(:A DataHasValue(:p \"3\"^^xsd:integer))"),
        "A"
    ));
    assert!(!unsat(
        &format!("{small} SubClassOf(:A DataMinCardinality(5 :p :small))"),
        "A"
    ));
    assert!(unsat(
        &format!("{small} SubClassOf(:A DataMinCardinality(6 :p :small))"),
        "A"
    ));
    assert!(unsat(
        "DatatypeDefinition(:a :b) DatatypeDefinition(:b DataIntersectionOf(xsd:integer xsd:string)) \
         SubClassOf(:A DataSomeValuesFrom(:p :a))",
        "A"
    ));
    // A cycle, or a redefinition of a built-in datatype, is declined.
    assert!(declined(
        "DatatypeDefinition(:a :b) DatatypeDefinition(:b :a) SubClassOf(:A DataSomeValuesFrom(:p :a))"
    ));
    assert!(declined(
        "DatatypeDefinition(xsd:integer xsd:string) SubClassOf(:A DataSomeValuesFrom(:p xsd:integer))"
    ));
}

#[test]
fn literals_of_a_defined_datatype_are_literals_of_its_base() {
    let three = "DataPropertyAssertion(:p :i \"3\"^^:t)";
    let from = |base: &str, min: i32| {
        format!("DatatypeRestriction({base} xsd:minInclusive \"{min}\"^^xsd:integer)")
    };
    // A restriction of an integer or decimal type, nested too, and a synonym of one. The value
    // is the number: one value with the integer 3, and not a string.
    for definition in [
        format!("DatatypeDefinition(:t {})", from("xsd:integer", 0)),
        format!("DatatypeDefinition(:t {})", from("xsd:decimal", 0)),
        format!(
            "DatatypeDefinition(:u {}) DatatypeDefinition(:t {})",
            from("xsd:integer", 0),
            from(":u", 1)
        ),
        "DatatypeDefinition(:t xsd:integer)".to_string(),
        "DatatypeDefinition(:t :u) DatatypeDefinition(:u xsd:byte)".to_string(),
    ] {
        let body = format!("{definition} {three} FunctionalDataProperty(:p)");
        assert!(consistent(&format!(
            "{body} DataPropertyAssertion(:p :i \"3\"^^xsd:integer) DataPropertyRange(:p :t)"
        )));
        assert!(!consistent(&format!(
            "{body} DataPropertyAssertion(:p :i \"4\"^^xsd:integer)"
        )));
        assert!(!consistent(&format!(
            "{body} DataPropertyRange(:p xsd:string)"
        )));
    }
    // A literal outside the definition is ill typed, so declined as any other.
    for definition in [from("xsd:integer", 5), from("xsd:byte", -300)] {
        let value = if definition.contains("byte") {
            "300"
        } else {
            "3"
        };
        assert!(declined(&format!(
            "DatatypeDefinition(:t {definition}) DataPropertyAssertion(:p :i \"{value}\"^^:t)"
        )));
    }
}

/// Whether a range has exactly `n` values, by `DataMinCardinality`: `n` is met and one more is not.
fn has_exactly(range: &str, n: usize) -> bool {
    let at_least = |n: usize| format!("SubClassOf(:A DataMinCardinality({n} :p {range}))");
    !unsat(&at_least(n), "A") && unsat(&at_least(n + 1), "A")
}

#[test]
fn the_discrete_date_kinds_have_countable_ranges() {
    let year = |y: &str| format!("\"{y}\"^^xsd:gYear");
    let range = |lo: &str, hi: &str, inc: bool| {
        let (min, max) = if inc {
            ("minInclusive", "maxInclusive")
        } else {
            ("minExclusive", "maxExclusive")
        };
        format!(
            "DatatypeRestriction(xsd:gYear xsd:{min} {} xsd:{max} {})",
            year(lo),
            year(hi)
        )
    };
    // Adjacent years have nothing between them, but a year does; no zone, and the zoned ones.
    assert!(unsat(&some(&range("2000", "2001", false)), "A"));
    assert!(!unsat(&some(&range("2000", "2002", false)), "A"));
    assert!(has_exactly(&range("2000", "2001", true), 2));
    // The zoned years at the ends of the windows, 2000-14:00 and 2001+14:00, and nothing else.
    assert!(has_exactly(&range("2000-14:00", "2001+14:00", true), 2));
    // Months: the two; no zoned month is more than fourteen hours inside the bounds.
    assert!(has_exactly(
        "DatatypeRestriction(xsd:gMonth xsd:minInclusive \"--03\"^^xsd:gMonth xsd:maxInclusive \"--04\"^^xsd:gMonth)",
        2
    ));
    assert!(has_exactly(
        "DatatypeRestriction(xsd:gDay xsd:minInclusive \"---01\"^^xsd:gDay xsd:maxInclusive \"---02\"^^xsd:gDay)",
        2
    ));
    // Dates: days, and the minutes of a zoned date.
    let days = |lo: &str, hi: &str| {
        format!(
            "DatatypeRestriction(xsd:date xsd:minInclusive \"{lo}\"^^xsd:date xsd:maxInclusive \"{hi}\"^^xsd:date)"
        )
    };
    // A bound without a zone cuts the zoned dates fourteen hours inside it, so only a range of
    // less than 28 hours has no zoned date.
    assert!(has_exactly(&days("2000-02-28", "2000-02-29"), 2));
    assert!(has_exactly(&days("2000-02-29", "2000-03-01"), 2));
    let excl = |lo: &str, hi: &str| {
        format!(
            "DatatypeRestriction(xsd:date xsd:minExclusive \"{lo}\"^^xsd:date xsd:maxExclusive \"{hi}\"^^xsd:date)"
        )
    };
    // The 29th of February is a day, in a leap year only.
    assert!(!unsat(&some(&excl("2000-02-28", "2000-03-01")), "A"));
    assert!(unsat(&some(&excl("2001-02-28", "2001-03-01")), "A"));
    assert!(has_exactly(&days("2000-01-01Z", "2000-01-01-00:05"), 6));
    // Times of day and moments are dense.
    assert!(!unsat(
        "SubClassOf(:A DataMinCardinality(100 :p DatatypeRestriction(xsd:dateTime xsd:minInclusive \"2000-01-01T00:00:00\"^^xsd:dateTime xsd:maxInclusive \"2000-01-01T00:00:01\"^^xsd:dateTime)))",
        "A"
    ));
    assert!(!unsat(
        "SubClassOf(:A DataMinCardinality(100 :p DatatypeRestriction(xsd:time xsd:minInclusive \"00:00:00\"^^xsd:time xsd:maxInclusive \"00:00:01\"^^xsd:time)))",
        "A"
    ));
    // Years of any length.
    let big = "123456789012345678901234567890";
    assert!(!unsat(
        &some(&range(big, "123456789012345678901234567892", false)),
        "A"
    ));
    assert!(unsat(
        &some(&range(big, "123456789012345678901234567891", false)),
        "A"
    ));
    assert!(!unsat(
        &format!("SubClassOf(:A DataHasValue(:p \"-{big}\"^^xsd:gYear))"),
        "A"
    ));
}

#[test]
fn defined_datatypes_over_the_new_types() {
    let defined = |def: &str, n: usize| {
        let at_least = |n: usize| format!("{def} SubClassOf(:A DataMinCardinality({n} :p :d))");
        !unsat(&at_least(n), "A") && unsat(&at_least(n + 1), "A")
    };
    // A restriction of the discrete kinds, and a union with a complement.
    assert!(defined(
        "DatatypeDefinition(:d DatatypeRestriction(xsd:gYear xsd:minInclusive \"2000\"^^xsd:gYear xsd:maxInclusive \"2001\"^^xsd:gYear))",
        2
    ));
    assert!(defined(
        "DatatypeDefinition(:e DatatypeRestriction(xsd:date xsd:minInclusive \"2000-01-01\"^^xsd:date xsd:maxInclusive \"2000-01-02\"^^xsd:date)) \
         DatatypeDefinition(:d DataIntersectionOf(:e DataComplementOf(DataOneOf(\"2000-01-01\"^^xsd:date))))",
        1
    ));
    // Strings, URIs and binary by length; floats by their ordered values.
    assert!(defined(
        "DatatypeDefinition(:d DatatypeRestriction(xsd:hexBinary xsd:maxLength \"0\"^^xsd:integer))",
        1
    ));
    assert!(defined(
        "DatatypeDefinition(:d DatatypeRestriction(xsd:string xsd:length \"0\"^^xsd:integer))",
        1
    ));
    assert!(defined(
        "DatatypeDefinition(:d DatatypeRestriction(xsd:anyURI xsd:maxLength \"0\"^^xsd:integer))",
        1
    ));
    assert!(defined(
        "DatatypeDefinition(:d DatatypeRestriction(xsd:float xsd:minInclusive \"1.0\"^^xsd:float xsd:maxInclusive \"1.0000001\"^^xsd:float))",
        2
    ));
    assert!(defined(
        "DatatypeDefinition(:d DataOneOf(\"P1Y\"^^xsd:duration \"P12M\"^^xsd:duration \"P1M\"^^xsd:duration))",
        2
    ));
    // Nested, and combined across the types: different primitives are empty.
    assert!(defined(
        "DatatypeDefinition(:e DataUnionOf(xsd:boolean DatatypeRestriction(xsd:gYear xsd:minInclusive \"2000\"^^xsd:gYear xsd:maxInclusive \"2000\"^^xsd:gYear))) \
         DatatypeDefinition(:d DataIntersectionOf(:e DataComplementOf(DataOneOf(\"true\"^^xsd:boolean))))",
        2
    ));
    assert!(unsat(
        "DatatypeDefinition(:d DataIntersectionOf(xsd:gYear xsd:date)) SubClassOf(:A DataSomeValuesFrom(:p :d))",
        "A"
    ));
    // As a range, and with a literal that is outside.
    let def = "DatatypeDefinition(:d DatatypeRestriction(xsd:gMonth xsd:minInclusive \"--03\"^^xsd:gMonth xsd:maxInclusive \"--04\"^^xsd:gMonth))";
    assert!(unsat(
        &format!(
            "{def} DataPropertyRange(:p :d) SubClassOf(:A DataHasValue(:p \"--05\"^^xsd:gMonth))"
        ),
        "A"
    ));
    assert!(!unsat(
        &format!(
            "{def} DataPropertyRange(:p :d) SubClassOf(:A DataHasValue(:p \"--04\"^^xsd:gMonth))"
        ),
        "A"
    ));
    assert!(declined(&format!(
        "{def} SubClassOf(:A DataHasValue(:p \"--13\"^^xsd:gMonth))"
    )));
}

#[test]
fn the_new_types_with_cardinalities_and_functional_properties() {
    let gm = |m: &str| format!("\"--{m}\"^^xsd:gMonth");
    // Three months out of the range of two.
    assert!(unsat(
        &format!(
            "SubClassOf(:A DataMinCardinality(3 :p DataOneOf({} {} {}))) DataPropertyRange(:p DataOneOf({} {}))",
            gm("01"), gm("02"), gm("03"), gm("01"), gm("02")
        ),
        "A"
    ));
    // An exact cardinality and some-values from each of two ranges that cannot be met by one.
    let dates = |lo: &str, hi: &str| {
        format!(
            "DatatypeRestriction(xsd:date xsd:minInclusive \"{lo}\"^^xsd:date xsd:maxInclusive \"{hi}\"^^xsd:date)"
        )
    };
    let (d1, d2) = (
        dates("2000-01-01", "2000-01-02"),
        dates("2000-01-02", "2000-01-03"),
    );
    let body = |max: usize| {
        format!(
            "SubClassOf(:A ObjectIntersectionOf(DataSomeValuesFrom(:p {d1}) DataSomeValuesFrom(:p {d2}) DataMaxCardinality({max} :p)))"
        )
    };
    // 2000-01-02 is in both, so one value is enough for the two.
    assert!(!unsat(&body(1), "A"));
    let (d1, d3) = (
        dates("2000-01-01", "2000-01-01"),
        dates("2000-01-03", "2000-01-03"),
    );
    assert!(unsat(
        &format!("SubClassOf(:A ObjectIntersectionOf(DataSomeValuesFrom(:p {d1}) DataSomeValuesFrom(:p {d3}) DataMaxCardinality(1 :p)))"),
        "A"
    ));
    assert!(!unsat(
        &format!("SubClassOf(:A ObjectIntersectionOf(DataSomeValuesFrom(:p {d1}) DataSomeValuesFrom(:p {d3}) DataMaxCardinality(2 :p)))"),
        "A"
    ));
    // Functional: two dates that start at one instant are two values (XSD 1.1, 3.3.9.1: equal but not
    // identical; TASK-290), and so are a zoned and an unzoned date.
    let functional = "FunctionalDataProperty(:p)";
    let has = |a: &str, b: &str| {
        format!(
            "{functional} SubClassOf(:A ObjectIntersectionOf(DataHasValue(:p \"{a}\"^^xsd:date) DataHasValue(:p \"{b}\"^^xsd:date)))"
        )
    };
    assert!(unsat(&has("2000-01-02+14:00", "2000-01-01-10:00"), "A"));
    assert!(unsat(&has("2000-01-01", "2000-01-01Z"), "A"));
    assert!(unsat(&has("2000-01-01", "2000-01-02"), "A"));
    // Individuals: two different values need two, and the data range has two.
    let body = "FunctionalDataProperty(:p) DataPropertyAssertion(:p :i \"2000\"^^xsd:gYear) DataPropertyAssertion(:p :i \"2001\"^^xsd:gYear)";
    assert!(!consistent(body));
    assert!(consistent(
        "DataPropertyAssertion(:p :i \"2000\"^^xsd:gYear) DataPropertyAssertion(:p :i \"2001\"^^xsd:gYear) \
         ClassAssertion(DataMaxCardinality(2 :p) :i)"
    ));
    assert!(!consistent(
        "DataPropertyAssertion(:p :i \"2000\"^^xsd:gYear) DataPropertyAssertion(:p :i \"2001\"^^xsd:gYear) \
         ClassAssertion(DataMaxCardinality(1 :p) :i)"
    ));
    // A range of the new types and a value restriction of another: nothing in common.
    assert!(unsat(
        "SubClassOf(:A DataHasValue(:p \"2000\"^^xsd:gYear)) DataPropertyRange(:p xsd:gYearMonth)",
        "A"
    ));
    // The hexBinary values and the string "00" are different, and each has two letters of text.
    assert!(!consistent(
        "FunctionalDataProperty(:p) DataPropertyAssertion(:p :i \"00\"^^xsd:hexBinary) DataPropertyAssertion(:p :i \"00\"^^xsd:string)"
    ));
}

#[test]
fn the_top_data_property_relates_everything_to_every_literal() {
    let top = "<http://www.w3.org/2002/07/owl#topDataProperty>";
    let a = |ce: &str| unsat(&format!("SubClassOf(:A {ce})"), "A");
    // Some value of any non-empty range exists; none of an empty one.
    assert!(!a(&format!("DataSomeValuesFrom({top} xsd:integer)")));
    assert!(a(&format!(
        "DataSomeValuesFrom({top} DataIntersectionOf(xsd:integer xsd:string))"
    )));
    // Every literal is in the range of `all` only if the range is every literal.
    assert!(a(&format!("DataAllValuesFrom({top} xsd:integer)")));
    assert!(!a(&format!("DataAllValuesFrom({top} rdfs:Literal)")));
    assert!(!a(&format!(
        "DataAllValuesFrom({top} DataUnionOf(xsd:integer DataComplementOf(xsd:integer)))"
    )));
    // Counting: a finite range has that many values, any other infinitely many.
    let two = "DataOneOf(\"a\" \"b\")";
    assert!(!a(&format!("DataMinCardinality(2 {top} {two})")));
    assert!(a(&format!("DataMinCardinality(3 {top} {two})")));
    assert!(!a(&format!("DataMaxCardinality(2 {top} {two})")));
    assert!(a(&format!("DataMaxCardinality(1 {top} {two})")));
    assert!(a(&format!("DataMaxCardinality(5 {top} xsd:integer)")));
    assert!(!a(&format!("DataExactCardinality(2 {top} {two})")));
    assert!(a(&format!("DataExactCardinality(1 {top} {two})")));
    assert!(!a(&format!("DataHasValue({top} \"a\")")));
    // Axioms: the domain holds of everything; a range short of a literal, a functional top and
    // a negative assertion make the ontology inconsistent; assertions add nothing.
    assert!(unsat(
        &format!("DataPropertyDomain({top} :B) SubClassOf(:A ObjectComplementOf(:B))"),
        "A"
    ));
    assert!(consistent(&format!(
        "DataPropertyRange({top} rdfs:Literal)"
    )));
    assert!(!consistent(&format!(
        "DataPropertyRange({top} xsd:integer)"
    )));
    assert!(!consistent(&format!("FunctionalDataProperty({top})")));
    assert!(consistent(&format!(
        "DataPropertyAssertion({top} :i \"a\")"
    )));
    assert!(!consistent(&format!(
        "NegativeDataPropertyAssertion({top} :i \"a\")"
    )));
    // Below another property it would make that one the top property too: declined.
    assert!(declined(&format!("SubDataPropertyOf({top} :p)")));
    // Below the top property is always so.
    assert!(!unsat(
        &format!("SubDataPropertyOf(:p {top}) SubClassOf(:A DataSomeValuesFrom(:p xsd:integer))"),
        "A"
    ));
}

fn string_pattern(pattern: &str) -> String {
    format!("DatatypeRestriction(xsd:string xsd:pattern \"{pattern}\")")
}

/// Automata whose product is too big are declined, not built (TASK-267).
#[test]
fn patterns_with_a_huge_product_are_declined() {
    let ranges: String = ["(a{997})*", "(a{991})*", "(a{983})*"]
        .map(string_pattern)
        .join(" ");
    assert!(declined(&format!(
        "ClassAssertion(DataSomeValuesFrom(:p DataIntersectionOf({ranges})) :a)"
    )));
}

/// Counting the words of a pattern at a length that takes too many steps is declined (TASK-267).
#[test]
fn patterns_at_huge_lengths_are_declined() {
    let range = "DatatypeRestriction(xsd:string xsd:pattern \"a*\" \
                 xsd:minLength \"2000000000\"^^xsd:integer xsd:maxLength \"2000000001\"^^xsd:integer)";
    assert!(declined(&format!(
        "ClassAssertion(DataSomeValuesFrom(:p {range}) :a)"
    )));
}

/// The one string of 100 characters that matches `a*` is listed, so two properties that must
/// differ cannot both have it (TASK-267: no string longer than the automaton was listed).
#[test]
fn the_values_of_a_pattern_longer_than_its_automaton_are_listed() {
    let range =
        "DatatypeRestriction(xsd:string xsd:pattern \"a*\" xsd:length \"100\"^^xsd:integer)";
    let one = format!("ClassAssertion(DataSomeValuesFrom(:p {range}) :a)");
    let two = format!("{one} ClassAssertion(DataSomeValuesFrom(:q {range}) :a)");
    assert!(consistent(&two));
    assert!(!consistent(&format!("DisjointDataProperties(:p :q) {two}")));
}

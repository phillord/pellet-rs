//! The property hierarchies (`pellet::classify_properties`) on small ontologies. The expected
//! answers were checked against Pellet with `gold-standard/properties_crosscheck.sh`.

use std::collections::BTreeSet;

use horned_owl::io::{ofn, ParserConfiguration};
use horned_owl::model::{Build, RcStr, IRI};
use horned_owl::ontology::set::SetOntology;
use pellet::{classify_properties, Error, PropertyHierarchy};

const NS: &str = "http://example.org/t#";
const OWL: &str = "http://www.w3.org/2002/07/owl#";

/// Pellet fails with a null pointer when asked for a domain in an ontology with no class at all,
/// so every test ontology declares one.
fn hierarchy(body: &str) -> PropertyHierarchy<RcStr> {
    let text = format!("Prefix(:=<{NS}>)\nPrefix(owl:=<{OWL}>)\nOntology(<http://example.org/t>\nDeclaration(Class(:Unrelated))\n{body}\n)");
    let ontology: SetOntology<RcStr> = ofn::reader::read(
        &mut text.as_bytes(),
        ParserConfiguration::new(Build::<RcStr>::new()),
    )
    .unwrap()
    .0;
    classify_properties(&ontology).unwrap().1
}

fn iri(name: &str) -> IRI<RcStr> {
    let full = match name.strip_prefix("owl:") {
        Some(local) => format!("{OWL}{local}"),
        None => format!("{NS}{name}"),
    };
    Build::<RcStr>::new().iri(full)
}

fn set(names: &[&str]) -> Option<BTreeSet<IRI<RcStr>>> {
    Some(names.iter().map(|n| iri(n)).collect())
}

#[test]
fn object_property_hierarchy() {
    let h = hierarchy(
        "SubObjectPropertyOf(:r :s) SubObjectPropertyOf(:s :t) EquivalentObjectProperties(:t :t2) \
         Declaration(ObjectProperty(:lonely))",
    );
    let o = h.object_properties();
    assert_eq!(
        o.super_properties(&iri("r"), false),
        set(&["s", "t", "t2", "owl:topObjectProperty"])
    );
    assert_eq!(o.super_properties(&iri("r"), true), set(&["s"]));
    assert_eq!(o.super_properties(&iri("s"), true), set(&["t", "t2"]));
    assert_eq!(o.sub_properties(&iri("t"), true), set(&["s"]));
    assert_eq!(
        o.sub_properties(&iri("t"), false),
        set(&["r", "s", "owl:bottomObjectProperty"])
    );
    assert_eq!(o.equivalents(&iri("t")), set(&["t2"]));
    assert_eq!(o.equivalents(&iri("r")), set(&[]));
    assert_eq!(
        o.super_properties(&iri("lonely"), true),
        set(&["owl:topObjectProperty"])
    );
    assert_eq!(o.super_properties(&iri("nope"), true), None);
    // The top and bottom properties are queryable, and listed only when the ontology has them.
    assert_eq!(
        o.super_properties(&iri("owl:topObjectProperty"), false),
        set(&[])
    );
    assert!(!o.properties().any(|p| *p == iri("owl:topObjectProperty")));
}

#[test]
fn inverses_and_symmetry() {
    let h = hierarchy(
        "InverseObjectProperties(:p :q) SymmetricObjectProperty(:sym) \
         SubObjectPropertyOf(:r ObjectInverseOf(:s)) SubObjectPropertyOf(ObjectInverseOf(:s) :t)",
    );
    let o = h.object_properties();
    assert_eq!(o.inverses(&iri("p")), set(&["q"]));
    assert_eq!(o.inverses(&iri("q")), set(&["p"]));
    assert_eq!(o.inverses(&iri("sym")), set(&["sym"]));
    assert_eq!(o.inverses(&iri("s")), set(&[]));
    // As in Pellet, a node with only inverses is skipped, not looked through: the direct
    // super properties of `r` do not include `t`, which is above `s-`.
    assert_eq!(o.super_properties(&iri("r"), true), set(&[]));
    assert_eq!(
        o.super_properties(&iri("r"), false),
        set(&["t", "owl:topObjectProperty"])
    );
}

#[test]
fn built_in_properties_in_the_hierarchy() {
    let h = hierarchy(
        "SubObjectPropertyOf(:r owl:bottomObjectProperty) \
         EquivalentObjectProperties(:all owl:topObjectProperty) Declaration(ObjectProperty(:s))",
    );
    let o = h.object_properties();
    // Below bottom is equivalent to bottom; the top property's equivalents are named too.
    assert_eq!(o.equivalents(&iri("owl:bottomObjectProperty")), set(&["r"]));
    assert_eq!(o.equivalents(&iri("r")), set(&["owl:bottomObjectProperty"]));
    assert_eq!(o.equivalents(&iri("all")), set(&["owl:topObjectProperty"]));
    assert_eq!(
        o.super_properties(&iri("s"), true),
        set(&["all", "owl:topObjectProperty"])
    );
}

#[test]
fn data_property_hierarchy() {
    let h = hierarchy(
        "SubDataPropertyOf(:d :e) EquivalentDataProperties(:e :f) Declaration(DataProperty(:g)) \
         SubObjectPropertyOf(:r :s)",
    );
    let d = h.data_properties();
    assert_eq!(
        d.super_properties(&iri("d"), false),
        set(&["e", "f", "owl:topDataProperty"])
    );
    assert_eq!(d.super_properties(&iri("d"), true), set(&["e", "f"]));
    assert_eq!(d.equivalents(&iri("e")), set(&["f"]));
    assert_eq!(
        d.super_properties(&iri("g"), true),
        set(&["owl:topDataProperty"])
    );
    // Object and data properties are kept apart.
    assert_eq!(d.super_properties(&iri("r"), true), None);
    assert_eq!(
        h.object_properties().super_properties(&iri("d"), true),
        None
    );
}

#[test]
fn domains_and_ranges_are_entailed() {
    let h = hierarchy(
        "SubObjectPropertyOf(:r :s) ObjectPropertyDomain(:s :A) ObjectPropertyRange(:r :B) \
         SubClassOf(:A :C) SubClassOf(:B :D) InverseObjectProperties(:p :q) \
         ObjectPropertyDomain(:p :A) EquivalentClasses(:E ObjectSomeValuesFrom(:e owl:Thing)) \
         Declaration(ObjectProperty(:e)) SubClassOf(:E :F)",
    );
    // The domain of a sub property includes those of its super properties.
    assert_eq!(h.domains(&iri("r"), true).unwrap(), set(&["A"]));
    assert_eq!(
        h.domains(&iri("r"), false).unwrap(),
        set(&["A", "C", "owl:Thing"])
    );
    assert_eq!(h.domains(&iri("s"), true).unwrap(), set(&["A"]));
    assert_eq!(h.ranges(&iri("r"), true).unwrap(), set(&["B"]));
    assert_eq!(h.ranges(&iri("s"), true).unwrap(), set(&["owl:Thing"]));
    assert_eq!(
        h.ranges(&iri("r"), false).unwrap(),
        set(&["B", "D", "owl:Thing"])
    );
    // The range of p is the domain of its inverse q.
    assert_eq!(h.ranges(&iri("q"), true).unwrap(), set(&["A"]));
    // A class equivalent to the restriction is the whole direct answer.
    assert_eq!(h.domains(&iri("e"), true).unwrap(), set(&["E"]));
    assert_eq!(
        h.domains(&iri("e"), false).unwrap(),
        set(&["E", "F", "owl:Thing"])
    );
    assert_eq!(h.domains(&iri("nope"), true).unwrap(), None);
}

#[test]
fn data_property_domains() {
    let h = hierarchy(
        "SubDataPropertyOf(:d :e) DataPropertyDomain(:e :A) SubClassOf(:A :B) \
         Declaration(DataProperty(:g))",
    );
    assert_eq!(h.domains(&iri("d"), true).unwrap(), set(&["A"]));
    assert_eq!(
        h.domains(&iri("d"), false).unwrap(),
        set(&["A", "B", "owl:Thing"])
    );
    assert_eq!(h.domains(&iri("g"), true).unwrap(), set(&["owl:Thing"]));
    // Data properties have no range here.
    assert_eq!(h.ranges(&iri("d"), true).unwrap(), None);
}

#[test]
fn tsv_has_one_line_per_relation() {
    let h = hierarchy("SubObjectPropertyOf(:r :s) ObjectPropertyDomain(:s :A)");
    let tsv = h.to_tsv();
    assert!(tsv.starts_with("consistent\ttrue\n"));
    assert!(tsv.contains(&format!("opdsup\t{NS}r\t{NS}s\n")));
    assert!(tsv.contains(&format!("opddom\t{NS}r\t{NS}A\n")));
    // Inconsistent: hierarchies stay, domains and ranges become `exception` lines (TASK-214).
    let h = hierarchy(
        "SubObjectPropertyOf(:r :s) ObjectPropertyDomain(:s :A) ClassAssertion(owl:Nothing :a)",
    );
    assert_eq!(h.domains(&iri("r"), true), Err(Error::Inconsistent));
    assert_eq!(h.ranges(&iri("nope"), true), Err(Error::Inconsistent));
    let tsv = h.to_tsv();
    assert!(tsv.starts_with("consistent\tfalse\n"));
    assert!(tsv.contains(&format!("opdsup\t{NS}r\t{NS}s\n")));
    assert!(!tsv.contains("dom\t"));
    assert!(tsv.contains(&format!(
        "exception\t{NS}r\tInconsistentOntologyException\n"
    )));
}

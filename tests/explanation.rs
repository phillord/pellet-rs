//! Explanations (justifications) by the black box and hitting set tree.

use std::collections::BTreeSet;
use std::time::Duration;

use horned_owl::io::{ofn, ParserConfiguration};
use horned_owl::model::{
    AnnotatedComponent, Build, ClassExpression, Component, Individual, MutableOntology, RcStr,
};
use horned_owl::ontology::set::SetOntology;
use pellet::{classify, explain, explain_all, Entailment, Interruption, Options};

type Ont = SetOntology<RcStr>;

fn parse(body: &str) -> Ont {
    let text =
        format!("Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n{body}\n)");
    ofn::reader::read(
        &mut text.as_bytes(),
        ParserConfiguration::new(Build::<RcStr>::new()),
    )
    .unwrap()
    .0
}

fn class(name: &str) -> ClassExpression<RcStr> {
    ClassExpression::Class(Build::new().class(format!("http://example.org/t#{name}")))
}

fn sub(a: &str, b: &str) -> Entailment<RcStr> {
    Entailment::SubClassOf {
        sub: class(a),
        sup: class(b),
    }
}

/// The axioms of `body` (without the ontology header), to compare with a justification.
fn axioms_of(body: &str) -> BTreeSet<AnnotatedComponent<RcStr>> {
    parse(body)
        .iter()
        .filter(|a| !matches!(a.component, Component::OntologyID(_)))
        .cloned()
        .collect()
}

fn same(j: &BTreeSet<AnnotatedComponent<RcStr>>, body: &str) {
    assert_eq!(j, &axioms_of(body));
}

#[test]
fn single_justification_ignores_irrelevant_axioms() {
    let o = parse(
        "SubClassOf(:A :B) SubClassOf(:B :C) SubClassOf(:A :X) SubClassOf(:Y :Z) \
         SubClassOf(:C :W)",
    );
    let j = explain(&o, &sub("A", "C"), Options::default())
        .unwrap()
        .unwrap();
    same(&j, "SubClassOf(:A :B) SubClassOf(:B :C)");
}

#[test]
fn not_entailed_has_no_justification() {
    let o = parse("SubClassOf(:A :B) SubClassOf(:B :C)");
    assert_eq!(
        explain(&o, &sub("C", "A"), Options::default()).unwrap(),
        None
    );
    let all = explain_all(&o, &sub("C", "A"), None, Options::default()).unwrap();
    assert!(all.justifications.is_empty());
    assert_eq!(all.stopped, None);
}

#[test]
fn all_justifications_by_hitting_set_tree() {
    let o = parse(
        "SubClassOf(:A :B) SubClassOf(:B :D) SubClassOf(:A :C) SubClassOf(:C :D) \
         EquivalentClasses(:A :D) SubClassOf(:Q :R)",
    );
    let all = explain_all(&o, &sub("A", "D"), None, Options::default()).unwrap();
    assert_eq!(all.stopped, None);
    let mut found = all.justifications.clone();
    let mut expected = vec![
        axioms_of("SubClassOf(:A :B) SubClassOf(:B :D)"),
        axioms_of("SubClassOf(:A :C) SubClassOf(:C :D)"),
        axioms_of("EquivalentClasses(:A :D)"),
    ];
    found.sort_by_key(|o| o.len());
    expected.sort_by_key(|o| o.len());
    assert_eq!(found.len(), 3);
    for e in &expected {
        assert!(found.contains(e), "missing {e:?}");
    }
    let limited = explain_all(&o, &sub("A", "D"), Some(2), Options::default()).unwrap();
    assert_eq!(limited.justifications.len(), 2);
}

/// Each justification entails the subsumption and no proper subset does.
#[test]
fn justifications_are_minimal_with_the_tableau() {
    let o = parse(
        "SubClassOf(:A ObjectUnionOf(:B :C)) SubClassOf(:B :D) SubClassOf(:C :D) \
         SubClassOf(:A :D2) SubClassOf(:D2 :D) SubClassOf(:D :E)",
    );
    let target = sub("A", "E");
    let all = explain_all(&o, &target, None, Options::default()).unwrap();
    assert_eq!(all.justifications.len(), 2);
    let entails = |j: &BTreeSet<AnnotatedComponent<RcStr>>| {
        let mut o = Ont::default();
        for a in j {
            o.insert(a.clone());
        }
        let h = classify(&o).unwrap();
        h.is_subclass_of(
            &Build::<RcStr>::new().iri("http://example.org/t#A"),
            &Build::<RcStr>::new().iri("http://example.org/t#E"),
        )
    };
    for j in &all.justifications {
        assert!(entails(j));
        for leave in j {
            let mut smaller = j.clone();
            smaller.remove(leave);
            assert!(!entails(&smaller), "{j:?} is not minimal");
        }
    }
}

#[test]
fn unsatisfiable_class() {
    let o = parse(
        "SubClassOf(:A :B) SubClassOf(:A :C) DisjointClasses(:B :C) SubClassOf(:A :Z) \
         SubClassOf(:U :V)",
    );
    let j = explain(
        &o,
        &Entailment::Unsatisfiable(class("A")),
        Options::default(),
    )
    .unwrap()
    .unwrap();
    same(
        &j,
        "SubClassOf(:A :B) SubClassOf(:A :C) DisjointClasses(:B :C)",
    );
}

#[test]
fn inconsistency_and_instances() {
    let o = parse(
        "ClassAssertion(:A :a) ClassAssertion(:B :a) DisjointClasses(:A :B) \
         ClassAssertion(:K :b) SubClassOf(:K :L)",
    );
    let j = explain(&o, &Entailment::Inconsistent, Options::default())
        .unwrap()
        .unwrap();
    same(
        &j,
        "ClassAssertion(:A :a) ClassAssertion(:B :a) DisjointClasses(:A :B)",
    );

    let o = parse("ClassAssertion(:K :b) SubClassOf(:K :L) ClassAssertion(:K :c)");
    let b = Individual::Named(Build::<RcStr>::new().named_individual("http://example.org/t#b"));
    let instance = Entailment::ClassAssertion {
        individual: b,
        class: class("L"),
    };
    let j = explain(&o, &instance, Options::default()).unwrap().unwrap();
    same(&j, "ClassAssertion(:K :b) SubClassOf(:K :L)");
}

#[test]
fn an_inconsistent_ontology_explains_every_entailment_with_its_inconsistency() {
    let o = parse(
        "ClassAssertion(:A :a) ClassAssertion(:B :a) DisjointClasses(:A :B) SubClassOf(:X :Y)",
    );
    let j = explain(&o, &sub("X", "Q"), Options::default())
        .unwrap()
        .unwrap();
    same(
        &j,
        "ClassAssertion(:A :a) ClassAssertion(:B :a) DisjointClasses(:A :B)",
    );
}

#[test]
fn a_timeout_or_interrupt_stops_the_search() {
    let o = parse("SubClassOf(:A :B) SubClassOf(:B :C)");
    let options = Options {
        timeout: Some(Duration::ZERO),
        ..Options::default()
    };
    let e = explain(&o, &sub("A", "C"), options).unwrap_err();
    assert_eq!(e.interruption(), Some(Interruption::TimedOut));

    let options = Options::default();
    options.interrupt.cancel();
    let e = explain_all(&o, &sub("A", "C"), None, options).unwrap_err();
    assert_eq!(e.interruption(), Some(Interruption::Cancelled));
}

#[test]
fn component_kinds_are_not_lost() {
    // Declarations and annotations are not axioms of a justification.
    let o = parse("Declaration(Class(:A)) Declaration(Class(:B)) SubClassOf(:A :B)");
    let j = explain(&o, &sub("A", "B"), Options::default())
        .unwrap()
        .unwrap();
    assert_eq!(j.len(), 1);
    assert!(matches!(
        j.iter().next().unwrap().component,
        Component::SubClassOf(_)
    ));
}

#[test]
fn an_axiom_not_loaded_yet_does_not_spoil_other_explanations() {
    // A datatype definition is not loaded (Coverage::Deferred): the justification of A < B is found anyway.
    let o =
        parse("SubClassOf(:A :B) DatatypeDefinition(:D <http://www.w3.org/2001/XMLSchema#string>)");
    let j = explain(&o, &sub("A", "B"), Options::default())
        .unwrap()
        .unwrap();
    same(&j, "SubClassOf(:A :B)");
    let all = explain_all(&o, &sub("A", "B"), None, Options::default()).unwrap();
    assert_eq!(all.justifications.len(), 1);
    assert!(all.incomplete);
    // Nothing found: the definition might be needed, so the answer is not "not entailed".
    assert!(explain(&o, &sub("A", "Z"), Options::default()).is_err());
    assert!(explain_all(&o, &sub("A", "Z"), None, Options::default()).is_err());
    // Without such an axiom the same question has the answer None, and the result is complete.
    let o = parse("SubClassOf(:A :B)");
    assert_eq!(explain(&o, &sub("A", "Z"), Options::default()), Ok(None));
    assert!(
        !explain_all(&o, &sub("A", "B"), None, Options::default())
            .unwrap()
            .incomplete
    );
}

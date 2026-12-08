//! The stable API (crate root, `imports`, `syntax`; see `docs/api.md`) used end to
//! end: load, classify, query, explain, update incrementally. This file must use nothing else
//! from `pellet`, so that narrowing that removes a stable item fails here.

use std::path::Path;

use horned_owl::model::{AnnotatedComponent, Build, ClassExpression, Component, RcStr, SubClassOf};
use pellet::syntax::{self, Syntax};
use pellet::{
    axiom_report, classify, classify_properties, classify_with, explain, expressivity,
    AxiomGenerator, AxiomSelection, Entailment, Error, Interrupt, Interruption, Options,
    PelletReasoner, Refresh,
};

const ONTOLOGY: &str = "Prefix(:=<http://example.org/t#>)\n\
    Ontology(<http://example.org/t>\n\
    Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D))\n\
    Declaration(NamedIndividual(:a))\n\
    SubClassOf(:A :B) SubClassOf(:B :C) ClassAssertion(:A :a))";

fn iri(name: &str) -> horned_owl::model::IRI<RcStr> {
    Build::<RcStr>::new().iri(format!("http://example.org/t#{name}"))
}

fn class(name: &str) -> ClassExpression<RcStr> {
    ClassExpression::Class(Build::<RcStr>::new().class(format!("http://example.org/t#{name}")))
}

fn load(name: &str) -> pellet::syntax::Read {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("stable_api_{name}.ofn"));
    std::fs::write(&path, ONTOLOGY).unwrap();
    let syntax = Syntax::from_path(&path).unwrap();
    let read = syntax::read_file_lenient(&path, syntax).unwrap();
    std::fs::remove_file(&path).unwrap();
    read
}

#[test]
fn load_classify_query() {
    let read = load("classify");
    assert!(read.complete);
    let ontology = read.ontology;

    let (expressivity, _warnings) = expressivity(&ontology);
    assert!(!format!("{expressivity:?}").is_empty());
    let _ = axiom_report(&ontology);

    let hierarchy = classify(&ontology).unwrap();
    assert!(hierarchy.is_subclass_of(&iri("A"), &iri("C")));
    assert_eq!(hierarchy.subsumers(&iri("A"), true).unwrap().len(), 1);
    assert!(hierarchy
        .types(&iri("a"), false)
        .unwrap()
        .contains(&iri("C")));
    assert!(hierarchy
        .instances(&iri("C"), false)
        .unwrap()
        .contains(&iri("a")));
    assert!(hierarchy.unsatisfiable().is_empty());
    assert!(!hierarchy.to_tsv().is_empty());

    let _properties = classify_properties(&ontology).unwrap();

    let interrupt = Interrupt::default();
    let options = Options {
        interrupt: interrupt.clone(),
        ..Options::default()
    };
    let with = classify_with(&ontology, options).unwrap();
    assert!(with.is_subclass_of(&iri("A"), &iri("B")));

    let selection = AxiomSelection::new([AxiomGenerator::SubClass]);
    assert!(!hierarchy.inferred_axioms(&selection).is_empty());
}

#[test]
fn explain_and_update() {
    let ontology = load("explain").ontology;
    let entailment = Entailment::SubClassOf {
        sub: class("A"),
        sup: class("C"),
    };
    let justification = explain(&ontology, &entailment, Options::default())
        .unwrap()
        .unwrap();
    assert_eq!(justification.len(), 2);

    let mut reasoner = PelletReasoner::new(ontology);
    assert_eq!(reasoner.is_consistent(), Ok(true));
    assert_eq!(reasoner.is_subclass_of(&iri("A"), &iri("D")), Ok(false));
    let axiom: AnnotatedComponent<RcStr> = Component::SubClassOf(SubClassOf {
        sub: class("C"),
        sup: class("D"),
    })
    .into();
    assert!(reasoner.insert(axiom));
    assert!(reasoner.is_dirty());
    assert_eq!(reasoner.is_subclass_of(&iri("A"), &iri("D")), Ok(true));
    assert!(matches!(
        reasoner.last_refresh(),
        Some(Refresh::Reclassified)
    ));
}

#[test]
fn version_is_the_package_version() {
    let version: &str = pellet::VERSION;
    assert_eq!(version, env!("CARGO_PKG_VERSION"));
}

#[test]
fn the_error_tells_its_cases_apart() {
    for (error, text) in [
        (Error::Inconsistent, "ontology is inconsistent"),
        (Error::Unsupported("x".into()), "unsupported: x"),
        (Error::from(Interruption::TimedOut), "run "),
    ] {
        assert!(error.to_string().starts_with(text), "{error}");
        let stopped = matches!(error, Error::Interrupted(_));
        assert_eq!(error.interruption().is_some(), stopped);
    }
}

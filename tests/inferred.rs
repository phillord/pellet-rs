//! Inferred axioms as horned-owl axioms (`ClassHierarchy::inferred_axioms`), and their round
//! trip through the OWL syntaxes.

use std::collections::BTreeSet;
use std::rc::Rc;

use horned_owl::io::{ofn, owx, rdf, ParserConfiguration, RDFParserConfiguration};
use horned_owl::model::{
    AnnotatedComponent, Component, MutableOntology, RcAnnotatedComponent, RcStr,
};
use horned_owl::ontology::component_mapped::ComponentMappedOntology;
use horned_owl::ontology::set::SetOntology;
use pellet::{classify, AxiomGenerator, AxiomSelection, ClassHierarchy};

type Axioms = BTreeSet<AnnotatedComponent<RcStr>>;

const PREFIXES: &str = "Prefix(:=<http://example.org/t#>)\n\
                        Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n";

fn parse(body: &str) -> SetOntology<RcStr> {
    let text = format!("{PREFIXES}Ontology(<http://example.org/t>\n{body}\n)");
    ofn::reader::read(&mut text.as_bytes(), ParserConfiguration::default())
        .unwrap()
        .0
}

/// The axioms written in `body`, [`normalised`].
fn axioms(body: &str) -> Axioms {
    normalised(logical(&parse(body)))
}

/// The inferred axioms of a consistent `hierarchy`, [`normalised`].
fn inferred(hierarchy: &ClassHierarchy<RcStr>, selection: &AxiomSelection) -> Axioms {
    normalised(hierarchy.inferred_axioms(selection).unwrap())
}

/// The axioms of `ontology`, leaving out declarations and the ontology's own name.
fn logical(ontology: &SetOntology<RcStr>) -> Axioms {
    ontology
        .iter()
        .filter(|ac| {
            matches!(
                ac.component,
                Component::SubClassOf(_)
                    | Component::EquivalentClasses(_)
                    | Component::ClassAssertion(_)
            )
        })
        .cloned()
        .collect()
}

fn hierarchy(body: &str) -> ClassHierarchy<RcStr> {
    classify(&parse(body)).unwrap()
}

fn only(generator: AxiomGenerator) -> AxiomSelection {
    AxiomSelection::new([generator])
}

/// A chain with an equivalence, an unsatisfiable class and two individuals (EL).
const EL: &str = "SubClassOf(:A :B) SubClassOf(:B :C) EquivalentClasses(:C :D) \
                  SubClassOf(:U :A) SubClassOf(:U owl:Nothing) \
                  ClassAssertion(:A :a) ClassAssertion(:C :c)";

/// The same entailments with a union, which the EL classifier does not take.
const NOT_EL: &str = "SubClassOf(:A :B) SubClassOf(ObjectUnionOf(:B :E) :C) \
                      EquivalentClasses(:C :D) SubClassOf(:E :C) \
                      SubClassOf(:U :A) SubClassOf(:U ObjectComplementOf(:A)) \
                      ClassAssertion(:A :a) ClassAssertion(:C :c)";

#[test]
fn direct_axioms_of_each_category() {
    let h = hierarchy(EL);
    assert_eq!(
        inferred(&h, &AxiomSelection::default()),
        axioms(
            "SubClassOf(:A :B) SubClassOf(:B :C) SubClassOf(:B :D) \
             SubClassOf(:U owl:Nothing)"
        )
    );
    assert_eq!(
        inferred(&h, &only(AxiomGenerator::EquivalentClass)),
        axioms("EquivalentClasses(:C :D) EquivalentClasses(owl:Nothing :U)")
    );
    assert_eq!(
        inferred(&h, &only(AxiomGenerator::ClassAssertion)),
        axioms("ClassAssertion(:A :a) ClassAssertion(:C :c) ClassAssertion(:D :c)")
    );
}

#[test]
fn indirect_axioms_include_the_direct_ones() {
    let h = hierarchy(EL);
    let all = inferred(&h, &AxiomSelection::every_category().with_indirect());
    assert_eq!(
        all,
        axioms(
            "SubClassOf(:A :B) SubClassOf(:A :C) SubClassOf(:A :D) \
             SubClassOf(:B :C) SubClassOf(:B :D) SubClassOf(:U owl:Nothing) \
             EquivalentClasses(:C :D) EquivalentClasses(owl:Nothing :U) \
             ClassAssertion(:A :a) ClassAssertion(:B :a) ClassAssertion(:C :a) \
             ClassAssertion(:D :a) ClassAssertion(:C :c) ClassAssertion(:D :c)"
        )
    );
    assert!(inferred(&h, &AxiomSelection::every_category()).is_subset(&all));
}

#[test]
fn the_tableau_classification_gives_axioms_too() {
    assert_eq!(
        inferred(&hierarchy(NOT_EL), &AxiomSelection::every_category()),
        axioms(
            "SubClassOf(:A :B) SubClassOf(:B :C) SubClassOf(:B :D) \
             SubClassOf(:E :C) SubClassOf(:E :D) SubClassOf(:U owl:Nothing) \
             EquivalentClasses(:C :D) EquivalentClasses(owl:Nothing :U) \
             ClassAssertion(:A :a) ClassAssertion(:C :c) ClassAssertion(:D :c)"
        )
    );
}

#[test]
fn a_class_equivalent_to_thing_is_stated_as_an_equivalence() {
    let h = hierarchy("SubClassOf(owl:Thing :T) SubClassOf(:A :B)");
    assert_eq!(
        inferred(&h, &AxiomSelection::every_category()),
        axioms("EquivalentClasses(owl:Thing :T) SubClassOf(:A :B) SubClassOf(:B :T)")
    );
}

#[test]
fn an_inconsistent_ontology_has_no_inferred_axioms() {
    let h = hierarchy("SubClassOf(:A owl:Nothing) ClassAssertion(:A :a)");
    assert!(!h.is_consistent());
    let selection = AxiomSelection::every_category();
    assert_eq!(h.inferred_axioms(&selection), None);
    assert!(h.inferred_ontology(&selection).is_none());
}

/// `ontology` written in each syntax and read back.
fn reloaded(ontology: &SetOntology<RcStr>) -> [(&'static str, SetOntology<RcStr>); 3] {
    let mapped: ComponentMappedOntology<RcStr, Rc<AnnotatedComponent<RcStr>>> =
        ontology.iter().cloned().collect();
    let functional = ofn::writer::write(Vec::new(), &mapped, None).unwrap();
    let xml = owx::writer::write(Vec::new(), &mapped, None).unwrap();
    let triples = rdf::writer::write(Vec::new(), &mapped, None).unwrap();
    let config = ParserConfiguration::default;
    let (graph, incomplete) = rdf::reader::read::<_, RcAnnotatedComponent, _, _>(
        &mut &triples[..],
        RDFParserConfiguration::default(),
    )
    .unwrap();
    assert!(incomplete.is_complete(), "{incomplete:?}");
    [
        (
            "ofn",
            ofn::reader::read(&mut &functional[..], config()).unwrap().0,
        ),
        ("owx", owx::reader::read(&mut &xml[..], config()).unwrap().0),
        ("rdf", graph.into()),
    ]
}

/// With the members of each equivalence sorted: a syntax need not keep their order.
fn normalised(axioms: Axioms) -> Axioms {
    axioms
        .into_iter()
        .map(|mut ac| {
            if let Component::EquivalentClasses(set) = &mut ac.component {
                set.0.sort();
            }
            ac
        })
        .collect()
}

#[test]
fn inferred_axioms_survive_writing_and_reloading() {
    let selection = AxiomSelection::every_category();
    for premise in [EL, NOT_EL] {
        let h = hierarchy(premise);
        let expected = h.inferred_axioms(&selection).unwrap();
        let ontology = h.inferred_ontology(&selection).unwrap();
        assert_eq!(logical(&ontology), expected);
        for (syntax, read) in reloaded(&ontology) {
            assert_eq!(
                normalised(logical(&read)),
                normalised(expected.clone()),
                "{syntax}"
            );
            // Classifying what was read back entails the same again.
            let again = classify(&read).unwrap();
            assert_eq!(
                inferred(&again, &selection),
                normalised(expected.clone()),
                "{syntax}"
            );
        }
    }
}

#[test]
fn the_input_with_its_inferred_axioms_classifies_the_same() {
    let selection = AxiomSelection::every_category().with_indirect();
    let mut ontology = parse(NOT_EL);
    let before = classify(&ontology).unwrap();
    // Every entity of the premise is in an inferred axiom, so this declares them all, which
    // RDF needs.
    for ac in before.inferred_ontology(&selection).unwrap() {
        ontology.insert(ac);
    }
    for (syntax, read) in reloaded(&ontology) {
        let after = classify(&read).unwrap();
        assert_eq!(
            inferred(&after, &selection),
            inferred(&before, &selection),
            "{syntax}"
        );
    }
}

#[test]
fn the_default_selection_is_robots() {
    let selection = AxiomSelection::default();
    assert_eq!(selection, only(AxiomGenerator::SubClass));
    assert!(!selection.include_indirect);
}

/// RDF has no n-ary equivalence, so only the entailments of a larger set need survive.
#[test]
fn a_larger_equivalence_set_keeps_its_entailments() {
    let selection = only(AxiomGenerator::EquivalentClass);
    let h = hierarchy("EquivalentClasses(:A :B :C)");
    let expected = inferred(&h, &selection);
    assert_eq!(expected, axioms("EquivalentClasses(:A :B :C)"));
    for (syntax, read) in reloaded(&h.inferred_ontology(&selection).unwrap()) {
        assert_eq!(
            inferred(&classify(&read).unwrap(), &selection),
            expected,
            "{syntax}"
        );
        if syntax != "rdf" {
            assert_eq!(normalised(logical(&read)), expected, "{syntax}");
        }
    }
}

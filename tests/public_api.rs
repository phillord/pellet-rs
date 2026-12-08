//! The public API (`pellet::classify`, `pellet::PelletReasoner`) on small ontologies.

use std::collections::BTreeSet;

use horned_owl::io::{ofn, ParserConfiguration};
use horned_owl::model::{AnnotatedComponent, ArcStr, Build, ForIRI, RcStr, SubClassOf, IRI};
use horned_owl::model::{ClassExpression, Component, Individual};
use horned_owl::ontology::set::SetOntology;
mod common;
use common::chain_axioms;
use pellet::reasoner::{GoldStandardAdapter, Reasoner};
use pellet::reasoner::{OWL_NOTHING as NOTHING, OWL_THING as THING};
use pellet::{classify, Error, PelletReasoner};

fn parse<A: ForIRI>(body: &str) -> SetOntology<A> {
    let text =
        format!("Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n{body}\n)");
    ofn::reader::read(
        &mut text.as_bytes(),
        ParserConfiguration::new(Build::<A>::new()),
    )
    .unwrap()
    .0
}

fn iri<A: ForIRI>(name: &str) -> IRI<A> {
    let full = if name.starts_with("http") {
        name.to_string()
    } else {
        format!("http://example.org/t#{name}")
    };
    Build::<A>::new().iri(full)
}

fn set<A: ForIRI>(names: &[&str]) -> Option<BTreeSet<IRI<A>>> {
    Some(names.iter().map(|n| iri(n)).collect())
}

const CHAIN: &str = "SubClassOf(:A :B) SubClassOf(:B :C) EquivalentClasses(:C :D) \
                     SubClassOf(:U :A) SubClassOf(:U :Z) DisjointClasses(:A :Z)";

fn queries<A: ForIRI>() {
    let h = classify(&parse::<A>(CHAIN)).unwrap();
    assert_eq!(h.subsumers(&iri("A"), false), set(&["B", "C", "D", THING]));
    assert_eq!(h.subsumers(&iri("A"), true), set(&["B"]));
    assert_eq!(h.subsumers(&iri("B"), true), set(&["C", "D"]));
    assert_eq!(h.subclasses(&iri("C"), true), set(&["B"]));
    assert_eq!(
        h.subclasses(&iri("C"), false),
        set(&["A", "B", "U", NOTHING])
    );
    assert_eq!(h.equivalents(&iri("C")), set(&["D"]));
    assert_eq!(h.subsumers(&iri("Nope"), false), None);
    assert!(h.is_subclass_of(&iri("A"), &iri("D")));
    assert!(!h.is_subclass_of(&iri("D"), &iri("A")));
    assert!(h.is_subclass_of(&iri("A"), &iri(THING)));
    // U is unsatisfiable, so below everything.
    assert!(h.is_unsatisfiable(&iri("U")));
    assert!(!h.is_unsatisfiable(&iri("A")));
    assert!(h.is_subclass_of(&iri("U"), &iri("Z")));
    assert_eq!(h.unsatisfiable(), set(&["U"]).unwrap());
    // A class the ontology does not mention is unconstrained.
    assert!(h.is_subclass_of(&iri("Nope"), &iri(THING)));
    assert!(!h.is_subclass_of(&iri("Nope"), &iri("A")));
}

#[test]
fn classify_answers_queries_over_rc_iris() {
    queries::<RcStr>();
}

#[test]
fn classify_is_generic_over_the_iri_type() {
    queries::<ArcStr>();
    queries::<String>();
}

#[test]
fn an_inconsistent_ontology_has_no_classification() {
    let mut r = PelletReasoner::new(parse::<RcStr>(
        "SubClassOf(<http://www.w3.org/2002/07/owl#Thing> :A) SubClassOf(:A :B) DisjointClasses(:A :B)",
    ));
    assert_eq!(classify(r.ontology()).unwrap_err(), Error::Inconsistent);
    assert_eq!(r.is_consistent(), Ok(false));
    assert_eq!(r.flush(), Ok(()));
    assert!(r.warnings().unwrap().is_empty());
    assert!(!r.is_dirty());
    assert_eq!(r.hierarchy().unwrap_err(), Error::Inconsistent);
    assert_eq!(
        r.is_subclass_of(&iri("B"), &iri("A")),
        Err(Error::Inconsistent)
    );
    assert_eq!(r.subsumers(&iri("A"), false), Err(Error::Inconsistent));
    // The verdict goes when the ontology does.
    let all: Vec<_> = r.ontology().iter().cloned().collect();
    for ax in all {
        r.remove(&ax);
    }
    assert_eq!(r.is_consistent(), Ok(true));
    assert!(r.hierarchy().is_ok());
}

#[test]
fn classify_declines_what_neither_classifier_handles() {
    let body = "SubClassOf(:A DataSomeValuesFrom(:d <http://www.w3.org/2001/XMLSchema#QName>))";
    let err = classify(&parse::<RcStr>(body)).unwrap_err();
    assert!(err.to_string().starts_with("unsupported: "), "{body}");
}

/// TASK-113: the top role in a restriction or a domain is classified (by the tableau), not declined.
#[test]
fn classify_answers_the_top_role_in_a_restriction_or_domain() {
    let h = classify(&parse::<RcStr>(
        "SubClassOf(:A ObjectSomeValuesFrom(<http://www.w3.org/2002/07/owl#topObjectProperty> :B))
         ObjectPropertyDomain(<http://www.w3.org/2002/07/owl#topObjectProperty> :Z)",
    ))
    .unwrap();
    assert!(h.is_subclass_of(&iri("A"), &iri("Z")));
}

/// A node made after a restriction over the top role arrived gets it too, with the top role
/// named as a super-property as well.
#[test]
fn a_universal_over_the_top_role_reaches_later_successors() {
    let top = "<http://www.w3.org/2002/07/owl#topObjectProperty>";
    let h = classify(&parse::<RcStr>(&format!(
        "SubObjectPropertyOf(:r {top})
         SubClassOf(:A ObjectAllValuesFrom({top} :B))
         SubClassOf(:A ObjectSomeValuesFrom(:r ObjectSomeValuesFrom(:r :C)))
         DisjointClasses(:B :C)"
    )))
    .unwrap();
    assert!(h.is_unsatisfiable(&iri("A")));
    assert!(!h.is_unsatisfiable(&iri("C")));
}

const BOTTOM: &str = "<http://www.w3.org/2002/07/owl#bottomObjectProperty>";
const TOP: &str = "<http://www.w3.org/2002/07/owl#topObjectProperty>";

#[test]
fn the_bottom_role_has_no_edges() {
    // As Pellet (gold standard): `A` and the sub-role's users are empty.
    let h = classify(&parse::<RcStr>(&format!(
        "SubClassOf(:A ObjectSomeValuesFrom({BOTTOM} <http://www.w3.org/2002/07/owl#Thing>))
         SubObjectPropertyOf(:r {BOTTOM}) SubClassOf(:C ObjectSomeValuesFrom(:r :B))
         SubObjectPropertyOf({BOTTOM} :s) SubClassOf(:D ObjectSomeValuesFrom(:s :B))"
    )))
    .unwrap();
    assert!(h.is_unsatisfiable(&iri("A")));
    assert!(h.is_unsatisfiable(&iri("C")));
    assert!(!h.is_unsatisfiable(&iri("D")));
    assert!(!h.is_unsatisfiable(&iri("B")));
}

#[test]
fn an_individual_with_a_bottom_role_edge_is_inconsistent() {
    // W3C New-Feature-BottomObjectProperty-001.
    let error = classify(&parse::<RcStr>(&format!(
        "ClassAssertion(ObjectSomeValuesFrom({BOTTOM} <http://www.w3.org/2002/07/owl#Thing>) :i)"
    )))
    .unwrap_err();
    assert_eq!(error, Error::Inconsistent);
}

#[test]
fn the_top_role_is_above_the_other_roles() {
    // Gold standard: `r` is a sub-role of the top role, which has a range;
    // the range holds of Top (reflexivity), and the sub-role gets no
    // domain from the top role because there is none.
    let h = classify(&parse::<RcStr>(&format!(
        "SubObjectPropertyOf(:r {TOP}) ObjectPropertyRange({TOP} :Z)
         SubClassOf(:A ObjectSomeValuesFrom(:r :B))
         SubClassOf(ObjectSomeValuesFrom(:r :C) :X) SubClassOf(:B :C)"
    )))
    .unwrap();
    assert!(h.is_subclass_of(&iri("A"), &iri("X")));
    assert!(h.is_subclass_of(&iri("B"), &iri("Z")));
    assert!(h.is_subclass_of(&iri("A"), &iri("Z")));
    assert!(!h.is_subclass_of(&iri("A"), &iri("B")));
}

/// Whether `class` is unsatisfiable in `body`, by the tableau (the top role is not EL).
fn tableau_unsatisfiable(body: &str, class: &str) -> bool {
    let ont = parse::<RcStr>(body);
    GoldStandardAdapter::default()
        .is_unsatisfiable(&ont, &format!("http://example.org/t#{class}"))
        .unwrap()
}

#[test]
fn all_values_over_the_top_role_reaches_every_node() {
    // `A` puts `B` on every node, including one two edges away.
    let body = format!(
        "SubClassOf(:A ObjectAllValuesFrom({TOP} :B))
         SubClassOf(:A ObjectSomeValuesFrom(:r ObjectSomeValuesFrom(:s :N)))
         SubClassOf(:N ObjectComplementOf(:B))
         SubClassOf(:C ObjectAllValuesFrom(ObjectInverseOf({TOP}) :D))
         SubClassOf(:C ObjectSomeValuesFrom(:r :E))
         SubClassOf(:E ObjectComplementOf(:D))
         SubClassOf(:F ObjectAllValuesFrom({TOP} :B))
         SubClassOf(:F ObjectSomeValuesFrom(:r :B))"
    );
    assert!(tableau_unsatisfiable(&body, "A"));
    assert!(tableau_unsatisfiable(&body, "C"));
    assert!(!tableau_unsatisfiable(&body, "F"));
    assert!(!tableau_unsatisfiable(&body, "N"));
}

#[test]
fn all_values_over_the_top_role_applies_to_the_whole_ontology() {
    let body = format!(
        "SubClassOf(<http://www.w3.org/2002/07/owl#Thing> ObjectAllValuesFrom({TOP} :B))
         SubClassOf(:C ObjectComplementOf(:B))"
    );
    assert!(tableau_unsatisfiable(&body, "C"));
    assert!(!tableau_unsatisfiable(&body, "B"));
}

#[test]
fn the_reasoner_reclassifies_after_changes() {
    let mut r = PelletReasoner::new(parse::<RcStr>("SubClassOf(:A :B) SubClassOf(:C :D)"));
    assert!(r.is_consistent().unwrap());
    assert!(!r.is_subclass_of(&iri("B"), &iri("C")).unwrap());

    let bridge: AnnotatedComponent<RcStr> = Component::SubClassOf(SubClassOf {
        sub: ClassExpression::Class(Build::new().class("http://example.org/t#B")),
        sup: ClassExpression::Class(Build::new().class("http://example.org/t#C")),
    })
    .into();
    assert!(r.insert(bridge.clone()));
    assert!(!r.insert(bridge.clone()));
    assert!(r.is_subclass_of(&iri("A"), &iri("D")).unwrap());
    assert_eq!(r.subsumers(&iri("A"), true).unwrap(), set(&["B"]));

    assert!(r.remove(&bridge));
    assert!(!r.is_subclass_of(&iri("A"), &iri("D")).unwrap());
}

#[test]
fn classify_uses_the_tableau_outside_el() {
    let h = classify(&parse::<RcStr>(
        "SubClassOf(:A ObjectUnionOf(:B :C)) SubClassOf(:B :D) SubClassOf(:C :D) \
         SubObjectPropertyOf(:r ObjectInverseOf(:s)) EquivalentClasses(:E ObjectIntersectionOf(:B :C)) \
         DisjointClasses(:B :C)",
    ))
    .unwrap();
    assert!(h.is_subclass_of(&iri("A"), &iri("D")));
    assert!(!h.is_subclass_of(&iri("D"), &iri("A")));
    assert_eq!(h.subsumers(&iri("A"), true), set(&["D"]));
    assert_eq!(h.unsatisfiable(), set(&["E"]).unwrap());
}

#[test]
fn the_reasoner_declines_and_recovers() {
    let mut r = PelletReasoner::new(parse::<RcStr>(
        "SubClassOf(:A DataSomeValuesFrom(:d <http://www.w3.org/2001/XMLSchema#QName>))",
    ));
    assert!(r.is_consistent().is_err());
    assert!(r.hierarchy().is_err());
    // Removing the declined axiom leaves an EL ontology.
    let all: Vec<_> = r.ontology().iter().cloned().collect();
    for ax in all {
        r.remove(&ax);
    }
    assert!(r.is_consistent().unwrap());
}

/// A chain of classes, classified on the test thread. How deep it can be made is limited by
/// the saturation, which is quadratic in the length of a chain (it stores every subsumer); the
/// recursion limits are tested in the unit tests of the taxonomy builder and printer.
#[test]
fn a_long_chain_classifies() {
    let n = 300;
    let h = classify(&parse::<RcStr>(&chain_axioms(n))).unwrap();
    let (bottom, top) = (iri("C0"), iri(&format!("C{}", n - 1)));
    assert!(h.is_subclass_of(&bottom, &top));
    assert!(!h.is_subclass_of(&top, &bottom));
    assert_eq!(h.subsumers(&bottom, true), set(&["C1"]));
    assert_eq!(h.subsumers(&top, true), set(&[THING]));
    assert_eq!(h.subsumers(&bottom, false).unwrap().len(), n);
}

/// Pellet's `RoleChainCache.createSuperRoleFor` reuses an existing super role as the stand-in for a
/// chain prefix, which is unsound: `a o b <= c` and `c2 <= c` make its cache believe `c2 o d <= e`,
/// so Pellet derives `A <= D` although the axioms do not entail it (TASK-100). pellet-rs uses a
/// stand-in per distinct prefix and does not derive it (TASK-257; the tableau and HermiT agree).
#[test]
fn role_chain_prefix_reuse_is_not_overgeneral() {
    let h = classify(&parse::<RcStr>(
        "Declaration(ObjectProperty(:c)) \
         SubObjectPropertyOf(ObjectPropertyChain(:a :b) :c) \
         SubObjectPropertyOf(ObjectPropertyChain(:a :b :d) :e) \
         SubObjectPropertyOf(:c2 :c) \
         SubClassOf(:A ObjectSomeValuesFrom(:c2 :B)) \
         SubClassOf(:B ObjectSomeValuesFrom(:d :C)) \
         EquivalentClasses(:D ObjectSomeValuesFrom(:e :C))",
    ))
    .unwrap();
    assert!(!h.is_subclass_of(&iri("A"), &iri("D")));
}

#[test]
fn individuals_have_types_and_direct_types() {
    let h = classify(&parse::<RcStr>(
        "SubClassOf(:A :B) EquivalentClasses(:B :B2) SubClassOf(:B :C) \
         ClassAssertion(:A :i) ClassAssertion(:C :j) Declaration(NamedIndividual(:k)) \
         ClassAssertion(ObjectSomeValuesFrom(:r :A) :j) \
         EquivalentClasses(:HasA ObjectSomeValuesFrom(:r :B))",
    ))
    .unwrap();
    assert_eq!(h.individuals().count(), 3);
    assert_eq!(
        h.types(&iri("i"), false),
        set(&["A", "B", "B2", "C", THING])
    );
    assert_eq!(h.types(&iri("i"), true), set(&["A"]));
    assert_eq!(h.types(&iri("j"), true), set(&["C", "HasA"]));
    assert_eq!(h.types(&iri("k"), false), set(&[THING]));
    assert_eq!(h.types(&iri("k"), true), set(&[THING]));
    assert_eq!(h.types(&iri("absent"), false), None);
}

#[test]
fn role_assertions_give_domains_ranges_and_chains() {
    let h = classify(&parse::<RcStr>(
        "ObjectPropertyDomain(:r :D) ObjectPropertyRange(:r :R) SubObjectPropertyOf(:r :s) \
         ObjectPropertyDomain(:t :T) SubObjectPropertyOf(ObjectPropertyChain(:r :r) :t) \
         ObjectPropertyAssertion(:r :a :b) ObjectPropertyAssertion(:r :b :c)",
    ))
    .unwrap();
    assert_eq!(h.types(&iri("a"), true), set(&["D", "T"]));
    assert_eq!(h.types(&iri("b"), true), set(&["D", "R"]));
    assert_eq!(h.types(&iri("c"), true), set(&["R"]));
}

#[test]
fn same_individuals_share_types_and_different_ones_are_reported() {
    let h = classify(&parse::<RcStr>(
        "SameIndividual(:a :b :c) DifferentIndividuals(:c :d) ClassAssertion(:A :a) \
         ClassAssertion(:B :c)",
    ))
    .unwrap();
    assert_eq!(h.same_individuals(&iri("a")), set(&["b", "c"]));
    assert_eq!(h.same_individuals(&iri("d")), set(&[]));
    assert_eq!(h.different_individuals(&iri("a")), set(&["d"]));
    assert_eq!(h.different_individuals(&iri("d")), set(&["a", "b", "c"]));
    assert_eq!(h.types(&iri("b"), true), set(&["A", "B"]));
}

#[test]
fn contradictory_individuals_are_inconsistent() {
    for body in [
        "SameIndividual(:a :b) DifferentIndividuals(:a :b)",
        "DisjointClasses(:A :B) ClassAssertion(:A :i) ClassAssertion(:B :i)",
        "SubClassOf(:A owl:Nothing) ClassAssertion(:A :i)",
        "SubClassOf(:A ObjectSomeValuesFrom(:r :B)) DisjointClasses(:A :B) ObjectPropertyDomain(:r :A) \
         ObjectPropertyAssertion(:r :i :j) ClassAssertion(:B :j) ClassAssertion(:A :j)",
    ] {
        let found = classify(&parse::<RcStr>(&body.replace("owl:Nothing", "<http://www.w3.org/2002/07/owl#Nothing>")));
        assert_eq!(found.unwrap_err(), Error::Inconsistent, "{body}");
    }
}

/// Compile-time check (TASK-184): the result and option types a user holds can move between
/// and be shared across threads, for the thread-safe IRI backing `ArcStr`.
///
/// `KnowledgeBase` and `PelletReasoner` are included since TASK-193 (the saturation cache holds
/// `Arc<CachedNode>`, and `Control` keeps its clock and counters in atomics).
#[test]
fn public_types_are_send_sync() {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<GoldStandardAdapter>();
    assert_send_sync::<pellet::reasoner::Classification>();
    assert_send_sync::<pellet::reasoner::NullReasoner>();
    assert_send_sync::<pellet::Options>();
    assert_send_sync::<pellet::Interrupt>();
    assert_send_sync::<pellet::Interruption>();
    assert_send_sync::<pellet::Progress>();
    assert_send_sync::<pellet::options::Control>();
    assert_send_sync::<pellet::kb::KnowledgeBase<ArcStr>>();
    assert_send_sync::<pellet::PelletReasoner<ArcStr>>();
    assert_send_sync::<pellet::Error>();
    assert_send_sync::<pellet::taxonomy::Taxonomy<String>>();
    assert_send_sync::<pellet::PropertyTaxonomy<ArcStr>>();
    assert_send_sync::<pellet::Explanations<ArcStr>>();
    assert_send_sync::<pellet::Justification<ArcStr>>();
    assert_send_sync::<Box<dyn pellet::ProgressMonitor>>();
    assert_send_sync::<Box<dyn Reasoner + Send + Sync>>();
}

/// Runtime counterpart of `public_types_are_send_sync` (TASK-232): a `PelletReasoner<ArcStr>`
/// moved into a spawned thread classifies there, including after it has already been used on
/// the parent thread (so any caches it holds cross the thread boundary populated).
#[test]
fn a_reasoner_can_be_moved_to_a_thread_and_classify() {
    let body = "SubClassOf(:A ObjectUnionOf(:B :C)) SubClassOf(:B :D) SubClassOf(:C :D) \
                SubClassOf(:E ObjectSomeValuesFrom(:r :A)) DisjointClasses(:B :C)";
    let mut r = PelletReasoner::new(parse::<ArcStr>(body));
    assert!(r.is_subclass_of(&iri("B"), &iri("D")).unwrap());

    let handle = std::thread::spawn(move || {
        assert!(r.is_consistent().unwrap());
        assert!(r.is_subclass_of(&iri("A"), &iri("D")).unwrap());
        assert!(!r.is_subclass_of(&iri("D"), &iri("A")).unwrap());
        r
    });
    let mut r = handle
        .join()
        .expect("classifying on another thread panicked");
    assert!(r.is_subclass_of(&iri("A"), &iri("D")).unwrap());
}

/// The concept tests start from the ABox completed once, with its open branches (`a` is `A` or
/// `B`); a clash of the tested concept with the alternative the ABox chose backtracks into that
/// branch, where the test's own node is made again. Whichever alternative the ABox chose first,
/// one of the two concepts needs the other.
#[test]
fn a_concept_test_can_backtrack_into_the_branches_of_the_abox() {
    let h = classify(&parse::<RcStr>(
        "ClassAssertion(ObjectUnionOf(:A :B) :a) DisjointClasses(:A :B) \
         EquivalentClasses(:CA ObjectIntersectionOf(ObjectOneOf(:a) :A)) \
         EquivalentClasses(:CB ObjectIntersectionOf(ObjectOneOf(:a) :B)) \
         EquivalentClasses(:CAB ObjectIntersectionOf(ObjectOneOf(:a) :A :B))",
    ))
    .unwrap();
    assert_eq!(h.unsatisfiable(), set(&["CAB"]).unwrap());
}

/// Instance checks start from the same completed ABox, adding to its individuals. Here `a` has
/// at most one `r` value or at most one `s` value, so the ABox merged `b` with `c` or `d` with
/// `e`: asking that pair to be different backtracks into the branch, where the addition is
/// made again, and the other questions then meet a merged individual (TASK-282).
#[test]
fn an_instance_check_can_backtrack_into_the_branches_of_the_abox() {
    let ontology = parse::<RcStr>(
        "ClassAssertion(ObjectUnionOf(ObjectMaxCardinality(1 :r) ObjectMaxCardinality(1 :s)) :a) \
         ObjectPropertyAssertion(:r :a :b) ObjectPropertyAssertion(:r :a :c) \
         ObjectPropertyAssertion(:s :a :d) ObjectPropertyAssertion(:s :a :e) \
         ClassAssertion(ObjectUnionOf(:A :B) :b) ClassAssertion(ObjectUnionOf(:A :B) :d) \
         DisjointClasses(:A :B) SubClassOf(:A :E) SubClassOf(:B :E)",
    );
    // One knowledge base, so the checks share the completed ABox.
    let mut kb = pellet::kb::load::load(&ontology).kb;
    let individual = |kb: &mut pellet::kb::KnowledgeBase<RcStr>, name: &str| {
        kb.individual(&Individual::Named(
            Build::<RcStr>::new().named_individual(iri::<RcStr>(name).to_string()),
        ))
    };
    let [b, c, d, e] = ["b", "c", "d", "e"].map(|n| individual(&mut kb, n));
    let [class_a, class_b, class_e] = ["A", "B", "E"].map(|n| {
        let id = kb.class(&iri(n));
        kb.terms.class(id)
    });
    for _ in 0..2 {
        for (x, y) in [(b, c), (d, e)] {
            assert!(!kb.is_same_individual(x, y).unwrap());
        }
        for x in [b, d] {
            assert!(!kb.is_instance_of(x, class_a).unwrap());
            assert!(!kb.is_instance_of(x, class_b).unwrap());
            assert!(kb.is_instance_of(x, class_e).unwrap());
        }
    }
}

/// A concept test that starts from the completed ABox gives its new root what the universal
/// restrictions over the top role elsewhere put on every individual (TASK-267).
#[test]
fn a_concept_test_from_the_completed_abox_meets_the_top_universals() {
    let ontology = parse::<RcStr>(
        "EquivalentClasses(:N ObjectOneOf(:a)) \
         ClassAssertion(ObjectAllValuesFrom(<http://www.w3.org/2002/07/owl#topObjectProperty> :B) :a) \
         DisjointClasses(:B :C)",
    );
    let hierarchy = classify(&ontology).unwrap();
    assert!(hierarchy.is_unsatisfiable(&iri("C")));
    assert!(hierarchy.is_subclass_of(&iri(THING), &iri("B")));
}

/// A class expression given to a prepared knowledge base can name a data property the
/// ontology does not: what was prepared before is not used for it (TASK-267).
#[test]
fn a_new_data_property_in_a_query_prepares_the_knowledge_base_again() {
    use horned_owl::model::{DataRange, Datatype, FacetRestriction, Literal};
    use horned_owl::vocab::Facet;
    use pellet::kb::load::{class_term, load};

    let build = Build::<RcStr>::new();
    let xsd = |name: &str| build.iri(format!("http://www.w3.org/2001/XMLSchema#{name}"));
    let bound = |f: Facet, lexical: &str| FacetRestriction {
        f,
        l: Literal::Datatype {
            literal: lexical.into(),
            datatype_iri: xsd("integer"),
        },
    };
    let mut kb = load(&parse::<RcStr>("SubClassOf(:A :B)")).kb;
    assert!(kb.is_consistent().unwrap());
    let top = kb.terms.top();
    assert!(kb.is_satisfiable(top).unwrap());
    // No integer is between 1 and 2.
    let none = ClassExpression::DataSomeValuesFrom {
        dp: build.data_property("http://example.org/t#new"),
        dr: DataRange::DatatypeRestriction(
            Datatype(xsd("integer")),
            vec![
                bound(Facet::MinExclusive, "1"),
                bound(Facet::MaxExclusive, "2"),
            ],
        ),
    };
    let term = class_term(&mut kb, &none).unwrap();
    assert!(!kb.is_satisfiable(term).unwrap());
}

/// TASK-275. A class the ontology does not have is still below what is equivalent to `Thing`.
#[test]
fn everything_is_below_a_class_equivalent_to_thing() {
    let o = parse::<RcStr>("EquivalentClasses(<http://www.w3.org/2002/07/owl#Thing> :X)");
    let h = classify(&o).unwrap();
    assert!(h.is_subclass_of(&iri("Nope"), &iri(THING)));
    assert!(h.is_subclass_of(&iri("Nope"), &iri("X")));
}

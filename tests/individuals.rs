//! Individual queries on `PelletReasoner`: types, instances, same and different individuals and
//! object property values (TASK-72).

use std::collections::BTreeSet;

use horned_owl::io::{ofn, ParserConfiguration};
use horned_owl::model::{
    Build, ClassExpression, DataProperty, Literal, ObjectPropertyExpression, RcStr, IRI,
};
use pellet::reasoner::OWL_THING as THING;
use pellet::{Error, Options, PelletReasoner};

/// Alice and Carol are the same, since `dan` has two parents and `hasParent` is functional.
const FAMILY: &str = "\
    SubObjectPropertyOf(:hasKid :hasChild) InverseObjectProperties(:hasChild :hasParent) \
    FunctionalObjectProperty(:hasParent) \
    EquivalentClasses(:Parent ObjectSomeValuesFrom(:hasChild :Person)) \
    SubClassOf(:Person :Animal) ObjectPropertyDomain(:hasChild :Person) \
    ClassAssertion(:Person :alice) ObjectPropertyAssertion(:hasKid :alice :bob) \
    ObjectPropertyAssertion(:hasKid :carol :bob) ClassAssertion(:Person :dan) \
    ObjectPropertyAssertion(:hasParent :dan :alice) ObjectPropertyAssertion(:hasParent :dan :carol) \
    DifferentIndividuals(:alice :eve)";

fn reasoner(body: &str) -> PelletReasoner<RcStr> {
    let text =
        format!("Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n{body}\n)");
    let (ontology, _) = ofn::reader::read(
        &mut text.as_bytes(),
        ParserConfiguration::new(Build::<RcStr>::new()),
    )
    .unwrap();
    PelletReasoner::new(ontology)
}

fn iri(name: &str) -> IRI<RcStr> {
    let full = match name.starts_with("http") {
        true => name.to_string(),
        false => format!("http://example.org/t#{name}"),
    };
    Build::<RcStr>::new().iri(full)
}

fn names(xs: &[&str]) -> BTreeSet<IRI<RcStr>> {
    xs.iter().map(|n| iri(n)).collect()
}

fn class(name: &str) -> ClassExpression<RcStr> {
    ClassExpression::Class(Build::<RcStr>::new().class(iri(name).to_string()))
}

fn property(name: &str) -> ObjectPropertyExpression<RcStr> {
    ObjectPropertyExpression::ObjectProperty(
        Build::<RcStr>::new().object_property(iri(name).to_string()),
    )
}

#[test]
fn types_and_instances() {
    let mut r = reasoner(FAMILY);
    assert_eq!(
        r.types(&iri("alice"), false).unwrap(),
        Some(names(&["Person", "Animal", "Parent", THING]))
    );
    // Parent is below Person is below Animal.
    assert_eq!(
        r.types(&iri("alice"), true).unwrap(),
        Some(names(&["Parent"]))
    );
    assert_eq!(r.types(&iri("bob"), true).unwrap(), Some(names(&[THING])));
    assert_eq!(r.types(&iri("nobody"), true).unwrap(), None);
    // Carol is a Parent, and a Person because hasChild has the domain Person.
    assert_eq!(
        r.instances(&class("Parent"), false).unwrap(),
        names(&["alice", "carol"])
    );
    assert_eq!(
        r.instances(&class("Person"), false).unwrap(),
        names(&["alice", "carol", "dan"])
    );
    // Direct: dan is only a Person; alice and carol are Parents.
    assert_eq!(
        r.instances(&class("Person"), true).unwrap(),
        names(&["dan"])
    );
    assert_eq!(
        r.instances(&class(THING), false).unwrap(),
        names(&["alice", "bob", "carol", "dan", "eve"])
    );
}

#[test]
fn instances_of_a_class_expression() {
    let mut r = reasoner(FAMILY);
    let some = ClassExpression::ObjectSomeValuesFrom {
        ope: property("hasParent"),
        bce: Box::new(class("Person")),
    };
    // bob's parents are alice and carol, who are Persons.
    assert_eq!(r.instances(&some, false).unwrap(), names(&["bob", "dan"]));
    assert_eq!(r.instances(&some, true).unwrap(), names(&["bob", "dan"]));
    assert_eq!(r.is_instance_of(&iri("bob"), &some).unwrap(), Some(true));
    assert_eq!(r.is_instance_of(&iri("eve"), &some).unwrap(), Some(false));
    assert_eq!(r.is_instance_of(&iri("nobody"), &some).unwrap(), None);
}

#[test]
fn direct_instances_of_a_class_expression() {
    let mut r = reasoner(FAMILY);
    // Equivalent to the named class Parent: its direct instances.
    let parent = ClassExpression::ObjectSomeValuesFrom {
        ope: property("hasChild"),
        bce: Box::new(class("Person")),
    };
    assert_eq!(
        r.instances(&parent, true).unwrap(),
        names(&["alice", "carol"])
    );
    // Parent is below Person, so this is equivalent to Person: only dan is directly a Person.
    let person = ClassExpression::ObjectUnionOf(vec![class("Parent"), class("Person")]);
    assert_eq!(r.instances(&person, true).unwrap(), names(&["dan"]));
    // Subsumes Person (and so Parent) without being equivalent to anything: every instance is
    // an instance of a named class below it, so none is a direct instance.
    let wider = ClassExpression::ObjectUnionOf(vec![class("Person"), class("Other")]);
    assert_eq!(
        r.instances(&wider, false).unwrap(),
        names(&["alice", "carol", "dan"])
    );
    assert_eq!(r.instances(&wider, true).unwrap(), names(&[]));
    // Not above any class: all its instances are direct.
    let hasparent = ClassExpression::ObjectSomeValuesFrom {
        ope: property("hasParent"),
        bce: Box::new(class("Person")),
    };
    assert_eq!(
        r.instances(&hasparent, true).unwrap(),
        names(&["bob", "dan"])
    );
}

#[test]
fn same_and_different_individuals_follow_from_functionality() {
    let mut r = reasoner(FAMILY);
    assert_eq!(
        r.same_individuals(&iri("alice")).unwrap(),
        Some(names(&["carol"]))
    );
    assert_eq!(
        r.is_same_individual(&iri("carol"), &iri("alice")).unwrap(),
        Some(true)
    );
    assert_eq!(
        r.is_same_individual(&iri("bob"), &iri("alice")).unwrap(),
        Some(false)
    );
    // Only asserted: the hierarchy has the told ones.
    assert_eq!(
        r.hierarchy().unwrap().same_individuals(&iri("alice")),
        Some(BTreeSet::new())
    );
    // Eve differs from Alice, and so from Carol.
    assert_eq!(
        r.different_individuals(&iri("eve")).unwrap(),
        Some(names(&["alice", "carol"]))
    );
    assert_eq!(
        r.is_different_individual(&iri("alice"), &iri("alice"))
            .unwrap(),
        Some(false)
    );
    assert_eq!(
        r.is_different_individual(&iri("nobody"), &iri("alice"))
            .unwrap(),
        None
    );
}

#[test]
fn object_property_values() {
    let mut r = reasoner(FAMILY);
    // Through the sub-property, the inverse and the identity of alice and carol.
    assert_eq!(
        r.property_values(&iri("alice"), &property("hasChild"))
            .unwrap(),
        Some(names(&["bob", "dan"]))
    );
    assert_eq!(
        r.property_values(&iri("carol"), &property("hasKid"))
            .unwrap(),
        Some(names(&["bob"]))
    );
    assert_eq!(
        r.property_values(&iri("bob"), &property("hasParent"))
            .unwrap(),
        Some(names(&["alice", "carol"]))
    );
    let inverse = ObjectPropertyExpression::InverseObjectProperty(
        Build::<RcStr>::new().object_property(iri("hasChild").to_string()),
    );
    assert_eq!(
        r.property_values(&iri("bob"), &inverse).unwrap(),
        Some(names(&["alice", "carol"]))
    );
    assert_eq!(
        r.has_property_value(&iri("alice"), &property("hasKid"), &iri("bob"))
            .unwrap(),
        Some(true)
    );
    assert_eq!(
        r.has_property_value(&iri("alice"), &property("hasKid"), &iri("dan"))
            .unwrap(),
        Some(false)
    );
    assert_eq!(
        r.property_values(&iri("alice"), &property("nope")).unwrap(),
        None
    );
}

/// A linked ABox of 40 individuals in a ring: `r` to the next, every fifth an `A`, every seventh a
/// `B`, `f` (functional) from every eighth to its two successors (so they are the same), and
/// `A`, `B` and `D` disjoint (so most are entailed different). No individual, nor two that are the
/// same, is in two of them: the ring is consistent.
fn ring() -> (PelletReasoner<RcStr>, Vec<IRI<RcStr>>) {
    let n = 40;
    let mut body = String::from(
        "FunctionalObjectProperty(:f) SubObjectPropertyOf(:s :r) DisjointClasses(:A :B :D) \
         SubClassOf(:A2 :A) ",
    );
    for i in 0..n {
        body += &format!("ObjectPropertyAssertion(:r :i{i} :i{}) ", (i + 1) % n);
        if i % 3 == 0 {
            body += &format!("ObjectPropertyAssertion(:s :i{i} :i{}) ", (i + 5) % n);
        }
        // `i % 8 == 4` is made the same as its predecessor, so gets no `B`.
        if i % 5 == 0 {
            body += &format!("ClassAssertion(:A2 :i{i}) ");
        } else if i % 7 == 1 && i % 8 != 4 {
            body += &format!("ClassAssertion(:B :i{i}) ");
        } else if i % 8 == 2 {
            body += &format!("ClassAssertion(:D :i{i}) ");
        }
        if i % 8 == 0 {
            body += &format!(
                "ObjectPropertyAssertion(:f :i{i} :i{}) ObjectPropertyAssertion(:f :i{i} :i{}) ",
                (i + 3) % n,
                (i + 4) % n
            );
        }
    }
    let ids = (0..n).map(|i| iri(&format!("i{i}"))).collect();
    (reasoner(&body), ids)
}

#[test]
fn set_queries_give_the_answers_of_the_one_by_one_queries() {
    let (mut r, ids) = ring();
    let some = |role: &str, c: ClassExpression<RcStr>| ClassExpression::ObjectSomeValuesFrom {
        ope: property(role),
        bce: Box::new(c),
    };
    let not = |c: ClassExpression<RcStr>| ClassExpression::ObjectComplementOf(Box::new(c));
    let expressions = [
        some("r", class("A")),
        some("r", not(class("A"))),
        some("r", some("r", class("B"))),
        not(some("r", class("D"))),
        some("s", class("A")),
        some("r", class("A2")),
        ClassExpression::ObjectAllValuesFrom {
            ope: property("r"),
            bce: Box::new(class("B")),
        },
        some("r", class(THING)),
        some("r", class("http://www.w3.org/2002/07/owl#Nothing")),
    ];
    for e in &expressions {
        let mut one_by_one = BTreeSet::new();
        for i in &ids {
            if r.is_instance_of(i, e).unwrap() == Some(true) {
                one_by_one.insert(i.clone());
            }
        }
        assert_eq!(r.instances(e, false).unwrap(), one_by_one, "{e:?}");
    }
    let mut same = 0;
    for a in &ids {
        let (mut sames, mut differents, mut values) =
            (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
        for b in ids.iter().filter(|b| *b != a) {
            if r.is_same_individual(a, b).unwrap() == Some(true) {
                sames.insert(b.clone());
            }
            if r.is_different_individual(a, b).unwrap() == Some(true) {
                differents.insert(b.clone());
            }
        }
        for b in &ids {
            if r.has_property_value(a, &property("r"), b).unwrap() == Some(true) {
                values.insert(b.clone());
            }
        }
        same += sames.len();
        assert_eq!(r.same_individuals(a).unwrap(), Some(sames), "same {a}");
        assert_eq!(
            r.different_individuals(a).unwrap(),
            Some(differents),
            "different {a}"
        );
        assert_eq!(
            r.property_values(a, &property("r")).unwrap(),
            Some(values),
            "values {a}"
        );
    }
    // The functional edges make some individuals the same, so the test is not vacuous.
    assert!(same > 0);
}

#[test]
fn an_inconsistent_ontology_answers_no_individual_query() {
    let mut r = reasoner("ClassAssertion(:A :i) ClassAssertion(:B :j) DisjointClasses(:A :A)");
    let (i, j, no) = (iri("i"), iri("j"), Error::Inconsistent);
    assert_eq!(r.is_consistent(), Ok(false));
    assert_eq!(r.instances(&class("B"), true), Err(no.clone()));
    assert_eq!(r.is_instance_of(&i, &class("B")), Err(no.clone()));
    assert_eq!(r.types(&i, false), Err(no.clone()));
    assert_eq!(r.same_individuals(&i), Err(no.clone()));
    assert_eq!(r.different_individuals(&i), Err(no.clone()));
    assert_eq!(r.is_same_individual(&i, &j), Err(no.clone()));
    assert_eq!(r.is_different_individual(&i, &j), Err(no.clone()));
    assert_eq!(r.property_values(&i, &property("r")), Err(no.clone()));
    assert_eq!(
        r.has_property_value(&i, &property("r"), &j),
        Err(no.clone())
    );
    let data = Build::<RcStr>::new().data_property("http://example.org/t#d");
    assert_eq!(r.data_property_values(&i, &data), Err(no.clone()));
    assert_eq!(r.individuals_tsv(), Err(no));
}

#[test]
fn nominals_make_individuals_the_same() {
    let mut r = reasoner(
        "SubClassOf(:A ObjectOneOf(:a)) ClassAssertion(:A :b) ClassAssertion(:B :a) \
         DisjointClasses(:B :C) ClassAssertion(:C :c)",
    );
    assert_eq!(r.same_individuals(&iri("b")).unwrap(), Some(names(&["a"])));
    assert_eq!(
        r.types(&iri("b"), false).unwrap(),
        Some(names(&["A", "B", THING]))
    );
    assert_eq!(
        r.is_different_individual(&iri("a"), &iri("c")).unwrap(),
        Some(true)
    );
}

#[test]
fn queries_respect_the_timeout() {
    let options = Options {
        timeout: Some(std::time::Duration::ZERO),
        ..Options::default()
    };
    let mut r = reasoner(FAMILY);
    r.set_options(options);
    let err = r
        .is_same_individual(&iri("alice"), &iri("carol"))
        .unwrap_err();
    assert!(err.interruption().is_some());
    r.set_options(Options::default());
    assert_eq!(
        r.is_same_individual(&iri("alice"), &iri("carol")).unwrap(),
        Some(true)
    );
}

fn integer(lexical: &str) -> Literal<RcStr> {
    Literal::Datatype {
        literal: lexical.into(),
        datatype_iri: Build::<RcStr>::new().iri("http://www.w3.org/2001/XMLSchema#integer"),
    }
}

fn simple(lexical: &str) -> Literal<RcStr> {
    Literal::Simple {
        literal: lexical.into(),
    }
}

/// Data property values (Pellet `getDataPropertyValues`): asserted ones, those of sub-properties,
/// and those a class axiom forces; not a value the ontology mentions that does not hold.
#[test]
fn data_property_values_are_asserted_and_entailed() {
    let mut r = reasoner(
        "Declaration(Class(:C)) Declaration(DataProperty(:p)) Declaration(DataProperty(:q)) \
         SubDataPropertyOf(:q :p) \
         DataPropertyAssertion(:q :a \"5\"^^<http://www.w3.org/2001/XMLSchema#integer>) \
         DataPropertyAssertion(:p :a \"x\") DataPropertyAssertion(:p :b \"y\"@en) \
         ClassAssertion(:C :b) \
         SubClassOf(:C DataHasValue(:p \"7\"^^<http://www.w3.org/2001/XMLSchema#integer>))",
    );
    let p: DataProperty<RcStr> = Build::<RcStr>::new().data_property(iri("p").to_string());
    let values = |r: &mut PelletReasoner<RcStr>, who: &str| r.data_property_values(&iri(who), &p);
    assert_eq!(
        values(&mut r, "a").unwrap(),
        Some([simple("x"), integer("5")].into_iter().collect())
    );
    assert_eq!(
        values(&mut r, "b").unwrap(),
        Some(
            [
                Literal::Language {
                    literal: "y".into(),
                    lang: "en".into()
                },
                integer("7")
            ]
            .into_iter()
            .collect()
        )
    );
    // No such individual or data property.
    assert_eq!(values(&mut r, "nobody").unwrap(), None);
    let missing = Build::<RcStr>::new().data_property(iri("missing").to_string());
    assert_eq!(r.data_property_values(&iri("a"), &missing).unwrap(), None);
}

/// TASK-320. A key lists the values of a small finite range, which the ontology does not
/// mention: here a second spelling of the value asserted, which is not listed.
#[test]
fn a_key_adds_no_data_property_values() {
    let int = "http://www.w3.org/2001/XMLSchema#";
    let mut r = reasoner(&format!(
        "Declaration(Class(:C)) Declaration(DataProperty(:p)) HasKey(:C () (:p)) \
         DataPropertyRange(:p DatatypeRestriction(<{int}integer> \
         <{int}minInclusive> \"3\"^^<{int}integer> <{int}maxInclusive> \"4\"^^<{int}integer>)) \
         DataPropertyAssertion(:p :a \"3\"^^<{int}int>) ClassAssertion(:C :a)"
    ));
    let p: DataProperty<RcStr> = Build::<RcStr>::new().data_property(iri("p").to_string());
    let values = r.data_property_values(&iri("a"), &p).unwrap().unwrap();
    assert_eq!(values.len(), 1, "{values:?}");
}

/// Anonymous individuals in the premise (TASK-133): never reported, but they take part. `dan` has
/// the parents `alice` and an anonymous `_:p`, `hasParent` is functional, so `_:p` is `alice`, and
/// `alice` has the anonymous short child `_:q`. Pellet gives the same (gold-standard/anon-repros).
#[test]
fn anonymous_individuals_in_the_premise() {
    let text = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/gold-standard/anon-repros/anon-premise.ofn"
    ))
    .unwrap();
    let (ontology, _) = ofn::reader::read(
        &mut text.as_bytes(),
        ParserConfiguration::new(Build::<RcStr>::new()),
    )
    .unwrap();
    let mut r = PelletReasoner::new(ontology);
    assert_eq!(
        r.types(&iri("alice"), true).unwrap(),
        Some(names(&["Parent", "Tall"]))
    );
    assert_eq!(
        r.instances(&class("Tall"), false).unwrap(),
        names(&["alice"])
    );
    assert_eq!(
        r.instances(&class("Person"), false).unwrap(),
        names(&["dan"])
    );
    assert_eq!(
        r.is_instance_of(&iri("dan"), &class("Animal")).unwrap(),
        Some(true)
    );
    assert_eq!(
        r.is_instance_of(&iri("alice"), &class("Animal")).unwrap(),
        Some(false)
    );
}

/// Pellet fails on this consistent ontology (an error about an anonymous nominal, TASK-133).
#[test]
fn nominal_cardinality_repro_is_consistent() {
    let text = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/gold-standard/abox-repros/pellet-anon-nominal-error.ofn"
    ))
    .unwrap();
    let (ontology, _) = ofn::reader::read(
        &mut text.as_bytes(),
        ParserConfiguration::new(Build::<RcStr>::new()),
    )
    .unwrap();
    assert!(PelletReasoner::new(ontology).is_consistent().unwrap());
}

/// A query leaves what is prepared alone: a number restriction in one, over a transitive role,
/// does not make the role simple for the queries after it.
#[test]
fn a_query_does_not_change_the_answers_to_later_ones() {
    let mut r = reasoner(
        "TransitiveObjectProperty(:r) ObjectPropertyAssertion(:r :a :b) \
         ObjectPropertyAssertion(:r :b :c)",
    );
    let ask = |r: &mut PelletReasoner<RcStr>| {
        r.has_property_value(&iri("a"), &property("r"), &iri("c"))
            .unwrap()
    };
    assert_eq!(ask(&mut r), Some(true));
    let max = ClassExpression::ObjectMaxCardinality {
        n: 5,
        ope: property("r"),
        bce: Box::new(class(THING)),
    };
    r.instances(&max, false).unwrap();
    assert_eq!(ask(&mut r), Some(true));
}

/// What is prepared again after a query (a new role in a later one), or for the first time by
/// one, takes the roles that must be simple from the ontology, not from the queries (TASK-287).
#[test]
fn a_restriction_in_a_query_does_not_count_when_preparing_again() {
    let body = "TransitiveObjectProperty(:r) ObjectPropertyAssertion(:r :a :b) \
                ObjectPropertyAssertion(:r :b :c)";
    let max = ClassExpression::ObjectMaxCardinality {
        n: 5,
        ope: property("r"),
        bce: Box::new(class(THING)),
    };
    let new_role = ClassExpression::ObjectSomeValuesFrom {
        ope: property("new"),
        bce: Box::new(class(THING)),
    };
    let ask = |r: &mut PelletReasoner<RcStr>| {
        r.has_property_value(&iri("a"), &property("r"), &iri("c"))
            .unwrap()
    };
    // The restriction comes with the first query.
    let mut r = reasoner(body);
    r.instances(&max, false).unwrap();
    assert_eq!(ask(&mut r), Some(true), "first query");
    // And a later query that names a new role has it all built again.
    let mut r = reasoner(body);
    assert_eq!(ask(&mut r), Some(true));
    r.instances(&max, false).unwrap();
    r.instances(&new_role, false).unwrap();
    assert_eq!(ask(&mut r), Some(true), "rebuilt");
}

/// Realisation does not test an individual against a class that no axiom mentions: the types
/// are those with that class mentioned in a tautology. A class only asserted, or what always
/// holds, is not such a class.
#[test]
fn types_with_unmentioned_classes() {
    // the universal restriction keeps the ontology from the EL classifier
    let body = "Declaration(Class(:U)) \
        SubClassOf(<http://www.w3.org/2002/07/owl#Thing> :T) \
        SubClassOf(:A ObjectAllValuesFrom(:r :B)) ClassAssertion(:A :a) \
        ClassAssertion(:Asserted :a) ObjectPropertyAssertion(:r :a :b)";
    let answers = |extra: &str| {
        let mut r = reasoner(&format!("{body} {extra}"));
        ["a", "b"].map(|i| r.types(&iri(i), false).unwrap().unwrap())
    };
    let [a, b] = answers("");
    assert_eq!(a, names(&["A", "Asserted", "T", THING]));
    assert_eq!(b, names(&["B", "T", THING]));
    assert_eq!(
        answers("SubClassOf(:U <http://www.w3.org/2002/07/owl#Thing>)"),
        [a, b]
    );
}

/// TASK-349. A query can be the first to use `owl:topObjectProperty`, by which one individual
/// answers for another that nothing relates it to.
#[test]
fn a_query_over_the_top_role_sees_every_individual() {
    let top = || property("http://www.w3.org/2002/07/owl#topObjectProperty");
    let some_c = ClassExpression::ObjectSomeValuesFrom {
        ope: top(),
        bce: Box::new(class("C")),
    };
    let all_not_c = ClassExpression::ObjectAllValuesFrom {
        ope: top(),
        bce: Box::new(ClassExpression::ObjectComplementOf(Box::new(class("C")))),
    };
    let mut r = reasoner("SubClassOf(:D :E) ClassAssertion(:E :a) ClassAssertion(:C :b)");
    // Asked first without it, so that what is kept was made without it.
    assert_eq!(r.instances(&class("C"), false).unwrap(), names(&["b"]));
    assert_eq!(r.instances(&some_c, false).unwrap(), names(&["a", "b"]));
    assert_eq!(r.is_instance_of(&iri("a"), &some_c).unwrap(), Some(true));
    assert_eq!(
        r.is_instance_of(&iri("a"), &all_not_c).unwrap(),
        Some(false)
    );
    assert_eq!(r.instances(&all_not_c, false).unwrap(), names(&[]));
    // `b` is in `C`, so everything is `some(top, C)`: that is `Thing`, with no direct instance.
    assert_eq!(r.instances(&some_c, true).unwrap(), names(&[]));
}

//! SROIQ role features through the public reasoner (TASK-20): `Self`, reflexive, irreflexive,
//! asymmetric and disjoint roles and role chains, from ontology text to an answer.

mod common;

use horned_owl::io::{ofn, ParserConfiguration};
use horned_owl::model::{Build, RcStr};
use pellet::reasoner::{GoldStandardAdapter, Ontology, Reasoner};

const NS: &str = "http://example.org/t#";

fn parse(body: &str) -> Ontology {
    let text = format!("Prefix(:=<{NS}>)\nPrefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\nOntology(<http://example.org/t>\n{body}\n)");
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
fn self_and_role_characteristics_make_a_class_unsatisfiable() {
    let own = "EquivalentClasses(:A ObjectHasSelf(:r))";
    assert!(!unsat(own, "A"));
    assert!(unsat(&format!("{own} IrreflexiveObjectProperty(:r)"), "A"));
    assert!(unsat(&format!("{own} AsymmetricObjectProperty(:r)"), "A"));
    assert!(unsat(
        &format!("{own} SubObjectPropertyOf(:r :s) DisjointObjectProperties(:r :s)"),
        "A"
    ));
    assert!(unsat(
        &format!(
            "{own} SubObjectPropertyOf(:r :s) SubClassOf(:A ObjectComplementOf(ObjectHasSelf(:s)))"
        ),
        "A"
    ));
}

#[test]
fn reflexive_roles_relate_everything_to_itself() {
    let body = "ReflexiveObjectProperty(:r) SubClassOf(:A ObjectAllValuesFrom(:r :B)) \
                SubClassOf(:A ObjectComplementOf(:B))";
    assert!(unsat(body, "A"));
    assert!(!unsat(
        "SubClassOf(:A ObjectAllValuesFrom(:r :B)) SubClassOf(:A ObjectComplementOf(:B))",
        "A"
    ));
}

#[test]
fn role_chains_carry_universal_restrictions_along_a_path() {
    let chain = "SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t) \
                 SubClassOf(:X ObjectSomeValuesFrom(:r ObjectSomeValuesFrom(:s :B))) \
                 SubClassOf(:X ObjectAllValuesFrom(:t ObjectComplementOf(:B)))";
    assert!(unsat(chain, "X"));
    assert!(!unsat(
        &chain.replace("ObjectPropertyChain(:r :s)", "ObjectPropertyChain(:r :u)"),
        "X"
    ));
    // A path of three roles, and the chain through a sub-role.
    let long = "SubObjectPropertyOf(ObjectPropertyChain(:r :s :u) :t) \
                SubObjectPropertyOf(:q :r) \
                SubClassOf(:X ObjectSomeValuesFrom(:q ObjectSomeValuesFrom(:s ObjectSomeValuesFrom(:u :B)))) \
                SubClassOf(:X ObjectAllValuesFrom(:t ObjectComplementOf(:B)))";
    assert!(unsat(long, "X"));
}

/// Whether `premise` entails every axiom of `conclusion` (conclusion checks as the W3C gate
/// makes them: see `common/conclusion.rs`).
fn entails(premise: &str, conclusion: &str) -> bool {
    let (premise, conclusion) = (parse(premise), parse(conclusion));
    let checks = common::conclusion::checks(&conclusion).unwrap();
    let base = GoldStandardAdapter::default().classify(&premise).ok();
    checks.iter().all(|c| {
        c.entailed(&mut GoldStandardAdapter::default(), &premise, base.as_ref())
            .unwrap()
    })
}

#[test]
fn conclusions_on_non_el_premises_go_to_the_tableau() {
    // Inverse roles put the premise outside EL.
    let premise = "InverseObjectProperties(:r :ri) SubObjectPropertyOf(:r :s) \
                   SubObjectPropertyOf(ObjectPropertyChain(:s :s) :t) \
                   ObjectPropertyDomain(:r :A) ObjectPropertyRange(:r :B)";
    assert!(entails(premise, "SubObjectPropertyOf(:r :s)"));
    assert!(entails(
        premise,
        "SubObjectPropertyOf(ObjectPropertyChain(:r :r) :t)"
    ));
    assert!(!entails(premise, "SubObjectPropertyOf(:s :r)"));
    assert!(entails(
        premise,
        "ObjectPropertyDomain(:r :A) ObjectPropertyRange(:r :B)"
    ));
    assert!(entails(
        premise,
        "ObjectPropertyDomain(:ri :B) ObjectPropertyRange(:ri :A)"
    ));
    assert!(!entails(premise, "ObjectPropertyRange(:r :A)"));
    // Annotations have no direct semantics, so they and empty conclusions are entailed.
    assert!(entails(
        premise,
        "AnnotationAssertion(rdfs:comment :A \"x\")"
    ));
    assert!(entails(premise, "Declaration(Class(:Z))"));
}

#[test]
fn role_characteristic_conclusions_are_decided_by_the_tableau() {
    // The premise is not EL, so these all go to the tableau.
    let premise = "InverseObjectProperties(:r :ri) SymmetricObjectProperty(:s) \
                   AsymmetricObjectProperty(:a) ReflexiveObjectProperty(:p) \
                   FunctionalObjectProperty(:f) SubObjectPropertyOf(:q :a) \
                   DisjointObjectProperties(:d :e) SubObjectPropertyOf(:e2 :e)";
    for yes in [
        "SymmetricObjectProperty(:s)",
        "InverseObjectProperties(:ri :r)",
        "InverseFunctionalObjectProperty(ObjectInverseOf(:f))",
        "AsymmetricObjectProperty(:a)",
        "AsymmetricObjectProperty(:q)",
        "DisjointObjectProperties(:d :e)",
        "DisjointObjectProperties(:d :e2)",
        "IrreflexiveObjectProperty(:a)",
        "IrreflexiveObjectProperty(:q)",
        "ReflexiveObjectProperty(:p)",
        "FunctionalObjectProperty(:f)",
    ] {
        assert!(entails(premise, yes), "{yes}");
    }
    for no in [
        "SymmetricObjectProperty(:r)",
        "SymmetricObjectProperty(:a)",
        "InverseObjectProperties(:r :s)",
        "InverseFunctionalObjectProperty(:f)",
        "FunctionalObjectProperty(:r)",
        "AsymmetricObjectProperty(:s)",
        "DisjointObjectProperties(:s :r)",
        "DisjointObjectProperties(:a :q)",
        "DisjointObjectProperties(:d :s)",
        "AsymmetricObjectProperty(:p)",
        "IrreflexiveObjectProperty(:s)",
        "IrreflexiveObjectProperty(:p)",
        "ReflexiveObjectProperty(:s)",
    ] {
        assert!(!entails(premise, no), "{no}");
    }
}

/// TASK-295. What GO has that ELK and whelk-rs do not use: a membrane that is part of an
/// organelle makes that organelle have a membrane part (`InverseObjectProperties`), so the
/// organelle is membrane-bounded and the membrane an organelle membrane. The three shapes are
/// those of the 14 GO subsumptions pellet-rs has beyond ELK; Pellet has them too.
/// Class names and shapes follow the Gene Ontology (https://geneontology.org), CC BY 4.0.
#[test]
fn a_membrane_part_of_an_organelle_is_an_organelle_membrane_through_the_inverse() {
    let go = "TransitiveObjectProperty(:partOf) TransitiveObjectProperty(:hasPart) \
              EquivalentClasses(:Bounded ObjectIntersectionOf(:Organelle ObjectSomeValuesFrom(:hasPart :Membrane))) \
              EquivalentClasses(:OrganelleMembrane ObjectIntersectionOf(:Membrane ObjectSomeValuesFrom(:partOf :Bounded))) \
              SubClassOf(:Thylakoid :Organelle) \
              SubClassOf(:ThylakoidMembrane ObjectIntersectionOf(:Membrane ObjectSomeValuesFrom(:partOf :Thylakoid))) \
              SubClassOf(:Cytoskeleton :Organelle) \
              SubClassOf(:Filopodium ObjectSomeValuesFrom(:partOf :Cytoskeleton)) \
              SubClassOf(:FilopodiumMembrane ObjectIntersectionOf(:Membrane ObjectSomeValuesFrom(:partOf :Filopodium))) \
              EquivalentClasses(:ExtrinsicOfOrganelle ObjectIntersectionOf(:Extrinsic ObjectSomeValuesFrom(:partOf :OrganelleMembrane))) \
              EquivalentClasses(:ExtrinsicOfThylakoid ObjectIntersectionOf(:Extrinsic ObjectSomeValuesFrom(:partOf :ThylakoidMembrane)))";
    let inverse = format!("{go} InverseObjectProperties(:partOf :hasPart)");
    for conclusion in [
        "SubClassOf(:ThylakoidMembrane :OrganelleMembrane)",
        "SubClassOf(:FilopodiumMembrane :OrganelleMembrane)",
        "SubClassOf(:ExtrinsicOfThylakoid :ExtrinsicOfOrganelle)",
    ] {
        assert!(entails(&inverse, conclusion), "{conclusion}");
        assert!(
            !entails(go, conclusion),
            "without the inverse: {conclusion}"
        );
    }
}

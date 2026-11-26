//! DL-safe SWRL rules (TASK-33): the ontologies in `gold-standard/swrl/` and
//! `gold-standard/swrl-repros/` (and `gold-standard/loader-gaps/`: HasKey, negative property
//! assertions, inverse domains and ranges, TASK-142) are named `<case>-consistent|inconsistent|declined.ofn` after
//! what they must give. The first directory agrees with Pellet except for the declined ones
//! (skipped by `examples/sat_dump.rs`, and Pellet ignores their rules): compare with
//! `gold-standard/sat_crosscheck.sh gold-standard/swrl`. In the second Pellet answers differently
//! and is wrong (architecture section 22).

use std::path::PathBuf;

use horned_owl::io::{ofn, ParserConfiguration};
use horned_owl::model::RcStr;
use pellet::reasoner::{GoldStandardAdapter, Ontology, Reasoner};

fn dir(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("gold-standard")
        .join(name)
}

fn parse(text: &str) -> Ontology {
    ofn::reader::read(
        &mut text.as_bytes(),
        ParserConfiguration::<RcStr>::default(),
    )
    .unwrap()
    .0
}

fn parse_body(body: &str) -> Ontology {
    parse(&format!(
        "Prefix(:=<http://example.org/swrl#>)\nOntology(<http://example.org/swrl>\n{body}\n)"
    ))
}

#[test]
fn rule_ontologies_give_the_expected_consistency() {
    let mut files: Vec<_> = ["swrl", "swrl-repros", "loader-gaps"]
        .into_iter()
        .flat_map(|d| std::fs::read_dir(dir(d)).unwrap())
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "ofn"))
        .collect();
    files.sort();
    assert!(files.len() > 20, "the cases are missing");
    for path in files {
        let name = path.file_stem().unwrap().to_string_lossy().into_owned();
        let ontology = parse(&std::fs::read_to_string(&path).unwrap());
        let result = GoldStandardAdapter::default().is_consistent(&ontology);
        match name.rsplit('-').next().unwrap() {
            "consistent" => assert_eq!(result, Ok(true), "{name}"),
            "inconsistent" => assert_eq!(result, Ok(false), "{name}"),
            "declined" => assert!(
                result.as_ref().is_err_and(|e| e.0.contains("rule")),
                "{name}: {result:?}"
            ),
            other => panic!("{name}: unknown expectation {other}"),
        }
    }
}

const BASE: &str = "ClassAssertion(:A :a) ClassAssertion(:A :b) \
    DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:B Variable(:x))))";

#[test]
fn rules_derive_instances() {
    let o = parse_body(BASE);
    let ns = "http://example.org/swrl#";
    let mut r = GoldStandardAdapter::default();
    for (i, c, expected) in [("a", "B", true), ("b", "B", true), ("a", "C", false)] {
        let (i, c) = (format!("{ns}{i}"), format!("{ns}{c}"));
        assert_eq!(r.is_instance_of(&o, &i, &c), Ok(expected), "{i} {c}");
    }
    // An individual that is not an A is not made a B.
    let o = parse_body(
        "ClassAssertion(:A :a) ClassAssertion(:C :b) \
         DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:B Variable(:x))))",
    );
    assert_eq!(
        r.is_instance_of(&o, &format!("{ns}b"), &format!("{ns}B")),
        Ok(false)
    );
    assert_eq!(
        r.is_instance_of(&o, &format!("{ns}a"), &format!("{ns}B")),
        Ok(true)
    );
}

#[test]
fn rules_do_not_affect_a_class_without_nominals() {
    // As in Pellet, concept satisfiability ignores the rules unless the ontology has nominals.
    let o = parse_body(
        "SubClassOf(:A :B) DisjointClasses(:B :C) \
         DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:C Variable(:x))))",
    );
    let ns = "http://example.org/swrl#";
    assert_eq!(
        GoldStandardAdapter::default().is_unsatisfiable(&o, &format!("{ns}A")),
        Ok(false)
    );
}

#[test]
fn a_declined_rule_is_reported_not_ignored() {
    let o = parse_body(
        "ClassAssertion(:A :a) \
         DLSafeRule(Body(ClassAtom(:A Variable(:x)) SameIndividualAtom(Variable(:x) Variable(:y))) \
         Head(ClassAtom(:B Variable(:x))))",
    );
    let loaded = pellet::kb::load::load(&o);
    assert_eq!(loaded.warnings.len(), 1);
    assert!(loaded.warnings[0].message.contains("SameIndividual"));
    let mut kb = loaded.kb;
    let err = kb.is_consistent().unwrap_err();
    assert!(err.0.contains("SWRL rule declined"), "{err}");
}

#[test]
fn rules_apply_to_concepts_when_the_ontology_has_nominals() {
    // `C subClassOf {i}` makes the node that is a `C` the individual `i`, and then the rule
    // applies to it. Pellet misses this (its rule network does not see a merge).
    let o = parse_body(
        "SubClassOf(:C ObjectOneOf(:i)) \
         DLSafeRule(Body(ClassAtom(:C Variable(:x))) Head())",
    );
    let ns = "http://example.org/swrl#";
    assert_eq!(GoldStandardAdapter::default().is_consistent(&o), Ok(true));
    assert_eq!(
        GoldStandardAdapter::default().is_unsatisfiable(&o, &format!("{ns}C")),
        Ok(true)
    );
}

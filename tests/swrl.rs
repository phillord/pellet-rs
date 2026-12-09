//! DL-safe SWRL rules (TASK-33): the ontologies in `gold-standard/swrl/` and
//! `gold-standard/swrl-repros/` (and `gold-standard/loader-gaps/`: HasKey, negative property
//! assertions, inverse domains and ranges, TASK-142) are named `<case>-consistent|inconsistent|declined.ofn` after
//! what they must give. The first directory agrees with Pellet except for the declined ones
//! (skipped by `examples/sat_dump.rs`, and Pellet ignores their rules): compare with
//! `gold-standard/sat_crosscheck.sh gold-standard/swrl`. In the second Pellet answers differently
//! and is wrong (docs/deviations.md).

use std::path::PathBuf;

use horned_owl::io::{ofn, ParserConfiguration};
use horned_owl::model::RcStr;
use pellet::axiom_report;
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
                result
                    .as_ref()
                    .is_err_and(|e| e.to_string().contains("rule")),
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
    // A built-in atom is something Pellet uses and the port does not: the ontology is declined.
    let o = parse_body(
        "ClassAssertion(:A :a) \
         DLSafeRule(Body(ClassAtom(:A Variable(:x)) DataPropertyAtom(:d Variable(:x) Variable(:v)) \
         BuiltInAtom(<http://www.w3.org/2003/11/swrlb#equal> Variable(:v) \"1\")) \
         Head(ClassAtom(:B Variable(:x))))",
    );
    let loaded = pellet::kb::load::load(&o);
    assert_eq!(loaded.warnings.len(), 1);
    assert!(loaded.warnings[0].message.contains("built-in atom"));
    let mut kb = loaded.kb;
    let err = kb.is_consistent().unwrap_err();
    assert!(err.to_string().contains("SWRL rule declined"), "{err}");
}

/// A data variable takes the values the property has in the ontology (TASK-370), one rule for
/// each, so `d(x, v)` with `d(a, "1")` and `d(b, "2")` is `d(x, "1")` and `d(x, "2")`.
#[test]
fn a_data_variable_takes_each_value_of_its_property() {
    let rule = "DLSafeRule(Body(DataPropertyAtom(:d Variable(:x) Variable(:v)) \
                DataPropertyAtom(:e Variable(:y) Variable(:v))) Head(DifferentIndividualsAtom(Variable(:x) Variable(:y))))";
    let case = |e_value: &str| {
        parse_body(&format!(
            "DataPropertyAssertion(:d :a \"1\") DataPropertyAssertion(:d :b \"2\") \
             DataPropertyAssertion(:e :c \"{e_value}\") SameIndividual(:a :c) {rule}"
        ))
    };
    let mut r = GoldStandardAdapter::default();
    // `a` and `c` share "1", so the rule says they differ; they are the same.
    assert_eq!(r.is_consistent(&case("1")), Ok(false));
    assert_eq!(r.is_consistent(&case("3")), Ok(true));
}

/// A data range atom in a body keeps the values in the range; Pellet ignores the atom and so
/// fires for any value (docs/deviations.md).
#[test]
fn a_data_range_atom_keeps_the_values_in_the_range() {
    let o = |value: &str| {
        parse(&format!(
            "Prefix(:=<http://example.org/swrl#>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
             Ontology(<http://example.org/swrl>\nDataPropertyAssertion(:d :a {value}) \
             DLSafeRule(Body(DataPropertyAtom(:d Variable(:x) Variable(:v)) \
             DataRangeAtom(xsd:integer Variable(:v))) Head()))"
        ))
    };
    let mut r = GoldStandardAdapter::default();
    assert_eq!(r.is_consistent(&o("\"1\"^^xsd:integer")), Ok(false));
    assert_eq!(r.is_consistent(&o("\"x\"")), Ok(true));
}

#[test]
fn a_data_variable_only_a_head_or_a_range_has_is_ignored_or_declined() {
    // Pellet ignores a rule with a head variable that is not in the body.
    let o = parse_body(
        "DataPropertyAssertion(:d :a \"1\") ClassAssertion(:A :a) \
         DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(DataPropertyAtom(:d Variable(:x) Variable(:v))))",
    );
    let loaded = pellet::kb::load::load(&o);
    assert!(loaded.warnings.is_empty());
    assert_eq!(loaded.kb.rules.ignored().len(), 1);
    assert!(loaded.kb.rules.unsupported().is_empty());
}

/// Rules with two data variables of 101 values each are more than the cap (TASK-370).
#[test]
fn a_rule_with_too_many_data_value_combinations_is_declined() {
    let values: String = (0..101)
        .map(|v| {
            format!("DataPropertyAssertion(:d :a \"{v}\") DataPropertyAssertion(:e :a \"{v}\") ")
        })
        .collect();
    let o = parse_body(&format!(
        "{values} DLSafeRule(Body(DataPropertyAtom(:d Variable(:x) Variable(:v)) \
         DataPropertyAtom(:e Variable(:x) Variable(:w))) Head(ClassAtom(:B Variable(:x))))"
    ));
    let result = GoldStandardAdapter::default().is_consistent(&o);
    assert!(
        result
            .as_ref()
            .is_err_and(|e| e.to_string().contains("data variables")),
        "{result:?}"
    );
}

#[test]
fn a_rule_pellet_ignores_is_a_warning_and_the_ontology_stays_answerable() {
    // Pellet's `UsableRuleFilter` rejects a `sameAs` body atom and a head variable that is not
    // in the body; it warns and ignores that rule only, and so do we.
    for (rule, why) in [
        (
            "Body(ClassAtom(:A Variable(:x)) SameIndividualAtom(Variable(:x) Variable(:y))) \
             Head(ClassAtom(:B Variable(:x)))",
            "SameIndividual",
        ),
        (
            "Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:B Variable(:y)))",
            "not in the body",
        ),
    ] {
        let o = parse_body(&format!(
            "ClassAssertion(:A :a) DisjointClasses(:B :D) ClassAssertion(:D :a) \
             DLSafeRule({rule}) \
             DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:E Variable(:x))))"
        ));
        let loaded = pellet::kb::load::load(&o);
        assert!(loaded.warnings.is_empty(), "{:?}", loaded.warnings);
        let warnings = loaded.kb.ignored_rule_warnings();
        assert_eq!(warnings.len(), 1);
        assert!(warnings[0].message.contains(why), "{warnings:?}");
        // The ignored rule is not used (no clash with `D`); the other one is.
        let mut kb = loaded.kb;
        assert_eq!(kb.is_consistent(), Ok(true));
        assert_eq!(kb.rules.usable().len(), 1);
        // Through the public API, the warning is on the result.
        let hierarchy = pellet::classify(&o).unwrap();
        assert_eq!(hierarchy.warnings().len(), 1);
        assert!(hierarchy.warnings()[0].message.starts_with("rule ignored"));
    }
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

#[test]
fn differentfrom_in_a_body_matches_unasserted_differences() {
    // Pellet matches `differentFrom` in a body against asserted differences only, so the second
    // rule never fires there and it misses that every individual has `r1 i3`. Here either two
    // individuals differ (no `C1`, so every individual is `C2` and gets `r0 i3`) or all are one
    // (and `r1(i3, i1)` is `r1(i0, i3)`): entailed. Pellet is wrong (docs/deviations.md).
    let text = std::fs::read_to_string(
        dir("swrl-repros").join("pellet-differentfrom-unasserted-consistent.ofn"),
    )
    .unwrap();
    let o = parse(&text);
    let ns = "http://example.org/rs#";
    let mut r = GoldStandardAdapter::default();
    assert_eq!(r.is_consistent(&o), Ok(true));
    for i in ["i0", "i1", "i2", "i3"] {
        assert_eq!(
            r.has_object_property_value(
                &o,
                &format!("{ns}{i}"),
                &format!("{ns}r1"),
                &format!("{ns}i3")
            ),
            Ok(true),
            "r1({i}, i3)"
        );
    }
}

#[test]
fn a_body_atom_over_a_defined_class_does_not_derive_the_head_from_nothing() {
    // `i0` is `C0 or C1`, `C1` is `C2`, and the rule makes any `C0` a `C1` when something is a `C2`.
    // The model with `i0` a `C0`, not a `C1`, satisfies it (nothing is a `C2`), so `i0` is not
    // entailed to be a `C1`. Pellet says it is (docs/deviations.md).
    let text = std::fs::read_to_string(
        dir("swrl-repros").join("pellet-defined-class-atom-consistent.ofn"),
    )
    .unwrap();
    let o = parse(&text);
    let ns = "http://example.org/rs#";
    let mut r = GoldStandardAdapter::default();
    assert_eq!(r.is_consistent(&o), Ok(true));
    for c in ["C1", "C2"] {
        assert_eq!(
            r.is_instance_of(&o, &format!("{ns}i0"), &format!("{ns}{c}")),
            Ok(false),
            "{c}"
        );
    }
}

#[test]
fn a_rule_with_a_constant_in_its_body_makes_individuals_different() {
    // `C0(i1) -> false` makes `i1` not a `C0`, and `i0` is, so they differ. Pellet misses it with the
    // rule, though it finds it from `C0(i0)` and `not C0(i1)` asserted (docs/deviations.md).
    let text = std::fs::read_to_string(
        dir("swrl-repros").join("pellet-body-constant-class-atom-consistent.ofn"),
    )
    .unwrap();
    let o = parse(&text);
    let ns = "http://example.org/rs#";
    let mut r = GoldStandardAdapter::default();
    assert_eq!(r.is_consistent(&o), Ok(true));
    assert_eq!(
        r.is_different_individual(&o, &format!("{ns}i0"), &format!("{ns}i1")),
        Ok(true)
    );
}

/// 16 data properties with 16 candidate values each are 2^64 combinations, which once wrapped
/// to none and was then built (TASK-267).
#[test]
fn a_key_with_too_many_value_combinations_is_declined() {
    let values: String = (0..16)
        .map(|v| format!("\"{v}\"^^<http://www.w3.org/2001/XMLSchema#integer> "))
        .collect();
    let ranges: String = (0..16)
        .map(|p| format!("DataPropertyRange(:d{p} DataOneOf({values})) "))
        .collect();
    let keys: String = (0..16).map(|p| format!(":d{p} ")).collect();
    let o = parse_body(&format!(
        "{ranges} HasKey(:A () ({keys})) ClassAssertion(:A :a)"
    ));
    let result = GoldStandardAdapter::default().is_consistent(&o);
    assert!(
        result
            .as_ref()
            .is_err_and(|e| e.to_string().contains("candidate value combinations")),
        "{result:?}"
    );
}

/// Fourteen boolean keys make 2^14 combinations of values no assertion gives: they are left out,
/// with a warning, and the ontology is still answered (TASK-288).
#[test]
fn finite_key_values_left_out_for_their_number_are_a_warning() {
    let ranges: String = (0..14)
        .map(|p| format!("DataPropertyRange(:d{p} <http://www.w3.org/2001/XMLSchema#boolean>) "))
        .collect();
    let keys: String = (0..14).map(|p| format!(":d{p} ")).collect();
    let o = parse_body(&format!(
        "{ranges} HasKey(:A () ({keys})) ClassAssertion(:A :a)"
    ));
    let warnings = axiom_report(&o).warnings;
    assert!(
        warnings
            .iter()
            .any(|w| w.message.contains("16384 candidate value combinations")),
        "{warnings:?}"
    );
    assert_eq!(GoldStandardAdapter::default().is_consistent(&o), Ok(true));
}

#[test]
fn a_key_sees_a_value_that_only_a_rule_head_gives() {
    let o = parse_body(
        "HasKey(:K () (:p)) ClassAssertion(:K :a) ClassAssertion(:K :b) \
         DifferentIndividuals(:a :b) \
         DLSafeRule(Body(ClassAtom(:K Variable(:x))) Head(DataPropertyAtom(:p Variable(:x) \"v\")))",
    );
    assert_eq!(GoldStandardAdapter::default().is_consistent(&o), Ok(false));
}

/// `individuals` named individuals, a transitive `:r` (so an atom over it is not safe: nothing
/// binds its variables) and a rule whose body is a path of `variables - 1` such atoms.
fn path_rule(individuals: usize, variables: usize) -> Ontology {
    let assertions: String = (0..individuals)
        .map(|i| format!("ClassAssertion(:A :a{i}) "))
        .collect();
    let atoms: String = (1..variables)
        .map(|i| {
            format!(
                "ObjectPropertyAtom(:r Variable(:v{}) Variable(:v{i})) ",
                i - 1
            )
        })
        .collect();
    parse_body(&format!(
        "TransitiveObjectProperty(:r) {assertions} \
         DLSafeRule(Body({atoms}) Head(ClassAtom(:B Variable(:v0))))"
    ))
}

/// TASK-371. The rules of OMRSE have four variables that no safe atom binds (their roles have
/// chains), so over its 500 individuals one rule has more instances than it can look at. The
/// product of the bindings used to be built in memory before the first was tried, and took the
/// 6 GB the run was allowed within seconds; now the rule is declined by the number of instances.
#[test]
fn a_rule_with_too_many_instances_is_declined_not_out_of_memory() {
    let o = path_rule(12, 11);
    let err = GoldStandardAdapter::default()
        .is_consistent(&o)
        .unwrap_err();
    assert!(err.to_string().contains("instances"), "{err}");
}

/// TASK-371. A rule with many instances (25^5 here) is looked at one by one, and the timeout
/// stops the run.
#[test]
fn a_rule_with_many_instances_respects_the_timeout() {
    use pellet::Options;
    let o = path_rule(25, 5);
    let mut kb = pellet::kb::load::load(&o).kb;
    kb.set_options(Options {
        timeout: Some(std::time::Duration::from_millis(100)),
        ..Default::default()
    });
    let err = kb.is_consistent().unwrap_err();
    assert_eq!(err.interruption(), Some(pellet::Interruption::TimedOut));
}

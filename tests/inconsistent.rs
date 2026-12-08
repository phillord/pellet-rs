//! Classification, realisation and the individual and property queries on inconsistent ontologies
//! (TASK-194). The Pellet side is `gold-standard/inconsistent_crosscheck.sh`, whose results for the
//! repros in `gold-standard/inconsistent-repros` are:
//!
//! - CLI `classify`, `realize` and `unsat` exit 1 with "Ontology is inconsistent"; `consistency` says
//!   "Consistent: No" and `explain` gives the justification.
//! - OWL API: `precomputeInferences` of classes and types, `isSatisfiable`, every class and individual query
//!   throw `InconsistentOntologyException`; only the object property hierarchy still answers.
//!
//! - `PropertyTsv` (TASK-214): the same, and the property queries other than domains and ranges (super, sub,
//!   equivalent, inverse; object and data) answer as for a consistent ontology; domains and ranges throw.
//!
//! pellet-rs: the command line errors (exit 3) where Pellet's does (`realize` too); the class and individual
//! gold standard TSVs print only `consistent false`, `properties` also the hierarchies and an `exception` line per property. The library API answers [`Error::Inconsistent`] where Pellet's throws (TASK-213); so does explaining
//! anything but the inconsistency, where Pellet (glass and black box) throws too.

use std::path::PathBuf;
use std::process::{Command, Output};

use horned_owl::io::{ofn, ParserConfiguration};
use horned_owl::model::{Build, RcStr};
use horned_owl::ontology::set::SetOntology;
use pellet::kb::load::load;
use pellet::{classify, classify_properties, Error, Options};

const INCONSISTENT: [&str; 7] = [
    "tbox-top-bottom",
    "tbox-top-bottom-abox",
    "abox-disjoint",
    "abox-disjoint-nominal",
    "abox-irreflexive",
    "unsat-and-inconsistent",
    "props-inconsistent",
];
const CONTROL: &str = "control-consistent-unsat";
const A: &str = "http://example.org/inc#A";
const A_IND: &str = "http://example.org/inc#a";

fn repro(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("gold-standard/inconsistent-repros")
        .join(format!("{name}.ofn"))
}

fn run(args: &[&str], name: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_pellet-rs"))
        .args(args)
        .arg(repro(name))
        .output()
        .unwrap()
}

fn out(o: &Output) -> String {
    String::from_utf8(o.stdout.clone()).unwrap()
}

fn err(o: &Output) -> String {
    String::from_utf8(o.stderr.clone()).unwrap()
}

#[test]
fn the_command_line_errors_where_pellet_does() {
    for name in INCONSISTENT {
        for args in [
            vec!["classify"],
            vec!["realize"],
            vec!["individuals", "--instances", A],
            vec!["individuals", "--types", A_IND],
            vec!["individuals", "--same-as", A_IND],
            vec!["individuals", "--is-different", A_IND, A_IND],
            vec!["explain", "--unsatisfiable", A],
            vec!["explain", "--subclass", A, A],
            vec!["explain", "--instance", A_IND, A, "--all"],
        ] {
            let o = run(&args, name);
            assert_eq!(o.status.code(), Some(3), "{name} {args:?}: {}", err(&o));
            assert!(
                err(&o).contains("ontology is inconsistent"),
                "{name} {args:?}"
            );
            assert_eq!(out(&o), "", "{name} {args:?}");
        }
    }
}

#[test]
fn the_tsv_forms_and_consistency_report_the_verdict() {
    for name in INCONSISTENT {
        assert_eq!(
            out(&run(&["consistency"], name)),
            "Consistent: No\n",
            "{name}"
        );
        for args in [
            vec!["classify", "--format", "tsv"],
            vec!["individuals", "--tsv"],
        ] {
            let o = run(&args, name);
            assert_eq!(o.status.code(), Some(0), "{name} {args:?}: {}", err(&o));
            assert_eq!(out(&o), "consistent\tfalse\n", "{name} {args:?}");
        }
    }
}

#[test]
fn properties_answer_what_pellet_answers_on_an_inconsistent_ontology() {
    // Pellet's OWL API (PropertyTsv, checked in TASK-214): hierarchies, equivalents and inverses are
    // answered, domains and ranges throw InconsistentOntologyException.
    let consistent = out(&run(&["properties"], "control-props-consistent"));
    let o = run(&["properties"], "props-inconsistent");
    assert_eq!(o.status.code(), Some(0), "{}", err(&o));
    let got = out(&o);
    let (header, rest) = got.split_once('\n').unwrap();
    assert_eq!(header, "consistent\tfalse");
    let hierarchy: String = consistent
        .lines()
        .skip(1)
        .filter(|l| !l.contains("dom\t") && !l.contains("rng\t"))
        .map(|l| format!("{l}\n"))
        .collect();
    let exceptions: Vec<&str> = rest
        .lines()
        .filter(|l| l.starts_with("exception"))
        .collect();
    assert_eq!(
        rest.strip_suffix(
            &exceptions
                .iter()
                .map(|l| format!("{l}\n"))
                .collect::<String>()
        ),
        Some(hierarchy.as_str())
    );
    let names: Vec<_> = exceptions
        .iter()
        .map(|l| l.split('\t').nth(1).unwrap())
        .collect();
    assert_eq!(names.len(), 6);
    assert!(exceptions
        .iter()
        .all(|l| l.ends_with("\tInconsistentOntologyException")));
}

#[test]
fn realize_prints_the_tree_with_direct_instances() {
    let o = run(&["realize"], CONTROL);
    assert_eq!(o.status.code(), Some(0), "{}", err(&o));
    let tree = out(&o);
    assert!(tree.contains("#A - (http://example.org/inc#a)\n"), "{tree}");
    assert!(tree.contains("#B\n"), "{tree}");
    assert!(
        tree.contains("= http://www.w3.org/2002/07/owl#Nothing"),
        "{tree}"
    );
}

#[test]
fn explain_gives_the_reason() {
    for name in INCONSISTENT {
        let o = run(&["explain", "--inconsistent"], name);
        assert_eq!(o.status.code(), Some(0), "{name}: {}", err(&o));
        assert!(out(&o).starts_with("Justification 1:"), "{name}");
    }
}

#[test]
fn a_consistent_ontology_with_an_unsatisfiable_class_still_answers() {
    // The control: unsatisfiable is not inconsistent, and Pellet classifies and answers it.
    let o = run(&["classify"], CONTROL);
    assert_eq!(o.status.code(), Some(0), "{}", err(&o));
    assert!(out(&o).contains("= http://www.w3.org/2002/07/owl#Nothing"));
    let o = run(&["individuals", "--types", A_IND, "--direct"], CONTROL);
    assert_eq!(out(&o), format!("{A}\n"));
    assert_eq!(
        run(&["explain", "--inconsistent"], CONTROL).status.code(),
        Some(5)
    );
}

#[test]
fn the_library_errors_where_pellet_throws() {
    for name in INCONSISTENT {
        let text = std::fs::read_to_string(repro(name)).unwrap();
        let (ontology, _): (SetOntology<RcStr>, _) = ofn::reader::read(
            &mut text.as_bytes(),
            ParserConfiguration::new(Build::<RcStr>::new()),
        )
        .unwrap();
        assert_eq!(
            classify(&ontology).unwrap_err(),
            Error::Inconsistent,
            "{name}"
        );
        let (classes, properties) = classify_properties(&ontology).unwrap();
        assert!(classes.is_none(), "{name}");
        let iri = Build::<RcStr>::new().iri(A);
        assert_eq!(
            properties.domains(&iri, false),
            Err(Error::Inconsistent),
            "{name}"
        );
    }
}

#[test]
fn a_test_from_an_abox_found_inconsistent_does_not_search_again() {
    let text = std::fs::read_to_string(repro("abox-disjoint-nominal")).unwrap();
    let (ontology, _): (SetOntology<RcStr>, _) = ofn::reader::read(
        &mut text.as_bytes(),
        ParserConfiguration::new(Build::<RcStr>::new()),
    )
    .unwrap();
    for tracing in [false, true] {
        let mut kb = load(&ontology).kb;
        kb.set_options(Options {
            tracing,
            ..Default::default()
        });
        let iri = Build::<RcStr>::new().iri(A);
        let class = kb.class(&iri);
        let a = kb.terms.class(class);
        assert!(!kb.is_consistent().unwrap());
        let trace = tracing.then(|| kb.trace_inconsistent().unwrap().expect("inconsistent"));
        kb.restart_clock();
        let not_a = kb.terms.not(a);
        assert!(!kb.is_consistent().unwrap());
        assert!(!kb.is_satisfiable(a).unwrap());
        assert!(kb.is_subclass_of(a, not_a).unwrap());
        if let Some(trace) = trace {
            assert!(!trace.axioms.is_empty());
            assert_eq!(kb.trace_unsatisfiable(a).unwrap(), Some(trace));
        }
        assert_eq!(kb.control().progress().expansions, 0, "tracing {tracing}");
    }
}

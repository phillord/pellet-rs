//! The `pellet-rs` binary on small fixtures: output, formats and exit codes.

mod common;

use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

const EL: &str = "Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n\
                  SubClassOf(:A :B) SubClassOf(:B :C) EquivalentClasses(:C :D) \
                  SubClassOf(:U :A) SubClassOf(:U :Z) DisjointClasses(:A :Z))\n";
const NON_EL: &str = "Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n\
                      SubClassOf(:A ObjectUnionOf(:B :C)))\n";
const DATA_RANGE: &str = "Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n\
                          SubClassOf(:A DataSomeValuesFrom(:d <http://www.w3.org/2001/XMLSchema#QName>)))\n";
const INCONSISTENT: &str = "Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n\
                            SubClassOf(<http://www.w3.org/2002/07/owl#Thing> <http://www.w3.org/2002/07/owl#Nothing>))\n";

/// Write `text` as `name` in a fresh directory and return its path. Every call gets its own
/// directory, since the tests run in parallel and a rewrite would truncate a file in use.
fn fixture(name: &str, text: &str) -> PathBuf {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "cli-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(name);
    std::fs::write(&path, text).unwrap();
    path
}

fn run(args: &[&str], file: &PathBuf) -> Output {
    Command::new(env!("CARGO_BIN_EXE_pellet-rs"))
        .args(args)
        .arg(file)
        .output()
        .unwrap()
}

fn stdout(o: &Output) -> String {
    String::from_utf8(o.stdout.clone()).unwrap()
}

fn stderr(o: &Output) -> String {
    String::from_utf8(o.stderr.clone()).unwrap()
}

#[test]
fn classify_prints_the_tree() {
    let o = run(&["classify"], &fixture("el.ofn", EL));
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let (t, owl) = ("http://example.org/t#", "http://www.w3.org/2002/07/owl#");
    let expected = format!(
        "\n {owl}Thing\n    {t}C = {t}D\n       {t}B\n          {t}A\n    {t}Z\n \
         {t}U = {owl}Nothing\n\n"
    );
    assert_eq!(stdout(&o), expected);
}

#[test]
fn classify_prints_the_tree_of_a_long_chain() {
    let n = 300;
    let text = format!(
        "Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n{}\n)\n",
        common::chain_axioms(n)
    );
    let o = run(&["classify"], &fixture("chain.ofn", &text));
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let out = stdout(&o);
    // Blank, Thing, the n classes, Nothing's equivalents are absent, blank.
    assert_eq!(out.lines().count(), n + 3);
    let last = format!("{}http://example.org/t#C0", " ".repeat(3 * n + 1));
    assert_eq!(out.lines().nth(n + 1), Some(last.as_str()));
}

#[test]
fn classify_tsv_matches_the_gold_standard_shape() {
    let o = run(&["classify", "--format", "tsv"], &fixture("el.ofn", EL));
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let out = stdout(&o);
    let t = "http://example.org/t#";
    assert!(out.starts_with("consistent\ttrue\n"));
    assert!(out.contains(&format!("unsat\t{t}U\n")));
    assert!(out.contains(&format!("sub\t{t}A\t{t}D\n")));
    assert!(out.contains(&format!("sub\t{t}C\t{t}D\n")));
    assert!(!out.contains(&format!("sub\t{t}U")));
}

#[test]
fn consistency_reports_yes_and_no() {
    let o = run(&["consistency"], &fixture("el.ofn", EL));
    assert_eq!(stdout(&o), "Consistent: Yes\n");
    let o = run(&["consistency"], &fixture("bad.ofn", INCONSISTENT));
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert_eq!(stdout(&o), "Consistent: No\n");
}

#[test]
fn inconsistent_classify_is_an_error_in_tree_form_only() {
    let f = fixture("bad.ofn", INCONSISTENT);
    let o = run(&["classify"], &f);
    assert_eq!(o.status.code(), Some(3));
    assert!(stderr(&o).contains("inconsistent"));
    let o = run(&["classify", "--format", "tsv"], &f);
    assert_eq!(o.status.code(), Some(0));
    assert_eq!(stdout(&o), "consistent\tfalse\n");
}

#[test]
fn non_el_input_is_classified_by_the_tableau() {
    let o = run(
        &["classify", "--format", "tsv"],
        &fixture("nonel.ofn", NON_EL),
    );
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(stdout(&o).starts_with("consistent\ttrue\n"));
}

const FAMILY: &str = "Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n\
                      SubObjectPropertyOf(:hasKid :hasChild) FunctionalObjectProperty(:hasParent) \
                      InverseObjectProperties(:hasChild :hasParent) \
                      EquivalentClasses(:Parent ObjectSomeValuesFrom(:hasChild :Person)) \
                      ClassAssertion(:Person :alice) ClassAssertion(:Person :bob) ObjectPropertyAssertion(:hasKid :alice :bob) \
                      ObjectPropertyAssertion(:hasKid :carol :bob) \
                      ObjectPropertyAssertion(:hasParent :dan :alice) \
                      ObjectPropertyAssertion(:hasParent :dan :carol))\n";

#[test]
fn individuals_answers_queries_about_individuals() {
    let file = fixture("family.ofn", FAMILY);
    let t = "http://example.org/t#";
    let ask = |args: &[&str]| {
        let mut all = vec!["individuals"];
        all.extend_from_slice(args);
        let o = run(&all, &file);
        assert_eq!(o.status.code(), Some(0), "{args:?}: {}", stderr(&o));
        stdout(&o)
    };
    let lines = |names: &[&str]| {
        names
            .iter()
            .map(|n| format!("{t}{n}\n"))
            .collect::<String>()
    };
    assert_eq!(
        ask(&["--instances", &format!("{t}Parent")]),
        lines(&["alice", "carol"])
    );
    assert_eq!(
        ask(&["--types", &format!("{t}alice"), "--direct"]),
        lines(&["Parent", "Person"])
    );
    assert_eq!(ask(&["--same-as", &format!("{t}alice")]), lines(&["carol"]));
    assert_eq!(
        ask(&["--values", &format!("{t}alice"), &format!("{t}hasChild")]),
        lines(&["bob", "dan"])
    );
    assert_eq!(
        ask(&["--is-same", &format!("{t}alice"), &format!("{t}carol")]),
        "true\n"
    );
    assert_eq!(
        ask(&[
            "--has-value",
            &format!("{t}alice"),
            &format!("{t}hasKid"),
            &format!("{t}dan")
        ]),
        "false\n"
    );
    assert!(ask(&["--tsv"]).starts_with("consistent\ttrue\ndtype\t"));
    // A data property value, as a functional syntax literal.
    let data = fixture(
        "datavalue.ofn",
        "Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n\
         DataPropertyAssertion(:p :a \"5\"^^<http://www.w3.org/2001/XMLSchema#integer>)\n)\n",
    );
    let o = run(
        &[
            "individuals",
            "--data-values",
            &format!("{t}a"),
            &format!("{t}p"),
        ],
        &data,
    );
    assert_eq!(
        stdout(&o),
        "\"5\"^^<http://www.w3.org/2001/XMLSchema#integer>\n"
    );
    // An individual the ontology lacks is an error, not an empty answer.
    let o = run(&["individuals", "--types", &format!("{t}nobody")], &file);
    assert_eq!(o.status.code(), Some(1));
}

#[test]
fn input_neither_classifier_handles_is_declined() {
    let o = run(&["classify"], &fixture("datarange.ofn", DATA_RANGE));
    assert_eq!(o.status.code(), Some(6));
    assert!(stderr(&o).contains("unsupported"), "{}", stderr(&o));
    assert!(stdout(&o).is_empty());
}

#[test]
fn parse_missing_and_unknown_syntax_errors() {
    let o = run(&["classify"], &fixture("junk.ofn", "this is not OWL"));
    assert_eq!(o.status.code(), Some(1));
    assert!(!stderr(&o).is_empty());
    let o = run(&["classify"], &PathBuf::from("/nonexistent/x.ofn"));
    assert_eq!(o.status.code(), Some(1));
    assert!(stderr(&o).contains("/nonexistent/x.ofn"));
    let o = run(&["classify"], &fixture("el.txt", EL));
    assert_eq!(o.status.code(), Some(1));
    assert!(stderr(&o).contains("--input-format"));
}

#[test]
fn input_format_overrides_the_extension() {
    let f = fixture("el.txt", EL);
    let o = run(
        &["classify", "--format", "tsv", "--input-format", "ofn"],
        &f,
    );
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(stdout(&o).contains("consistent\ttrue"));
}

#[test]
fn rdf_xml_and_owl_xml_inputs_load() {
    let rdf = r#"<?xml version="1.0"?>
<rdf:RDF xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#" xmlns:owl="http://www.w3.org/2002/07/owl#" xmlns:rdfs="http://www.w3.org/2000/01/rdf-schema#">
<owl:Ontology rdf:about="http://example.org/t"/>
<owl:Class rdf:about="http://example.org/t#A"><rdfs:subClassOf rdf:resource="http://example.org/t#B"/></owl:Class>
<owl:Class rdf:about="http://example.org/t#B"/>
</rdf:RDF>"#;
    let o = run(&["classify", "--format", "tsv"], &fixture("a.owl", rdf));
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(stdout(&o).contains("sub\thttp://example.org/t#A\thttp://example.org/t#B\n"));
    let owx = r#"<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" ontologyIRI="http://example.org/t">
<Declaration><Class IRI="http://example.org/t#A"/></Declaration>
<SubClassOf><Class IRI="http://example.org/t#A"/><Class IRI="http://example.org/t#B"/></SubClassOf>
</Ontology>"#;
    let o = run(&["classify", "--format", "tsv"], &fixture("a.owx", owx));
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(stdout(&o).contains("sub\thttp://example.org/t#A\thttp://example.org/t#B\n"));
}

#[test]
fn incomplete_rdf_parse_is_declined_naming_the_file() {
    // horned-owl does not map an `owl:intersectionOf` whose object is no list (as in GALEN). It
    // used to leave the bare `owl:Nothing` individual (WebOnt-Nothing-001) unmapped; 7.0 maps it
    // (TASK-322).
    let rdf = r#"<rdf:RDF xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#" xmlns:owl="http://www.w3.org/2002/07/owl#" xml:base="http://example.org/t">
<owl:Ontology/><owl:Class rdf:about="http://example.org/t#A"><owl:intersectionOf rdf:resource="http://example.org/t#Dangling"/></owl:Class></rdf:RDF>"#;
    let file = fixture("partial.owl", rdf);
    for command in ["classify", "consistency"] {
        let o = run(&[command], &file);
        assert_eq!(o.status.code(), Some(6), "{command}");
        assert!(stdout(&o).is_empty(), "{command}");
        let err = stderr(&o);
        assert!(
            err.contains("partial.owl") && err.contains("incomplete RDF parse"),
            "{err}"
        );
    }
}

const T: &str = "http://example.org/t#";

fn rdf_with_import(about: &str, import: Option<&str>, a: &str, b: &str) -> String {
    let import = import
        .map(|i| format!("<owl:imports rdf:resource=\"{i}\"/>"))
        .unwrap_or_default();
    format!(
        "<?xml version=\"1.0\"?>\n<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\" \
         xmlns:owl=\"http://www.w3.org/2002/07/owl#\" xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\">\n\
         <owl:Ontology rdf:about=\"{about}\">{import}</owl:Ontology>\n\
         <owl:Class rdf:about=\"{T}{a}\"><rdfs:subClassOf rdf:resource=\"{T}{b}\"/></owl:Class>\n\
         <owl:Class rdf:about=\"{T}{b}\"/>\n</rdf:RDF>"
    )
}

/// A directory with the main document `name` (A below B) importing `http://example.org/imp`, held in `imported-doc.owl` (named so that horned-owl does not find it by guessing paths next to the main document)
/// (B below C), and a catalog mapping the import IRI to it. Returns `(main, catalog)`.
fn import_fixture(name: &str, catalog_maps_import: bool) -> (PathBuf, PathBuf) {
    let main = fixture(
        name,
        &rdf_with_import(
            "http://example.org/main",
            Some("http://example.org/imp"),
            "A",
            "B",
        ),
    );
    let dir = main.parent().unwrap();
    std::fs::write(
        dir.join("imported-doc.owl"),
        rdf_with_import("http://example.org/imp", None, "B", "C"),
    )
    .unwrap();
    let uri = if catalog_maps_import {
        "<uri name=\"http://example.org/imp\" uri=\"imported-doc.owl\"/>"
    } else {
        ""
    };
    let catalog = dir.join("catalog.xml");
    std::fs::write(
        &catalog,
        format!("<?xml version=\"1.0\"?>\n<catalog xmlns=\"urn:oasis:names:tc:entity:xmlns:xml:catalog\">{uri}</catalog>"),
    )
    .unwrap();
    (main, catalog)
}

#[test]
fn catalog_loads_the_import_closure_and_without_it_imports_are_ignored() {
    let (main, catalog) = import_fixture("mapped.owl", true);
    let with = run(
        &[
            "classify",
            "--format",
            "tsv",
            "--catalog",
            catalog.to_str().unwrap(),
        ],
        &main,
    );
    assert_eq!(with.status.code(), Some(0), "{}", stderr(&with));
    // A below C holds only through the imported B below C.
    assert!(stdout(&with).contains(&format!("sub\t{T}A\t{T}C\n")));
    let without = run(&["classify", "--format", "tsv"], &main);
    assert_eq!(without.status.code(), Some(0), "{}", stderr(&without));
    assert!(stdout(&without).contains(&format!("sub\t{T}A\t{T}B\n")));
    assert!(!stdout(&without).contains(&format!("{T}C")));
}

#[test]
fn import_missing_from_the_catalog_is_an_error() {
    let (main, catalog) = import_fixture("unmapped.owl", false);
    let o = run(&["classify", "--catalog", catalog.to_str().unwrap()], &main);
    assert_eq!(o.status.code(), Some(1));
    assert!(!stderr(&o).is_empty());
}

#[test]
fn unreadable_catalog_is_an_error() {
    let o = run(
        &["classify", "--catalog", "/nonexistent/catalog.xml"],
        &fixture("el-for-catalog.ofn", EL),
    );
    assert_eq!(o.status.code(), Some(1));
    assert!(stderr(&o).contains("/nonexistent/catalog.xml"));
}

#[test]
fn expressivity_prints_the_dl_name() {
    let o = run(&["expressivity"], &fixture("el.ofn", EL));
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert_eq!(stdout(&o), "Expressivity: EL+\n");
    let o = run(&["expressivity"], &fixture("nonel.ofn", NON_EL));
    assert_eq!(stdout(&o), "Expressivity: ALC\n");
}

#[test]
fn a_closed_standard_output_ends_quietly() {
    // more output than a pipe holds, so the writing fails however late the reader closes
    let classes: String = (0..5000)
        .map(|i| format!("Declaration(Class(:C{i}))\n"))
        .collect();
    let file = fixture(
        "closed.ofn",
        &format!(
            "Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n{classes})\n"
        ),
    );
    let mut child = Command::new(env!("CARGO_BIN_EXE_pellet-rs"))
        .arg("classify")
        .arg(&file)
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    drop(child.stdout.take());
    let out = child.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
}

/// A pipe nothing reads, to which every write fails: the input of a process that has ended.
fn closed_pipe() -> std::process::Stdio {
    let mut ended = Command::new(env!("CARGO_BIN_EXE_pellet-rs"))
        .arg("--version")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::null())
        .spawn()
        .unwrap();
    let input = ended.stdin.take().unwrap();
    ended.wait().unwrap();
    input.into()
}

#[test]
fn a_closed_standard_error_loses_the_diagnostics_only() {
    // A failure, which has a message, and a run that reports its progress.
    for (args, code) in [
        (["classify", "--timeout=0"], 4),
        (["classify", "--progress"], 0),
    ] {
        let status = Command::new(env!("CARGO_BIN_EXE_pellet-rs"))
            .args(args)
            .arg(fixture("non_el.ofn", NON_EL))
            .stdout(std::process::Stdio::null())
            .stderr(closed_pipe())
            .status()
            .unwrap();
        assert_eq!(status.code(), Some(code), "{args:?}");
    }
}

#[test]
fn a_timeout_that_has_run_out_exits_4() {
    let o = run(
        &["classify", "--timeout", "0"],
        &fixture("non_el.ofn", NON_EL),
    );
    assert_eq!(o.status.code(), Some(4), "{}", stderr(&o));
    assert!(stderr(&o).contains("timed out"), "{}", stderr(&o));
    let o = run(
        &["classify", "--timeout", "600"],
        &fixture("non_el.ofn", NON_EL),
    );
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
}

#[test]
fn a_timeout_longer_than_the_clock_holds_is_none() {
    let o = run(&["classify", "--timeout", "1e19"], &fixture("el.ofn", EL));
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
}

#[test]
fn a_bad_timeout_is_a_usage_error_not_a_panic() {
    for bad in ["-1", "NaN", "inf", "1e30", "soon"] {
        let o = run(
            &["classify", &format!("--timeout={bad}")],
            &fixture("non_el.ofn", NON_EL),
        );
        assert_eq!(o.status.code(), Some(2), "{bad}: {}", stderr(&o));
        assert!(stderr(&o).contains("--timeout"), "{bad}: {}", stderr(&o));
        assert!(!stderr(&o).contains("panicked"), "{bad}: {}", stderr(&o));
    }
}

#[test]
fn progress_goes_to_stderr() {
    let o = run(&["classify", "--progress"], &fixture("non_el.ofn", NON_EL));
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(stderr(&o).contains("classes"), "{}", stderr(&o));
}

#[test]
fn explain_max_zero_is_a_usage_error() {
    let o = run(
        &["explain", "--inconsistent", "--all", "--max", "0"],
        &fixture("el.ofn", EL),
    );
    assert_eq!(o.status.code(), Some(2), "{}", stderr(&o));
    assert!(stderr(&o).contains("--max"), "{}", stderr(&o));
    assert_eq!(stdout(&o), "");
}

#[test]
fn explain_prints_a_justification() {
    let t = "http://example.org/t#";
    let (a, d) = (format!("{t}A"), format!("{t}D"));
    let o = run(&["explain", "--subclass", &a, &d], &fixture("el.ofn", EL));
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let out = stdout(&o);
    assert!(out.starts_with("Justification 1:"), "{out}");
    for axiom in [
        "SubClassOf(<{t}A> <{t}B>)",
        "SubClassOf(<{t}B> <{t}C>)",
        "EquivalentClasses(<{t}C> <{t}D>)",
    ] {
        let axiom = axiom.replace("{t}", t);
        assert!(out.contains(&axiom), "{axiom} not in {out}");
    }
    assert!(!out.contains("DisjointClasses"), "{out}");
    // not entailed: exit 5
    let o = run(&["explain", "--subclass", &d, &a], &fixture("el.ofn", EL));
    assert_eq!(o.status.code(), Some(5), "{}", stderr(&o));
    // a target is required
    let o = run(&["explain"], &fixture("el.ofn", EL));
    assert_eq!(o.status.code(), Some(2), "{}", stderr(&o));
}

#[test]
fn axioms_reports_loaded_ignored_and_unsupported() {
    let text = "Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n\
                SubClassOf(:A :B) AnnotationAssertion(<http://www.w3.org/2000/01/rdf-schema#label> :A \"a\"))\n";
    let o = run(&["axioms"], &fixture("ax.ofn", text));
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let out = stdout(&o);
    assert!(out.contains("loaded\tSubClassOf\t1"), "{out}");
    assert!(out.contains("ignored\tAnnotationAssertion\t1\t"), "{out}");
    assert!(!out.contains("unsupported"), "{out}");
}

#[test]
fn a_declined_ontology_lists_every_unsupported_axiom() {
    let text = "Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n\
                ClassAssertion(:A :a)\n\
                DLSafeRule(Body(ClassAtom(:A Variable(:x)) BuiltInAtom(<http://www.w3.org/2003/11/swrlb#equal> Variable(:v) \"1\")) \
                Head(ClassAtom(:B Variable(:x))))\n\
                DLSafeRule(Body(ClassAtom(:A Variable(:x)) BuiltInAtom(<http://www.w3.org/2003/11/swrlb#equal> Variable(:v) \"1\")) \
                Head(ClassAtom(:C Variable(:x)))))\n";
    let file = fixture("rules.ofn", text);
    let o = run(&["classify"], &file);
    assert_eq!(o.status.code(), Some(6));
    assert!(
        stderr(&o).contains("unsupported: Rule (x2)"),
        "{}",
        stderr(&o)
    );
    let o = run(&["axioms"], &file);
    assert!(
        stdout(&o).contains("unsupported\tRule\t2\t"),
        "{}",
        stdout(&o)
    );
}

#[test]
fn a_rule_pellet_ignores_is_a_warning_not_a_decline() {
    let text = "Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n\
                ClassAssertion(:A :a) SubClassOf(:A :B)\n\
                DLSafeRule(Body(ClassAtom(:A Variable(:x)) SameIndividualAtom(Variable(:x) Variable(:y))) \
                Head(ClassAtom(:C Variable(:x)))))\n";
    let file = fixture("ignored-rule.ofn", text);
    let o = run(&["classify"], &file);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(
        stderr(&o).contains("warning: Rule: rule ignored: a SameIndividual atom"),
        "{}",
        stderr(&o)
    );
    let o = run(&["axioms"], &file);
    assert!(stdout(&o).contains("warning\tRule\t"), "{}", stdout(&o));
    assert!(!stdout(&o).contains("unsupported"), "{}", stdout(&o));
}

#[cfg(unix)]
#[test]
fn ctrl_c_stops_a_running_saturation_with_exit_4() {
    use std::time::{Duration, Instant};
    let n = 8000;
    let axioms: String = (1..n)
        .map(|i| format!("SubClassOf(:C{} :C{i})\n", i - 1))
        .collect();
    let file = fixture(
        "chain.ofn",
        &format!("Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n{axioms})\n"),
    );
    let child = Command::new(env!("CARGO_BIN_EXE_pellet-rs"))
        .arg("classify")
        .arg(&file)
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    // Long enough for the file to load and the saturation to start, far short of its end.
    std::thread::sleep(Duration::from_millis(1500));
    let start = Instant::now();
    let status = Command::new("kill")
        .args(["-INT", &child.id().to_string()])
        .status()
        .unwrap();
    assert!(status.success());
    let output = child.wait_with_output().unwrap();
    assert_eq!(output.status.code(), Some(4), "{}", stderr(&output));
    assert!(stderr(&output).contains("cancelled"), "{}", stderr(&output));
    assert!(start.elapsed() < Duration::from_secs(3));
}

#[test]
fn ordering_the_blockers_from_the_start_changes_no_answer() {
    let file = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("gold-standard/sat-repros/funcinv-blocking-flags-never-settle.ofn");
    let plain = run(&["classify", "--format", "tsv"], &file);
    let ordered = run(&["classify", "--format", "tsv", "--order-blockers"], &file);
    assert_eq!(ordered.status.code(), Some(0), "{}", stderr(&ordered));
    assert_eq!(stdout(&ordered), stdout(&plain));
}

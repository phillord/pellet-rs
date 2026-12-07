//! Roundtrip check (TASK-77): every corpus ontology is read, written back in each of OWL functional
//! syntax, OWL/XML and RDF/XML, and read again; the axioms must be the same. Then `pellet-rs classify` of
//! the original and of the written copies must print the same class hierarchy, so a writer or parser
//! change cannot silently change reasoning results (TASK-250).
//!
//! Axioms are compared with `"x"^^xsd:string` read as the simple literal `"x"`: OWL 2 has them as one
//! literal and horned-owl's writers or readers do not keep the difference (TASK-227). Two further
//! normalisations, both applied to both sides (TASK-329): anonymous individuals are renamed canonically
//! (their labels carry no meaning and the readers number them afresh), and for OFN only a one-operand
//! `ObjectIntersectionOf`/`ObjectUnionOf` is read as its operand (the OFN writer prints it so by design,
//! since the OFN grammar needs two operands; horned-owl d8830b62, issue 235). Nothing else is loosened.
//!
//! Opt-in: `ROUNDTRIP_FULL=1 cargo test --release --test roundtrip -- --nocapture`. Each document is read
//! on its own (no imports: both sides of the comparison see the same document). Environment:
//! - `ROUNDTRIP_ONLY=id,id`: restrict the run (manifest ids such as `corpus/FAO`).
//! - `ROUNDTRIP_MAX_MB`: skip documents over this size (default 100).
//! - `ROUNDTRIP_CLASSIFY_SECS`: per-classification limit for the before/after comparison (default 30);
//!   a document either side cannot classify in time is not compared.
//! - `ROUNDTRIP_CLASSIFY`: which written copies are classified and compared with the original: a comma
//!   list of `ofn,owx,rdf`, `all`, or `none` (default `owx`; classifying all three costs about three times
//!   as much).
//! - `ROUNDTRIP_CLASSIFY_BUDGET_SECS`: total time for all classification in the run (default 0 = no limit).
//!   Each classification gets at most the time left; once spent, remaining documents are `not compared
//!   (budget)`. Documents are taken in manifest order, so a spent budget leaves the last ones unchecked.
//! - `ROUNDTRIP_REPORT_DIR`: where `roundtrip.tsv` and `roundtrip-summary.txt` are written (default
//!   `target/roundtrip`).
//!
//! Outcomes per document: `same` (all three syntaxes and the classification agree), `differ` (axiom sets or
//! classifications differ), `failed` (a write or a re-read failed, or panicked), `skipped` (source not read
//! completely, too big, unreadable). `corpus/roundtrip_known.txt` lists `id # reason` for understood
//! differences; they report as `known`. The test fails on any unlisted `differ` or `failed`, and on a listed
//! document that now round-trips.

mod common;

use std::collections::{BTreeMap, BTreeSet};
use std::io::Cursor;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::rc::Rc;
use std::time::{Duration, Instant};

use common::runner::known_failures;
use common::{corpus_dir, env_u64, format_of, opt_in_corpus, read_manifest, resolve, selected};
use horned_owl::io::{ofn, owx, rdf, ParserConfiguration, RDFParserConfiguration};
use horned_owl::model::{
    AnnotatedComponent, AnonymousIndividual, ClassExpression, Component, Literal,
    RcAnnotatedComponent, RcStr,
};
use horned_owl::ontology::component_mapped::ComponentMappedOntology;
use horned_owl::visitor::mutable::{VisitMut, WalkMut};
use pellet::datatypes::XSD_STRING;
use pellet::reasoner::Ontology;
use pellet::syntax::{read_file_lenient, Syntax};

type Components = BTreeSet<AnnotatedComponent<RcStr>>;
type Mapped = ComponentMappedOntology<RcStr, Rc<AnnotatedComponent<RcStr>>>;

const FORMATS: [Syntax; 3] = [Syntax::Ofn, Syntax::Owx, Syntax::Rdf];

fn name(s: Syntax) -> &'static str {
    match s {
        Syntax::Ofn => "ofn",
        Syntax::Owx => "owx",
        Syntax::Rdf => "rdf",
        Syntax::Omn => "omn",
    }
}

/// Rewrites every `xsd:string`-typed literal as the simple literal it is syntactic sugar for.
struct SimpleStrings;

impl VisitMut<RcStr> for SimpleStrings {
    fn visit_literal(&mut self, l: &mut Literal<RcStr>) {
        if let Literal::Datatype {
            literal,
            datatype_iri,
        } = l
        {
            if &**datatype_iri == XSD_STRING {
                let literal = std::mem::take(literal);
                *l = Literal::Simple { literal };
            }
        }
    }
}

/// Replaces a one-operand `ObjectIntersectionOf`/`ObjectUnionOf` by its operand, at any depth.
struct SingleOperand;

impl VisitMut<RcStr> for SingleOperand {
    fn visit_class_expression(&mut self, ce: &mut ClassExpression<RcStr>) {
        while let ClassExpression::ObjectIntersectionOf(ops) | ClassExpression::ObjectUnionOf(ops) =
            ce
        {
            if ops.len() != 1 {
                break;
            }
            let operand = ops.pop().unwrap();
            *ce = operand;
        }
    }
}

/// Gives every anonymous individual one label, so that axioms can be sorted without regard to labels.
struct BlankAnonymous;

impl VisitMut<RcStr> for BlankAnonymous {
    fn visit_anonymous_individual(&mut self, a: &mut AnonymousIndividual<RcStr>) {
        *a = AnonymousIndividual(RcStr::from(""));
    }
}

/// Numbers the anonymous individuals by first appearance (`anon0`, `anon1`, ...).
struct NumberAnonymous<'a>(&'a mut BTreeMap<RcStr, usize>);

impl VisitMut<RcStr> for NumberAnonymous<'_> {
    fn visit_anonymous_individual(&mut self, a: &mut AnonymousIndividual<RcStr>) {
        let next = self.0.len();
        let n = *self.0.entry(a.0.clone()).or_insert(next);
        *a = AnonymousIndividual(RcStr::from(format!("anon{n}")));
    }
}

/// Renames the anonymous individuals of `axioms` by first appearance in the order of the axioms with
/// all anonymous labels blanked. A bijective renaming per document, so isomorphic documents compare
/// equal and different structure does not (axioms differing only in which anonymous individual they
/// mention may be ordered either way; that can only make equal documents differ, never the reverse).
fn canonical_anonymous(axioms: Vec<AnnotatedComponent<RcStr>>) -> Vec<AnnotatedComponent<RcStr>> {
    let mut keyed: Vec<_> = axioms
        .into_iter()
        .map(|c| {
            let mut blank = c.clone();
            WalkMut::new(BlankAnonymous).annotated_component(&mut blank);
            (blank, c)
        })
        .collect();
    keyed.sort_by(|a, b| a.0.cmp(&b.0));
    let mut seen = BTreeMap::new();
    let mut number = WalkMut::new(NumberAnonymous(&mut seen));
    keyed
        .into_iter()
        .map(|(_, mut c)| {
            number.annotated_component(&mut c);
            c
        })
        .collect()
}

/// The axioms of `o` in the form they are compared in; `ofn` also reads a one-operand intersection or
/// union as its operand.
fn components(o: &Ontology, ofn: bool) -> Components {
    let mut strings = WalkMut::new(SimpleStrings);
    let mut single = WalkMut::new(SingleOperand);
    let axioms = o
        .iter()
        .cloned()
        .map(|mut c| {
            strings.annotated_component(&mut c);
            if ofn {
                single.annotated_component(&mut c);
            }
            c
        })
        .collect();
    canonical_anonymous(axioms).into_iter().collect()
}

/// Write `o` in `syntax`.
fn write(o: &Ontology, syntax: Syntax) -> Result<Vec<u8>, String> {
    let mapped: Mapped = o.iter().cloned().collect();
    let out = match syntax {
        Syntax::Ofn => ofn::writer::write(Vec::new(), &mapped, None),
        Syntax::Owx => owx::writer::write(Vec::new(), &mapped, None),
        Syntax::Rdf => rdf::writer::write(Vec::new(), &mapped, None),
        Syntax::Omn => return Err("no Manchester writer".into()),
    };
    out.map_err(|e| e.to_string())
}

/// Read `bytes` as `syntax`; the flag is false for an incomplete RDF parse.
fn read(bytes: &[u8], syntax: Syntax) -> Result<(Ontology, bool), String> {
    let config = ParserConfiguration::default();
    let mut input = Cursor::new(bytes);
    match syntax {
        Syntax::Ofn => ofn::reader::read(&mut input, config).map(|o| (o.0, true)),
        Syntax::Owx => owx::reader::read(&mut input, config).map(|o| (o.0, true)),
        Syntax::Rdf => rdf::reader::read::<_, RcAnnotatedComponent, _, _>(
            &mut input,
            RDFParserConfiguration::default(),
        )
        .map(|(o, incomplete)| (o.into(), incomplete.is_complete())),
        Syntax::Omn => return Err("no Manchester roundtrip".into()),
    }
    .map_err(|e| e.to_string())
}

/// Up to three components in only one of the sets, for the report.
fn describe_diff(before: &Components, after: &Components) -> String {
    let show = |label: &str, only: Vec<&AnnotatedComponent<RcStr>>| {
        let first: Vec<String> = only
            .iter()
            .take(2)
            .map(|c| format!("{:?}", c.component).chars().take(260).collect())
            .collect();
        format!("{label} {}: {}", only.len(), first.join(", "))
    };
    let lost: Vec<_> = before.difference(after).collect();
    let gained: Vec<_> = after.difference(before).collect();
    [
        (!lost.is_empty()).then(|| show("lost", lost)),
        (!gained.is_empty()).then(|| show("gained", gained)),
    ]
    .into_iter()
    .flatten()
    .collect::<Vec<_>>()
    .join("; ")
}

enum Step {
    Same,
    Differ(String),
    Failed(String),
}

/// Write `o` in `syntax`, read it back, compare the axiom sets. Panics in horned-owl are failures.
fn roundtrip(o: &Ontology, syntax: Syntax) -> (Step, Option<Vec<u8>>) {
    let attempt = catch_unwind(AssertUnwindSafe(|| {
        let bytes = write(o, syntax).map_err(|e| format!("write: {e}"))?;
        let (back, complete) = read(&bytes, syntax).map_err(|e| format!("re-read: {e}"))?;
        if !complete {
            return Err("re-read: incomplete RDF parse".to_string());
        }
        let ofn = syntax == Syntax::Ofn;
        let (before, after) = (components(o, ofn), components(&back, ofn));
        Ok((
            bytes,
            (before != after).then(|| describe_diff(&before, &after)),
        ))
    }));
    match attempt {
        Ok(Ok((bytes, None))) => (Step::Same, Some(bytes)),
        Ok(Ok((bytes, Some(d)))) => (Step::Differ(d), Some(bytes)),
        Ok(Err(e)) => (Step::Failed(e), None),
        Err(_) => (Step::Failed("panic".into()), None),
    }
}

/// `pellet-rs classify` output (sorted lines) and exit code, or `None` on timeout.
fn classify(file: &Path, secs: u64) -> Option<(i32, Vec<String>)> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_pellet-rs"))
        .args([
            "classify",
            "--format",
            "tsv",
            "--timeout",
            &secs.to_string(),
        ])
        .arg(file)
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .expect("run pellet-rs");
    let out = child.stdout.take().unwrap();
    let reader = std::thread::spawn(move || {
        let mut text = String::new();
        std::io::Read::read_to_string(&mut std::io::BufReader::new(out), &mut text).ok();
        text
    });
    let start = Instant::now();
    let status = loop {
        if let Some(s) = child.try_wait().unwrap() {
            break s;
        }
        if start.elapsed() > Duration::from_secs(secs + 10) {
            child.kill().ok();
            child.wait().ok();
            return None;
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    let mut lines: Vec<String> = reader.join().unwrap().lines().map(str::to_string).collect();
    lines.sort();
    match status.code() {
        Some(4) | None => None,
        Some(c) => Some((c, lines)),
    }
}

/// Total classification time allowed for the run (`ROUNDTRIP_CLASSIFY_BUDGET_SECS`, 0 = unlimited).
struct Budget {
    total: Option<Duration>,
    used: Duration,
}

impl Budget {
    fn new(secs: u64) -> Self {
        Budget {
            total: (secs > 0).then(|| Duration::from_secs(secs)),
            used: Duration::ZERO,
        }
    }

    /// The per-classification limit in seconds (`cap` or what is left), or `None` when nothing is left.
    fn limit(&self, cap: u64) -> Option<u64> {
        match self.total {
            None => Some(cap),
            Some(t) => {
                let left = t.saturating_sub(self.used).as_secs();
                (left > 0).then_some(cap.min(left))
            }
        }
    }

    /// `classify`, charged to the budget; `None` if the budget is spent or the run timed out.
    fn classify(&mut self, file: &Path, cap: u64) -> Classified {
        let secs = self.limit(cap).ok_or("budget")?;
        let t = Instant::now();
        let r = classify(file, secs);
        self.used += t.elapsed();
        Ok(r)
    }
}

/// Which written copies to classify (`ROUNDTRIP_CLASSIFY`).
fn classify_syntaxes(spec: &str) -> Vec<Syntax> {
    let spec = spec.trim();
    FORMATS
        .into_iter()
        .filter(|f| spec == "all" || spec.split(',').any(|w| w.trim() == name(*f)))
        .collect()
}

/// Compare the classification of the original with that of one written copy: `Ok(None)` if the same,
/// `Ok(Some(why))` if different, `Err(why)` if not compared.
fn compare_classification(
    original: &Option<(i32, Vec<String>)>,
    copy: &Option<(i32, Vec<String>)>,
) -> Result<Option<String>, String> {
    match (original, copy) {
        (Some((ca, la)), Some((cb, lb))) => {
            if ca != cb {
                Ok(Some(format!("classify exit code {ca} before, {cb} after")))
            } else if la != lb {
                let only: Vec<&String> = la.iter().filter(|l| !lb.contains(l)).take(2).collect();
                Ok(Some(format!(
                    "classification differs: {} lines before, {} after; e.g. {only:?}",
                    la.len(),
                    lb.len()
                )))
            } else {
                Ok(None)
            }
        }
        (None, None) => Err("classification timed out both sides".into()),
        (Some(_), None) => Ok(Some(
            "classification timed out only after the roundtrip".into(),
        )),
        (None, Some(_)) => Err("classification timed out only before".into()),
    }
}

struct Row {
    id: String,
    outcome: String,
    bytes: u64,
    wall: f64,
    cols: Vec<String>,
    note: String,
}

impl Row {
    fn tsv(&self) -> String {
        format!(
            "{}\t{}\t{}\t{:.2}\t{}\t{}",
            self.id,
            self.outcome,
            self.bytes,
            self.wall,
            self.cols.join("\t"),
            self.note.replace('\t', " ")
        )
    }
}

/// Classification settings for a run: which copies, the per-run limit and the shared budget.
struct Classifier {
    tmp: PathBuf,
    secs: u64,
    syntaxes: Vec<Syntax>,
    budget: Budget,
}

type Classified = Result<Option<(i32, Vec<String>)>, &'static str>;

impl Classifier {
    /// Classify the written copy and compare it with the original's classification (`original` is
    /// filled on first use and shared by the syntaxes).
    fn compare_copy(
        &mut self,
        id: &str,
        file: &Path,
        syntax: Syntax,
        bytes: &[u8],
        original: &mut Option<Classified>,
    ) -> Result<Option<String>, String> {
        let a = original.get_or_insert_with(|| self.budget.classify(file, self.secs));
        let a = a.clone().map_err(str::to_string)?;
        let copy = self
            .tmp
            .join(format!("{}.{}", id.replace('/', "_"), name(syntax)));
        std::fs::write(&copy, bytes).unwrap();
        let b = self.budget.classify(&copy, self.secs);
        std::fs::remove_file(&copy).ok();
        compare_classification(&a, &b.map_err(str::to_string)?)
    }

    /// One column per written syntax (`-` if not classified); differences go to `notes`, and the worst
    /// outcome becomes `differ`.
    fn columns(
        &mut self,
        id: &str,
        file: &Path,
        copies: &[(Syntax, Option<Vec<u8>>)],
        notes: &mut Vec<String>,
        worst: &mut &'static str,
    ) -> Vec<String> {
        let mut original = None; // the original's classification, made on first need
        let mut cols = Vec::new();
        for (syntax, bytes) in copies {
            if !self.syntaxes.contains(syntax) {
                cols.push("-".to_string());
                continue;
            }
            let Some(bytes) = bytes else {
                cols.push("not compared".into());
                continue;
            };
            let outcome = self.compare_copy(id, file, *syntax, bytes, &mut original);
            cols.push(match outcome {
                Ok(None) => "same".to_string(),
                Ok(Some(d)) => {
                    notes.push(format!("{}: {d}", name(*syntax)));
                    *worst = "differ";
                    "differ".into()
                }
                Err(why) => {
                    notes.push(format!("{}: {why}", name(*syntax)));
                    if why == "budget" {
                        "budget"
                    } else {
                        "not compared"
                    }
                    .into()
                }
            });
        }
        cols
    }
}

fn check_entry(id: &str, file: &Path, format: &str, cls: &mut Classifier, row: &mut Row) -> String {
    let syntax = match format {
        "ofn" => Syntax::Ofn,
        "owl_xml" => Syntax::Owx,
        "omn" => Syntax::Omn,
        _ => Syntax::Rdf,
    };
    let read = match catch_unwind(AssertUnwindSafe(|| read_file_lenient(file, syntax))) {
        Ok(Ok(r)) if r.complete => r.ontology,
        Ok(Ok(_)) => {
            row.note = "source RDF parse incomplete".into();
            return "skipped".into();
        }
        Ok(Err(e)) => {
            row.note = e.chars().take(150).collect();
            return "skipped".into();
        }
        Err(_) => {
            row.note = "panic reading the source".into();
            return "skipped".into();
        }
    };
    let (mut worst, mut notes, mut copies) = ("same", Vec::new(), Vec::new());
    for f in FORMATS {
        let (step, bytes) = roundtrip(&read, f);
        let (col, outcome) = match &step {
            Step::Same => ("same".to_string(), "same"),
            Step::Differ(d) => {
                notes.push(format!("{}: {d}", name(f)));
                ("differ".into(), "differ")
            }
            Step::Failed(e) => {
                notes.push(format!("{}: {e}", name(f)));
                ("failed".into(), "failed")
            }
        };
        row.cols.push(col);
        if outcome == "failed" || (outcome == "differ" && worst == "same") {
            worst = outcome;
        }
        copies.push((f, bytes));
    }
    let class_cols = cls.columns(id, file, &copies, &mut notes, &mut worst);
    row.cols.extend(class_cols);
    row.note = notes.join(" | ").chars().take(400).collect();
    worst.into()
}

fn summarise(rows: &[Row], wall: f64, classify: f64) -> String {
    let n = |k: &str| rows.iter().filter(|r| r.outcome == k).count();
    let col = |i: usize, k: &str| {
        rows.iter()
            .filter(|r| r.cols.get(i).is_some_and(|c| c == k))
            .count()
    };
    // The classification columns are 3..6.
    let cls = |k: &str| (3..6).map(|i| col(i, k)).sum::<usize>();
    format!(
        "roundtrip: {} documents: same {} | known {} | DIFFER {} | FAILED {} | skipped {} | unexpected-same {}\n\
         per syntax differing: ofn {}, owx {}, rdf {}\n\
         classification: compared {}, differing {}, not compared {}, over budget {}\n\
         total wall-clock {wall:.0}s, classification {classify:.0}s\n",
        rows.len(),
        n("same"),
        n("known"),
        n("differ"),
        n("failed"),
        n("skipped"),
        n("unexpected-same"),
        col(0, "differ") + col(0, "failed"),
        col(1, "differ") + col(1, "failed"),
        col(2, "differ") + col(2, "failed"),
        cls("same") + cls("differ"),
        cls("differ"),
        cls("not compared"),
        cls("budget"),
    )
}

#[test]
fn roundtrip_over_corpus() {
    let manifest = read_manifest();
    if opt_in_corpus("ROUNDTRIP_FULL", &manifest).is_none() {
        return;
    }
    let max_bytes = env_u64("ROUNDTRIP_MAX_MB", 100) << 20;
    let spec = std::env::var("ROUNDTRIP_CLASSIFY").unwrap_or_else(|_| "owx".into());
    let known = known_failures(&corpus_dir().join("roundtrip_known.txt"));
    let dir = PathBuf::from(
        std::env::var("ROUNDTRIP_REPORT_DIR").unwrap_or_else(|_| "target/roundtrip".into()),
    );
    std::fs::create_dir_all(&dir).unwrap();
    let mut cls = Classifier {
        tmp: dir.clone(),
        secs: env_u64("ROUNDTRIP_CLASSIFY_SECS", 30),
        syntaxes: classify_syntaxes(&spec),
        budget: Budget::new(env_u64("ROUNDTRIP_CLASSIFY_BUDGET_SECS", 0)),
    };
    let started = Instant::now();
    let mut rows: Vec<Row> = Vec::new();
    for e in manifest["entries"].as_array().unwrap() {
        let id = e["id"].as_str().unwrap();
        if !selected("ROUNDTRIP_ONLY", id) || e["root"].as_str().is_none_or(|r| r == "whelk") {
            continue;
        }
        let path = e["path"].as_str().unwrap();
        let file = resolve(&manifest, e["root"].as_str().unwrap(), path);
        let bytes = std::fs::metadata(&file).map(|m| m.len()).unwrap_or(0);
        let mut row = Row {
            id: id.into(),
            outcome: String::new(),
            bytes,
            wall: 0.0,
            cols: vec![],
            note: String::new(),
        };
        let t = Instant::now();
        let outcome = if bytes > max_bytes {
            row.note = format!("over size cap ({} MB)", max_bytes >> 20);
            "skipped".to_string()
        } else {
            check_entry(id, &file, format_of(path), &mut cls, &mut row)
        };
        row.wall = t.elapsed().as_secs_f64();
        row.outcome = match (outcome.as_str(), known.contains_key(id)) {
            ("same", true) => "unexpected-same".into(),
            ("differ" | "failed", true) => "known".into(),
            (o, _) => o.into(),
        };
        eprintln!("{}", row.tsv());
        rows.push(row);
    }
    let summary = summarise(
        &rows,
        started.elapsed().as_secs_f64(),
        cls.budget.used.as_secs_f64(),
    );
    eprintln!("{summary}");
    let body: Vec<String> = rows.iter().map(Row::tsv).collect();
    std::fs::write(
        dir.join("roundtrip.tsv"),
        format!(
            "id\toutcome\tbytes\twall_s\tofn\towx\trdf\tcls_ofn\tcls_owx\tcls_rdf\tnote\n{}\n",
            body.join("\n")
        ),
    )
    .unwrap();
    std::fs::write(dir.join("roundtrip-summary.txt"), &summary).unwrap();
    let bad: Vec<String> = rows
        .iter()
        .filter(|r| matches!(r.outcome.as_str(), "differ" | "failed" | "unexpected-same"))
        .map(|r| format!("{} {}: {}", r.outcome, r.id, r.note))
        .collect();
    assert!(
        bad.is_empty(),
        "{} roundtrip problems:\n{}",
        bad.len(),
        bad.join("\n")
    );
}

#[test]
fn xsd_string_literals_compare_as_simple() {
    // The literal as an annotation value, a nested axiom annotation and inside a class expression.
    let parse = |lit: &str| {
        let text = format!(
            "Prefix(:=<urn:t#>)\n\
             Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
             Ontology(\n\
             AnnotationAssertion(Annotation(Annotation(:p {lit}) :p {lit}) :p :a {lit})\n\
             SubClassOf(:A DataSomeValuesFrom(:d DataOneOf({lit})))\n\
             )"
        );
        read(text.as_bytes(), Syntax::Ofn).unwrap().0
    };
    let (typed, simple) = (parse("\"x\"^^xsd:string"), parse("\"x\""));
    assert_eq!(components(&typed, false), components(&simple, false));
    for other in ["\"x\"^^xsd:token", "\"x\"@en", "\"y\""] {
        assert_ne!(
            components(&parse(other), false),
            components(&simple, false),
            "{other}"
        );
    }
}

#[test]
fn normalisations_are_narrow() {
    let parse = |axioms: &str| {
        let text = format!("Prefix(:=<urn:t#>)\nOntology(\n{axioms}\n)");
        read(text.as_bytes(), Syntax::Ofn).unwrap().0
    };
    // `SubClassOf(:A :B)` with the subclass wrapped in a one-operand union or intersection, as the RDF
    // and OWL/XML readers build it and the OFN writer prints it.
    let bare = parse("SubClassOf(:A :B)");
    let wrap = |union: bool| -> Ontology {
        bare.iter()
            .cloned()
            .map(|mut c| {
                if let Component::SubClassOf(ax) = &mut c.component {
                    let one = vec![ax.sub.clone()];
                    ax.sub = if union {
                        ClassExpression::ObjectUnionOf(one)
                    } else {
                        ClassExpression::ObjectIntersectionOf(one)
                    };
                }
                c
            })
            .collect()
    };
    for union in [false, true] {
        assert_eq!(components(&bare, true), components(&wrap(union), true));
        // Only for OFN.
        assert_ne!(components(&bare, false), components(&wrap(union), false));
    }
    // Two operands, other constructors and different operands still differ.
    let two = parse("SubClassOf(:A ObjectIntersectionOf(:B :C))");
    let one = parse("SubClassOf(:A :B)");
    assert_ne!(components(&two, true), components(&one, true));
    let some = parse("SubClassOf(:A ObjectSomeValuesFrom(:r :B))");
    let all = parse("SubClassOf(:A ObjectAllValuesFrom(:r :B))");
    assert_ne!(components(&some, true), components(&all, true));
    // Anonymous labels are renamed, structure is not.
    let anon = |a: &str, b: &str| {
        parse(&format!(
            "ClassAssertion(:A _:{a})\nClassAssertion(:B _:{b})\nObjectPropertyAssertion(:r _:{a} _:{b})"
        ))
    };
    assert_eq!(
        components(&anon("x", "y"), false),
        components(&anon("p", "q"), false)
    );
    let swapped = parse(
        "ClassAssertion(:A _:x)\nClassAssertion(:B _:y)\nObjectPropertyAssertion(:r _:y _:x)",
    );
    assert_ne!(
        components(&anon("x", "y"), false),
        components(&swapped, false)
    );
}

#[test]
fn classify_selection_and_budget() {
    assert_eq!(classify_syntaxes("owx"), vec![Syntax::Owx]);
    assert_eq!(
        classify_syntaxes("ofn, rdf"),
        vec![Syntax::Ofn, Syntax::Rdf]
    );
    assert_eq!(classify_syntaxes("all"), FORMATS.to_vec());
    assert!(classify_syntaxes("none").is_empty());
    let mut b = Budget::new(0);
    assert_eq!(b.limit(30), Some(30));
    b = Budget::new(10);
    assert_eq!(b.limit(30), Some(10));
    b.used = Duration::from_secs(4);
    assert_eq!(b.limit(30), Some(6));
    assert_eq!(b.limit(3), Some(3));
    b.used = Duration::from_secs(10);
    assert_eq!(b.limit(30), None);
    assert_eq!(b.classify(Path::new("/nonexistent"), 30), Err("budget"));
}

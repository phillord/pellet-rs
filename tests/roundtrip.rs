//! Roundtrip check (TASK-77): every corpus ontology is read, written back in each of OWL functional
//! syntax, OWL/XML and RDF/XML, and read again; the axioms must be the same. Then `pellet-rs classify` of
//! the original and of the OWL/XML copy must print the same class hierarchy, so a writer or parser
//! change cannot silently change reasoning results.
//!
//! Opt-in: `ROUNDTRIP_FULL=1 cargo test --release --test roundtrip -- --nocapture`. Each document is read
//! on its own (no imports: both sides of the comparison see the same document). Environment:
//! - `ROUNDTRIP_ONLY=id,id`: restrict the run (manifest ids such as `corpus/FAO`).
//! - `ROUNDTRIP_MAX_MB`: skip documents over this size (default 100).
//! - `ROUNDTRIP_CLASSIFY_SECS`: per-classification limit for the before/after comparison (default 30);
//!   a document either side cannot classify in time is not compared.
//! - `ROUNDTRIP_REPORT_DIR`: where `roundtrip.tsv` and `roundtrip-summary.txt` are written (default
//!   `target/roundtrip`).
//!
//! Outcomes per document: `same` (all three syntaxes and the classification agree), `differ` (axiom sets or
//! classifications differ), `failed` (a write or a re-read failed, or panicked), `skipped` (source not read
//! completely, too big, unreadable). `corpus/roundtrip_known.txt` lists `id # reason` for understood
//! differences; they report as `known`. The test fails on any unlisted `differ` or `failed`, and on a listed
//! document that now round-trips.

mod common;

use std::collections::BTreeSet;
use std::io::Cursor;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::rc::Rc;
use std::time::{Duration, Instant};

use common::runner::known_failures;
use common::{corpus_dir, env_u64, format_of, read_manifest, resolve, selected};
use horned_owl::io::{ofn, owx, rdf, ParserConfiguration, RDFParserConfiguration};
use horned_owl::model::{AnnotatedComponent, RcAnnotatedComponent, RcStr};
use horned_owl::ontology::component_mapped::ComponentMappedOntology;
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

fn components(o: &Ontology) -> Components {
    o.iter().cloned().collect()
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
        let (before, after) = (components(o), components(&back));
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

/// Classification before and after, or a note why it was not compared.
fn classification_step(original: &Path, copy: &Path, secs: u64) -> Result<Option<String>, String> {
    let (a, b) = (classify(original, secs), classify(copy, secs));
    match (a, b) {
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

fn check_entry(
    id: &str,
    file: &Path,
    format: &str,
    tmp: &Path,
    secs: u64,
    row: &mut Row,
) -> String {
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
    let (mut worst, mut notes, mut owx_bytes) = ("same", Vec::new(), None);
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
        if f == Syntax::Owx {
            owx_bytes = bytes;
        }
    }
    let class_col = match owx_bytes {
        Some(bytes) => {
            let copy = tmp.join(format!("{}.owx", id.replace('/', "_")));
            std::fs::write(&copy, bytes).unwrap();
            let step = classification_step(file, &copy, secs);
            std::fs::remove_file(&copy).ok();
            match step {
                Ok(None) => "same".to_string(),
                Ok(Some(d)) => {
                    notes.push(d);
                    worst = "differ";
                    "differ".into()
                }
                Err(why) => {
                    notes.push(why);
                    "not compared".into()
                }
            }
        }
        None => "not compared".into(),
    };
    row.cols.push(class_col);
    row.note = notes.join(" | ").chars().take(400).collect();
    worst.into()
}

fn summarise(rows: &[Row], wall: f64) -> String {
    let n = |k: &str| rows.iter().filter(|r| r.outcome == k).count();
    let col = |i: usize, k: &str| {
        rows.iter()
            .filter(|r| r.cols.get(i).is_some_and(|c| c == k))
            .count()
    };
    format!(
        "roundtrip: {} documents: same {} | known {} | DIFFER {} | FAILED {} | skipped {} | unexpected-same {}\n\
         per syntax differing: ofn {}, owx {}, rdf {}; classification differing {}, compared {}\n\
         total wall-clock {wall:.0}s\n",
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
        col(3, "differ"),
        col(3, "same") + col(3, "differ"),
    )
}

#[test]
fn roundtrip_over_corpus() {
    if std::env::var("ROUNDTRIP_FULL").is_err() || !corpus_dir().join("data").exists() {
        eprintln!("skipping: set ROUNDTRIP_FULL=1 (and build corpus/data)");
        return;
    }
    let max_bytes = env_u64("ROUNDTRIP_MAX_MB", 100) << 20;
    let secs = env_u64("ROUNDTRIP_CLASSIFY_SECS", 30);
    let known = known_failures(&corpus_dir().join("roundtrip_known.txt"));
    let manifest = read_manifest();
    let dir = PathBuf::from(
        std::env::var("ROUNDTRIP_REPORT_DIR").unwrap_or_else(|_| "target/roundtrip".into()),
    );
    std::fs::create_dir_all(&dir).unwrap();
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
            check_entry(id, &file, format_of(path), &dir, secs, &mut row)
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
    let summary = summarise(&rows, started.elapsed().as_secs_f64());
    eprintln!("{summary}");
    let body: Vec<String> = rows.iter().map(Row::tsv).collect();
    std::fs::write(
        dir.join("roundtrip.tsv"),
        format!(
            "id\toutcome\tbytes\twall_s\tofn\towx\trdf\tclassification\tnote\n{}\n",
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

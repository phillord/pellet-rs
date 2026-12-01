//! The conformance runner shared by the corpus and W3C suites: runs a `Reasoner` over
//! manifest entries and compares with the expected result.
//!
//! Expected results by manifest `expected.kind`:
//! - `gold standard`: Pellet's TSV in `corpus/data/gold-standard/<id>.tsv` (made with `gold-standard/run.sh`);
//!   skipped while that file is missing. The whole classification must match.
//! - `subsumptions` (whelk fixtures), `entails`, `not_entails`: the conclusion's axioms are
//!   checked one by one (see `conclusion.rs`); skipped, with the reason, if it has axioms the
//!   reasoner cannot decide.
//! - `consistent`, `inconsistent`: the consistency verdict.
//! - `profile`: skipped (profile checking is not a reasoner task).
//!
//! An entry with a `skip` string is skipped with that reason.
#![allow(dead_code)]

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{mpsc, Arc};
use std::time::Duration;

use super::conclusion::{checks, Check};
use super::{corpus_data_dir, corpus_dir, format_of, load, load_with_imports, resolve};
use pellet::reasoner::{Classification, Ontology, Reasoner, Unsupported};
use pellet::syntax::is_incomplete_parse;
use serde_json::Value;

pub enum Verdict {
    Pass,
    Fail(Vec<String>),
    Skip(String),
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Status {
    Pass,
    Fail,
    KnownFail,
    UnexpectedPass,
    Skip,
}

pub struct Case {
    pub id: String,
    pub status: Status,
    pub detail: Vec<String>,
}

fn fail(msg: impl Into<String>) -> Verdict {
    Verdict::Fail(vec![msg.into()])
}

/// The verdict for a file that could not be loaded. An incomplete RDF parse is refused, not
/// answered: the case is declined (a skip), never counted as a pass or a reasoner failure.
fn load_failure(msg: String) -> Verdict {
    if is_incomplete_parse(&msg) {
        Verdict::Skip(format!("unsupported: {msg}"))
    } else {
        fail(msg)
    }
}

/// Corpus ontologies whose import closure cannot be loaded locally, with why. They are skipped
/// rather than loaded without their imports, because the gold standard sees the closure.
pub const IMPORT_GAPS: &[(&str, &str)] = &[
    (
        "corpus/FNS-H",
        "import closure: imported bioactives has IRI 'CHEBI_26195 ' (trailing space), rejected by horned-owl's strict IRI parser, accepted by OWL API",
    ),
    ("corpus/FDSAJFAHSJK", "known gap: dead imports (familyImport 404), no local closure"),
    ("corpus/HPIO", "known gap: dead import (obo/owl/relationship 404; the gold standard's 'malformed XML' was that HTML page), no local closure"),
    ("corpus/ISO-ANNOTATIONS", "known gap: dead import (ISO-15926-2 unavailable), no local closure"),
    ("corpus/NEUMORE", "known gap: dead imports, no local closure"),
    ("corpus/PVONTO", "known gap: dead imports, no local closure"),
    ("corpus/OCDM", "known gap: dead imports (13 unavailable), no local closure"),
];

/// Why the manifest or `IMPORT_GAPS` says to skip `entry`, if it does.
pub fn declared_skip(entry: &Value) -> Option<String> {
    if let Some(why) = entry["skip"].as_str() {
        return Some(why.into());
    }
    IMPORT_GAPS
        .iter()
        .find(|(id, _)| Some(*id) == entry["id"].as_str())
        .map(|(_, why)| (*why).into())
}

/// File names of the documents that declare imports (`corpus/imports.lock.tsv`, column
/// `first_seen_in`); these are loaded with their closure.
fn importing_documents() -> Vec<String> {
    let text = std::fs::read_to_string(corpus_dir().join("imports.lock.tsv")).unwrap_or_default();
    text.lines()
        .skip(1)
        .filter_map(|l| l.split('\t').nth(6).map(str::to_string))
        .collect()
}

/// Load a manifest file with its import closure if the document declares imports.
pub fn load_entry_file(
    manifest: &Value,
    entry: &Value,
    path: &str,
    format: &str,
) -> Result<Ontology, String> {
    let file = resolve(manifest, entry["root"].as_str().unwrap(), path);
    let imports = file
        .file_name()
        .and_then(|n| n.to_str())
        .is_some_and(|n| importing_documents().iter().any(|d| d == n));
    if imports {
        load_with_imports(&file)
    } else {
        load(&file, format)
    }
    .map_err(|e| format!("{path}: {e}"))
}

/// The gold standard's Pellet result for corpus ontology `id`, if its TSV exists.
pub fn gold_standard_result(id: &str) -> Result<Option<Classification>, String> {
    let path: PathBuf = corpus_data_dir()
        .join("gold-standard")
        .join(format!("{id}.tsv"));
    match std::fs::read_to_string(&path) {
        Ok(t) => Classification::from_tsv(&t)
            .map(Some)
            .map_err(|e| format!("{}: {e}", path.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("{}: {e}", path.display())),
    }
}

/// Cases that legitimately need longer than the default limit: `(id, seconds, reason)`.
/// Sized for a release build. FTC is over 15 minutes in a debug build (TASK-89).
pub const SLOW_CASES: &[(&str, u64, &str)] = &[
    (
        "corpus/FTC",
        900,
        "836,341 subsumptions; far too slow for a debug build (TASK-89)",
    ),
    (
        "whelk/go-extract",
        120,
        "classifying it takes about 30 s in a release build (TASK-161), over a minute in a debug build",
    ),
];

pub struct Runner {
    pub manifest: Arc<Value>,
    pub reasoner: Box<dyn Reasoner + Send>,
}

impl Runner {
    fn load_file(&self, entry: &Value, path: &str, format: &str) -> Result<Ontology, String> {
        load_entry_file(&self.manifest, entry, path, format)
    }
    /// The checks of the conclusion file under `key`, or the reason it cannot be checked.
    fn conclusion(&self, entry: &Value, key: &str) -> Result<Result<Vec<Check>, String>, String> {
        let p = entry["expected"][key].as_str().unwrap();
        Ok(checks(&self.load_file(entry, p, format_of(p))?))
    }

    pub fn run_entry(&mut self, e: &Value) -> Verdict {
        if let Some(why) = declared_skip(e) {
            return Verdict::Skip(why);
        }
        if e["needs_import"].as_bool() == Some(true) {
            return Verdict::Skip("needs import resolution".into());
        }
        if e["alternative_semantics"].as_bool() == Some(true) {
            return Verdict::Skip("alternative semantics test".into());
        }
        let kind = e["expected"]["kind"].as_str().unwrap();
        if kind == "profile" {
            return Verdict::Skip("profile identification".into());
        }
        let gold_standard = match kind {
            "gold-standard" => match gold_standard_result(e["id"].as_str().unwrap()) {
                Ok(Some(c)) => Some(c),
                Ok(None) => {
                    return Verdict::Skip(
                        "no gold standard result (run gold-standard/run.sh)".into(),
                    )
                }
                Err(m) => return fail(m),
            },
            _ => None,
        };
        let ont = match self.load_file(
            e,
            e["path"].as_str().unwrap(),
            e["format"].as_str().unwrap(),
        ) {
            Ok(o) => o,
            Err(m) => return load_failure(format!("load: {m}")),
        };
        match self.compare(e, kind, &ont, gold_standard) {
            Ok(v) => v,
            Err(m) => load_failure(m),
        }
    }

    fn entails(
        &mut self,
        premise: &Ontology,
        base: Option<&Classification>,
        check: &Check,
    ) -> Result<bool, Unsupported> {
        check.entailed(&mut *self.reasoner, premise, base)
    }

    fn compare(
        &mut self,
        e: &Value,
        kind: &str,
        premise: &Ontology,
        gold_standard: Option<Classification>,
    ) -> Result<Verdict, String> {
        let unsupported = |u: Unsupported| Ok(Verdict::Skip(format!("unsupported: {}", u.0)));
        let verdict = |problems: Vec<String>| match problems.is_empty() {
            true => Verdict::Pass,
            false => Verdict::Fail(problems),
        };
        Ok(match kind {
            "gold-standard" => match self.reasoner.classify(premise) {
                Ok(got) => verdict(got.diff(&gold_standard.unwrap(), 10)),
                Err(u) => return unsupported(u),
            },
            "consistent" | "inconsistent" => {
                let want = kind == "consistent";
                match self.reasoner.is_consistent(premise) {
                    Ok(got) if got == want => Verdict::Pass,
                    Ok(got) => fail(format!("consistent: got {got}, expected {want}")),
                    Err(u) => return unsupported(u),
                }
            }
            "subsumptions" | "entails" | "not_entails" => {
                let (pos, neg) = match kind {
                    "subsumptions" => ("entailed", "not_entailed"),
                    "entails" => ("conclusion", ""),
                    _ => ("", "non_conclusion"),
                };
                // The classification serves the named-class checks; a reasoner that cannot
                // classify the premise answers each check by its own queries.
                let got = self.reasoner.classify(premise).ok();
                let got = got.as_ref();
                let mut problems = Vec::new();
                if !pos.is_empty() {
                    let cs = match self.conclusion(e, pos)? {
                        Ok(cs) => cs,
                        Err(why) => return Ok(Verdict::Skip(why)),
                    };
                    for c in &cs {
                        match self.entails(premise, got, c) {
                            Ok(true) => {}
                            Ok(false) => problems.push(format!("{}: not entailed", c.describe())),
                            Err(u) => return unsupported(u),
                        }
                    }
                }
                if e["expected"][neg].is_string() {
                    let cs = match self.conclusion(e, neg)? {
                        Ok(cs) => cs,
                        Err(why) => return Ok(Verdict::Skip(why)),
                    };
                    if cs.is_empty() {
                        // No logical content: entailed by everything, so not a non-conclusion.
                        problems.push("conclusion has no logical axioms: entailed".into());
                    }
                    let mut entailed = Vec::new();
                    for c in &cs {
                        match self.entails(premise, got, c) {
                            Ok(true) => entailed.push(format!("{}: entailed", c.describe())),
                            Ok(false) => {}
                            Err(u) => return unsupported(u),
                        }
                    }
                    // WG non-conclusions need only one axiom to fail; whelk's "invalid" set, all.
                    let one_failed = kind == "not_entails" && entailed.len() < cs.len();
                    if !one_failed {
                        problems.extend(entailed);
                    }
                }
                verdict(problems)
            }
            k => return Err(format!("unknown expected kind {k}")),
        })
    }
}

/// Known failures: `id` per line, then an optional `# why`; `#` lines are comments.
pub fn known_failures(path: &Path) -> BTreeMap<String, String> {
    let text = std::fs::read_to_string(path).unwrap_or_default();
    text.lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .map(|l| match l.split_once('#') {
            Some((id, why)) => (id.trim().to_string(), why.trim().to_string()),
            None => (l.trim().to_string(), String::new()),
        })
        .collect()
}

/// A fresh reasoner per case, so that a case abandoned at its time limit cannot affect the next.
pub type MakeReasoner<'a> = &'a dyn Fn() -> Box<dyn Reasoner + Send>;

/// Run one entry on its own thread. Rust cannot kill a thread, so a case that overruns
/// `limit` is reported as a failure and its reasoner's interrupt is triggered (when it has
/// one), so the thread stops at its next check instead of running on through the other cases.
fn run_limited(
    manifest: &Arc<Value>,
    make: MakeReasoner,
    entry: &Value,
    limit: Duration,
) -> Verdict {
    let (tx, rx) = mpsc::channel();
    let mut runner = Runner {
        manifest: Arc::clone(manifest),
        reasoner: make(),
    };
    let entry = entry.clone();
    let interrupt = runner.reasoner.interrupt_handle();
    let spawned = std::thread::Builder::new().spawn(move || {
        let _ = tx.send(runner.run_entry(&entry));
    });
    if let Err(e) = spawned {
        return fail(format!("cannot spawn case thread: {e}"));
    }
    match rx.recv_timeout(limit) {
        Ok(v) => v,
        Err(mpsc::RecvTimeoutError::Timeout) => {
            if let Some(i) = interrupt {
                i.cancel();
            }
            fail(format!("timeout after {limit:?}"))
        }
        Err(mpsc::RecvTimeoutError::Disconnected) => fail("reasoner panicked"),
    }
}

/// Per-case time limits: `default`, with `overrides` (`(id, seconds, reason)`) for cases
/// known to be slow. An override replaces the limit outright, so it is a deliberate
/// statement about that one case, not a way to loosen everything.
pub struct CaseLimits<'a> {
    pub default: Duration,
    pub overrides: &'a [(&'a str, u64, &'a str)],
}

impl CaseLimits<'_> {
    pub fn for_case(&self, id: &str) -> Duration {
        self.overrides
            .iter()
            .find(|(i, _, _)| *i == id)
            .map_or(self.default, |(_, secs, _)| Duration::from_secs(*secs))
    }
}

/// Run every entry, each within `limit`, and classify the outcome against `known`.
pub fn run_all(
    manifest: &Arc<Value>,
    entries: &[Value],
    known: &BTreeMap<String, String>,
    make: MakeReasoner,
    limit: Duration,
) -> Vec<Case> {
    let limits = CaseLimits {
        default: limit,
        overrides: &[],
    };
    run_all_limited(manifest, entries, known, make, &limits)
}

/// As [`run_all`], with a limit per case.
pub fn run_all_limited(
    manifest: &Arc<Value>,
    entries: &[Value],
    known: &BTreeMap<String, String>,
    make: MakeReasoner,
    limits: &CaseLimits,
) -> Vec<Case> {
    entries
        .iter()
        .map(|e| {
            let id = e["id"].as_str().unwrap().to_string();
            let (status, detail) = match (
                run_limited(manifest, make, e, limits.for_case(&id)),
                known.contains_key(&id),
            ) {
                (Verdict::Pass, false) => (Status::Pass, vec![]),
                (Verdict::Pass, true) => (Status::UnexpectedPass, vec![]),
                (Verdict::Fail(d), false) => (Status::Fail, d),
                (Verdict::Fail(d), true) => (Status::KnownFail, d),
                (Verdict::Skip(r), _) => (Status::Skip, vec![r]),
            };
            Case { id, status, detail }
        })
        .collect()
}

pub fn count(cases: &[Case], s: Status) -> usize {
    cases.iter().filter(|c| c.status == s).count()
}

/// Regressions: failures nobody listed, and listed failures that now pass.
pub fn regressions(cases: &[Case]) -> Vec<&Case> {
    cases
        .iter()
        .filter(|c| matches!(c.status, Status::Fail | Status::UnexpectedPass))
        .collect()
}

pub fn report(name: &str, cases: &[Case]) {
    for c in cases.iter().filter(|c| c.status != Status::Pass) {
        let first = c.detail.first().map(String::as_str).unwrap_or("");
        eprintln!("{:?}\t{}\t{first}", c.status, c.id);
    }
    eprintln!(
        "conformance [{name}]: {} cases: {} pass, {} fail, {} known fail, {} unexpected pass, {} skip",
        cases.len(),
        count(cases, Status::Pass),
        count(cases, Status::Fail),
        count(cases, Status::KnownFail),
        count(cases, Status::UnexpectedPass),
        count(cases, Status::Skip),
    );
}

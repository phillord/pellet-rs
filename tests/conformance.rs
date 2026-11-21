//! Conformance runner: runs a `Reasoner` over every entry of `corpus/manifest.json`
//! and compares with the expected result.
//!
//! Expected results by manifest `expected.kind`:
//! - `oracle`: Pellet's TSV in `corpus/data/oracle/<id>.tsv` (made with `oracle/run.sh`);
//!   skipped while that file is missing. The whole classification must match.
//! - `subsumptions` (whelk fixtures), `entails`, `not_entails`: checked on named-class
//!   subsumptions only; skipped if the conclusion has other axioms.
//! - `consistent`, `inconsistent`: the consistency verdict.
//! - `profile`: skipped (profile checking is not a reasoner task).
//!
//! `corpus/known_failures.txt` lists ids expected to fail (`id`, then optional `# why`).
//! A listed id that fails is a known failure; one that passes is flagged so the line is
//! removed. Run `cargo test --test conformance -- --nocapture` for the full report.

mod common;

use std::collections::BTreeMap;
use std::path::PathBuf;

use common::{corpus_dir, format_of, load, read_manifest, resolve};
use horned_owl::model::{ClassExpression, Component};
use pellet::reasoner::{Classification, NullReasoner, Ontology, Reasoner};
use serde_json::Value;

enum Verdict {
    Pass,
    Fail(Vec<String>),
    Skip(String),
}

#[derive(Debug, PartialEq)]
enum Status {
    Pass,
    Fail,
    KnownFail,
    UnexpectedPass,
    Skip,
}

struct Case {
    id: String,
    status: Status,
    detail: Vec<String>,
}

type Pairs = Vec<(String, String)>;

fn fail(msg: impl Into<String>) -> Verdict {
    Verdict::Fail(vec![msg.into()])
}

fn class_name(ce: &ClassExpression<horned_owl::model::RcStr>) -> Option<String> {
    match ce {
        ClassExpression::Class(c) => Some(c.0.to_string()),
        _ => None,
    }
}

/// The named-class subsumptions an ontology asserts, or `None` if it asserts anything else.
fn subsumptions(o: &Ontology) -> Option<Pairs> {
    let mut out = Vec::new();
    for ac in o.iter() {
        match &ac.component {
            Component::SubClassOf(s) => out.push((class_name(&s.sub)?, class_name(&s.sup)?)),
            Component::EquivalentClasses(e) => {
                let names: Option<Vec<_>> = e.0.iter().map(class_name).collect();
                let names = names?;
                for a in &names {
                    out.extend(
                        names
                            .iter()
                            .filter(|b| *b != a)
                            .map(|b| (a.clone(), b.clone())),
                    );
                }
            }
            // Declarations carry no content; skip them.
            Component::DeclareClass(_)
            | Component::DeclareObjectProperty(_)
            | Component::DeclareDataProperty(_)
            | Component::DeclareAnnotationProperty(_)
            | Component::DeclareNamedIndividual(_)
            | Component::DeclareDatatype(_)
            | Component::OntologyID(_) => {}
            _ => return None,
        }
    }
    Some(out)
}

struct Runner<'a> {
    manifest: Value,
    reasoner: &'a mut dyn Reasoner,
}

impl Runner<'_> {
    fn load_file(&self, entry: &Value, path: &str, format: &str) -> Result<Ontology, String> {
        let file = resolve(&self.manifest, entry["root"].as_str().unwrap(), path);
        load(&file, format).map_err(|e| format!("{path}: {e}"))
    }

    fn named_subsumptions(&self, entry: &Value, key: &str) -> Result<Option<Pairs>, String> {
        let p = entry["expected"][key].as_str().unwrap();
        Ok(subsumptions(&self.load_file(entry, p, format_of(p))?))
    }

    fn run_entry(&mut self, e: &Value) -> Verdict {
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
        let oracle = match kind {
            "oracle" => match self.oracle(e["id"].as_str().unwrap()) {
                Ok(Some(c)) => Some(c),
                Ok(None) => return Verdict::Skip("no oracle result (run oracle/run.sh)".into()),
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
            Err(m) => return fail(format!("load: {m}")),
        };
        let got = match self.reasoner.classify(&ont) {
            Ok(c) => c,
            Err(u) => return Verdict::Skip(format!("unsupported: {}", u.0)),
        };
        match self.compare(e, kind, &got, oracle) {
            Ok(v) => v,
            Err(m) => fail(m),
        }
    }

    fn compare(
        &self,
        e: &Value,
        kind: &str,
        got: &Classification,
        oracle: Option<Classification>,
    ) -> Result<Verdict, String> {
        let check = |pairs: &Pairs| -> Vec<bool> {
            pairs
                .iter()
                .map(|(a, b)| got.entails_subclass(a, b))
                .collect()
        };
        let describe = |pairs: &Pairs, want: bool| -> Vec<String> {
            pairs
                .iter()
                .zip(check(pairs))
                .filter(|(_, ent)| *ent != want)
                .map(|((a, b), _)| {
                    format!(
                        "{a} SubClassOf {b}: {}entailed",
                        if want { "not " } else { "" }
                    )
                })
                .collect()
        };
        let verdict = |problems: Vec<String>| match problems.is_empty() {
            true => Verdict::Pass,
            false => Verdict::Fail(problems),
        };
        Ok(match kind {
            "oracle" => verdict(got.diff(&oracle.unwrap(), 10)),
            "consistent" | "inconsistent" => {
                let want = kind == "consistent";
                verdict(match got.consistent == want {
                    true => vec![],
                    false => vec![format!(
                        "consistent: got {}, expected {want}",
                        got.consistent
                    )],
                })
            }
            "subsumptions" | "entails" | "not_entails" => {
                let (pos, neg) = match kind {
                    "subsumptions" => ("entailed", "not_entailed"),
                    "entails" => ("conclusion", ""),
                    _ => ("", "non_conclusion"),
                };
                let mut problems = Vec::new();
                if !pos.is_empty() {
                    let Some(p) = self.named_subsumptions(e, pos)? else {
                        return Ok(Verdict::Skip("conclusion is not named subsumptions".into()));
                    };
                    problems.extend(describe(&p, true));
                }
                if e["expected"][neg].is_string() {
                    let Some(n) = self.named_subsumptions(e, neg)? else {
                        return Ok(Verdict::Skip(
                            "non-conclusion is not named subsumptions".into(),
                        ));
                    };
                    // WG non-conclusions need only one axiom to fail; whelk's "invalid" set, all.
                    let entailed = describe(&n, false);
                    let one_failed = kind == "not_entails" && entailed.len() < n.len();
                    if !one_failed {
                        problems.extend(entailed);
                    }
                }
                verdict(problems)
            }
            k => return Err(format!("unknown expected kind {k}")),
        })
    }

    fn oracle(&self, id: &str) -> Result<Option<Classification>, String> {
        let path: PathBuf = corpus_dir().join("data/oracle").join(format!("{id}.tsv"));
        match std::fs::read_to_string(&path) {
            Ok(t) => Classification::from_tsv(&t)
                .map(Some)
                .map_err(|e| format!("{}: {e}", path.display())),
            Err(_) => Ok(None),
        }
    }
}

fn known_failures() -> BTreeMap<String, String> {
    let text = std::fs::read_to_string(corpus_dir().join("known_failures.txt")).unwrap_or_default();
    text.lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .map(|l| match l.split_once('#') {
            Some((id, why)) => (id.trim().to_string(), why.trim().to_string()),
            None => (l.trim().to_string(), String::new()),
        })
        .collect()
}

fn run_all(reasoner: &mut dyn Reasoner) -> Vec<Case> {
    let known = known_failures();
    let manifest = read_manifest();
    let entries = manifest["entries"].as_array().unwrap().clone();
    let mut runner = Runner { manifest, reasoner };
    entries
        .iter()
        .map(|e| {
            let id = e["id"].as_str().unwrap().to_string();
            let (status, detail) = match (runner.run_entry(e), known.contains_key(&id)) {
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

fn report(name: &str, cases: &[Case]) {
    let count = |s: Status| cases.iter().filter(|c| c.status == s).count();
    for c in cases.iter().filter(|c| c.status != Status::Pass) {
        let first = c.detail.first().map(String::as_str).unwrap_or("");
        eprintln!("{:?}\t{}\t{first}", c.status, c.id);
    }
    eprintln!(
        "conformance [{name}]: {} cases: {} pass, {} fail, {} known fail, {} unexpected pass, {} skip",
        cases.len(),
        count(Status::Pass),
        count(Status::Fail),
        count(Status::KnownFail),
        count(Status::UnexpectedPass),
        count(Status::Skip),
    );
}

#[test]
fn runs_end_to_end_with_null_reasoner() {
    if !corpus_dir().join("data").exists() {
        eprintln!("skipping: corpus/data missing; run corpus/build_manifest.py");
        return;
    }
    let mut r = NullReasoner;
    let cases = run_all(&mut r);
    report(r.name(), &cases);
    let total = read_manifest()["entries"].as_array().unwrap().len();
    assert_eq!(cases.len(), total, "every manifest entry gets a verdict");
    // Load failures are harness errors, not reasoner failures.
    let bad: Vec<_> = cases
        .iter()
        .filter(|c| c.status == Status::Fail && c.detail.iter().any(|d| d.starts_with("load:")))
        .map(|c| c.id.as_str())
        .collect();
    assert!(bad.is_empty(), "harness load errors: {bad:?}");
}

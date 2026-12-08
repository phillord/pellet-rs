//! Stage 1 gate: the W3C OWL 2 conformance suite (TASK-75).
//!
//! The test cases come from `conformance/data/export/manifest.tsv`, made by
//! `conformance/fetch.sh` and `conformance/export.sh` (see `conformance/README.md`; the data is
//! gitignored). Expected results are the ones the test metadata carries: the kind of each test
//! (consistency, inconsistency, entailment, non-entailment). Only DIRECT-semantics tests are
//! exported. In scope are Approved and Proposed tests whose ontologies are in the OWL 2 DL
//! profile; everything else is skipped, and reported as skipped, never as passed.
//!
//! Cases run in two groups, the EL profile first (the stage 1 gate for the EL milestone), then
//! the rest of DL. Each case gets `W3C_TIMEOUT_SECS` (default 10) and a fresh reasoner.
//!
//! Regression semantics: a case that fails and is not in
//! `conformance/pellet_rs_known_failures.txt` fails the test, and so does a listed case that
//! now passes (remove its line). `W3C_BLESS=1` rewrites that file from the current results,
//! keeping existing reasons; do it only after judging each new failure.
//! Run `cargo test --test w3c -- --nocapture` for the report; `W3C_ONLY=id,id` runs just those cases.

mod common;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Duration;

use common::runner::{
    known_failures, regressions, report, run_all_limited, Case, CaseLimits, Status,
};
use common::{conformance_data_dir, corpus_dir, env_u64, selected, skip_corpus_test};
use pellet::reasoner::GoldStandardAdapter;
use serde_json::{json, Value};

fn export_dir() -> PathBuf {
    conformance_data_dir().join("export")
}

fn known_path() -> PathBuf {
    corpus_dir().join("../conformance/pellet_rs_known_failures.txt")
}

fn has_profile(e: &Value, profile: &str) -> bool {
    e["profiles"]
        .as_array()
        .unwrap()
        .iter()
        .any(|p| p == profile)
}

/// Why a test is out of scope, if it is.
fn out_of_scope(id: &str, status: &str, export: &str, profiles: &[&str]) -> Option<String> {
    // `W3C_ONLY=id,id` runs just those cases (a look at one; the others are skipped).
    if !selected("W3C_ONLY", id) {
        return Some("not in W3C_ONLY".into());
    }
    // `W3C_ALSO_STATUS=null,EXTRACREDIT` runs those statuses too, for a look (they are not
    // part of the gate; blessing from such a run would list their failures).
    let also = std::env::var("W3C_ALSO_STATUS").unwrap_or_default();
    if !matches!(status, "APPROVED" | "PROPOSED") && !also.split(',').any(|s| s == status) {
        return Some(format!("status {status}"));
    }
    if !profiles.contains(&"DL") {
        return Some("not in the OWL 2 DL profile".into());
    }
    (export != "ok" && !export.starts_with("recovered:"))
        .then(|| format!("test export failed: {export}"))
}

/// One manifest entry in the shape the shared runner reads.
fn entry(row: &[&str]) -> Value {
    let [id, kind, status, profiles, dir, _concl, export] = row else {
        panic!("bad manifest row {row:?}");
    };
    let profiles: Vec<&str> = profiles.split(',').collect();
    let (kind, conclusion) = match *kind {
        "consistency" => ("consistent", None),
        "inconsistency" => ("inconsistent", None),
        "entailment" => ("entails", Some("conclusion")),
        "non-entailment" => ("not_entails", Some("non_conclusion")),
        k => panic!("unknown test kind {k}"),
    };
    let mut expected = json!({ "kind": kind });
    if let Some(key) = conclusion {
        expected[key] = json!(format!("{dir}/conclusion.ofn"));
    }
    json!({
        "id": id,
        "root": "w3c",
        "path": format!("{dir}/premise.ofn"),
        "format": "ofn",
        "status": status,
        "profiles": profiles,
        "expected": expected,
        "skip": out_of_scope(id, status, export, &profiles),
    })
}

/// The manifest and its entries, EL-profile tests first.
fn read_entries(tsv: &Path) -> (Arc<Value>, Vec<Value>) {
    let text = std::fs::read_to_string(tsv).unwrap();
    let mut entries: Vec<Value> = text
        .lines()
        .skip(1)
        .map(|l| entry(&l.split('\t').collect::<Vec<_>>()))
        .collect();
    entries.sort_by_key(|e| (!has_profile(e, "EL"), e["id"].as_str().unwrap().to_string()));
    let manifest = json!({ "roots": { "w3c": { "default": export_dir() } } });
    (Arc::new(manifest), entries)
}

/// W3C cases that need longer than the default limit: `(id, seconds, reason)`.
const SLOW_CASES: &[(&str, u64, &str)] = &[(
    "WebOnt-description-logic-661",
    if cfg!(debug_assertions) { 600 } else { 120 },
    "one individual with 23 large class assertions, 110 classes: about 10 s to classify in release, about 200 s in debug, more on a loaded machine (Pellet takes 2 minutes on it)",
)];

fn time_limit() -> Duration {
    Duration::from_secs(env_u64("W3C_TIMEOUT_SECS", 10))
}

fn bless(path: &Path, known: &BTreeMap<String, String>, groups: &[&[Case]]) {
    let mut lines: Vec<String> = groups
        .iter()
        .flat_map(|g| g.iter())
        .filter(|c| matches!(c.status, Status::Fail | Status::KnownFail))
        .map(|c| match known.get(&c.id).filter(|w| !w.is_empty()) {
            Some(why) => format!("{} # {why}", c.id),
            None => format!("{} # {}", c.id, c.detail.first().map_or("", String::as_str)),
        })
        .collect();
    lines.sort();
    let header = "# pellet-rs W3C cases expected to fail: `id # reason`.\n\
                  # Written by `W3C_BLESS=1 cargo test --test w3c`; see tests/w3c.rs.\n";
    std::fs::write(path, header.to_string() + &lines.join("\n") + "\n").unwrap();
}

fn assert_no_regressions(group: &str, cases: &[Case]) {
    let bad: Vec<String> = regressions(cases)
        .iter()
        .map(|c| format!("{:?} {}", c.status, c.id))
        .collect();
    assert!(
        bad.is_empty(),
        "{group}: {} regressions (fixed cases: remove from the known failures):\n{}",
        bad.len(),
        bad.join("\n")
    );
}

#[test]
fn w3c_gate_el_then_dl() {
    if skip_corpus_test() {
        return;
    }
    let tsv = export_dir().join("manifest.tsv");
    assert!(
        tsv.exists(),
        "conformance data missing at {}: run conformance/fetch.sh and export.sh in the main worktree",
        tsv.display()
    );
    let (manifest, entries) = read_entries(&tsv);
    let known = known_failures(&known_path());
    let limit = time_limit();
    let (el, dl): (Vec<Value>, Vec<Value>) =
        entries.into_iter().partition(|e| has_profile(e, "EL"));
    let make = || -> Box<dyn pellet::reasoner::Reasoner + Send> {
        Box::new(GoldStandardAdapter::default())
    };

    let blessing = std::env::var("W3C_BLESS").is_ok();
    let limits = CaseLimits {
        default: limit,
        overrides: SLOW_CASES,
    };
    let el_cases = run_all_limited(&manifest, &el, &known, &make, &limits);
    report("w3c EL (pellet-rs)", &el_cases);
    if !blessing {
        assert_no_regressions("EL profile", &el_cases);
    }
    let dl_cases = run_all_limited(&manifest, &dl, &known, &make, &limits);
    report("w3c other DL (pellet-rs)", &dl_cases);
    if blessing {
        bless(&known_path(), &known, &[&el_cases, &dl_cases]);
        return;
    }
    assert_no_regressions("DL profile", &dl_cases);
}

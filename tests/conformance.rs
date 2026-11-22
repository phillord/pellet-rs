//! Conformance runner over `corpus/manifest.json` (see `common/runner.rs` for the
//! expected-result kinds). `corpus/known_failures.txt` lists ids expected to fail
//! (`id`, then optional `# why`). A listed id that fails is a known failure; one that
//! passes is flagged so the line is removed. Run
//! `cargo test --test conformance -- --nocapture` for the full report.
//! The W3C suite gate is `tests/w3c.rs`.

mod common;

use std::sync::{mpsc, Arc};
use std::time::{Duration, Instant};

use common::runner::{known_failures, regressions, report, run_all, Status};
use common::{corpus_dir, load, read_manifest, resolve};
use pellet::reasoner::{NullReasoner, PelletReasoner, Reasoner};

#[test]
fn runs_end_to_end_with_null_reasoner() {
    if !corpus_dir().join("data").exists() {
        eprintln!("skipping: corpus/data missing; run corpus/build_manifest.py");
        return;
    }
    let manifest = read_manifest();
    let entries = manifest["entries"].as_array().unwrap().clone();
    let known = known_failures(&corpus_dir().join("known_failures.txt"));
    let cases = run_all(
        &Arc::new(manifest),
        &entries,
        &known,
        &|| Box::new(NullReasoner),
        Duration::from_secs(60),
    );
    report("null", &cases);
    let total = entries.len();
    assert_eq!(cases.len(), total, "every manifest entry gets a verdict");
    // Load failures are harness errors, not reasoner failures.
    let bad: Vec<_> = cases
        .iter()
        .filter(|c| c.status == Status::Fail && c.detail.iter().any(|d| d.starts_with("load:")))
        .map(|c| c.id.as_str())
        .collect();
    assert!(bad.is_empty(), "harness load errors: {bad:?}");
}

/// The real reasoner over the corpus. Non-EL ontologies are skipped as unsupported; a case
/// that fails and is not in `known_failures.txt`, or a listed one that passes, fails the test.
#[test]
fn pellet_rs_over_the_el_corpus() {
    if !corpus_dir().join("data").exists() {
        eprintln!("skipping: corpus/data missing; run corpus/build_manifest.py");
        return;
    }
    let manifest = read_manifest();
    let entries = manifest["entries"].as_array().unwrap().clone();
    let known = known_failures(&corpus_dir().join("known_failures.txt"));
    let cases = run_all(
        &Arc::new(manifest),
        &entries,
        &known,
        &|| Box::new(PelletReasoner),
        Duration::from_secs(60),
    );
    report("pellet-rs", &cases);
    let bad: Vec<String> = regressions(&cases)
        .iter()
        .map(|c| format!("{:?} {} {:?}", c.status, c.id, c.detail.first()))
        .collect();
    assert!(
        bad.is_empty(),
        "{} regressions:\n{}",
        bad.len(),
        bad.join("\n")
    );
}

/// Opt-in (`CORPUS_FULL=1`, the data is big): classify every BioPortal ontology, one at a
/// time with `CORPUS_TIMEOUT_SECS` (default 60) each, and report how many were classified,
/// declined as unsupported, or failed. No oracle results are needed, so this only checks that
/// the reasoner terminates without panicking; the comparison with Pellet is the oracle case
/// of `pellet_rs_over_the_el_corpus`, which runs once `oracle/run.sh` has made the results.
#[test]
fn pellet_rs_terminates_on_the_bioportal_corpus() {
    if std::env::var("CORPUS_FULL").is_err() || !corpus_dir().join("data").exists() {
        eprintln!("skipping: set CORPUS_FULL=1 (and build corpus/data)");
        return;
    }
    let limit = Duration::from_secs(
        std::env::var("CORPUS_TIMEOUT_SECS")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(60),
    );
    let manifest = read_manifest();
    let (mut done, mut declined, mut bad) = (0, 0, Vec::new());
    for e in manifest["entries"].as_array().unwrap() {
        let id = e["id"].as_str().unwrap().to_string();
        if !id.starts_with("corpus/") {
            continue;
        }
        let path = resolve(
            &manifest,
            e["root"].as_str().unwrap(),
            e["path"].as_str().unwrap(),
        );
        let format = e["format"].as_str().unwrap().to_string();
        let (tx, rx) = mpsc::channel();
        let start = Instant::now();
        let spawned = std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn(move || {
                let result = load(&path, &format)
                    .map_err(|m| format!("load: {m}"))
                    .map(|o| PelletReasoner.classify(&o));
                let _ = tx.send(result);
            });
        assert!(spawned.is_ok(), "cannot spawn thread");
        let outcome = match rx.recv_timeout(limit) {
            Ok(Ok(Ok(c))) => {
                done += 1;
                format!(
                    "classified, {} subsumptions, {} unsat",
                    c.subs.len(),
                    c.unsat.len()
                )
            }
            Ok(Ok(Err(u))) => {
                declined += 1;
                format!("unsupported: {}", u.0)
            }
            Ok(Err(m)) => {
                bad.push(id.clone());
                m
            }
            Err(e) => {
                bad.push(id.clone());
                format!("{e}")
            }
        };
        eprintln!("{id}\t{:.1}s\t{outcome}", start.elapsed().as_secs_f64());
    }
    eprintln!(
        "bioportal: {done} classified, {declined} unsupported, {} failed",
        bad.len()
    );
    assert!(bad.is_empty(), "failed: {bad:?}");
}

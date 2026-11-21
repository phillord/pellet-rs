//! Conformance runner over `corpus/manifest.json` (see `common/runner.rs` for the
//! expected-result kinds). `corpus/known_failures.txt` lists ids expected to fail
//! (`id`, then optional `# why`). A listed id that fails is a known failure; one that
//! passes is flagged so the line is removed. Run
//! `cargo test --test conformance -- --nocapture` for the full report.
//! The W3C suite gate is `tests/w3c.rs`.

mod common;

use std::sync::Arc;
use std::time::Duration;

use common::runner::{known_failures, report, run_all, Status};
use common::{corpus_dir, read_manifest};
use pellet::reasoner::NullReasoner;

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

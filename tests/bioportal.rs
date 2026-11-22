//! Stage 2: pellet-rs against the Pellet oracle over every BioPortal ontology in the corpus,
//! with a time limit and a size cap (TASK-76).
//!
//! Opt-in: `BIOPORTAL_FULL=1 cargo test --release --test bioportal -- --nocapture`. Each ontology
//! runs in its own child process (this test binary re-run with `BIOPORTAL_CHILD=<id>`), so a
//! case over its limit is really killed, its peak memory is measured, and a crash or abort in
//! one ontology cannot take the run down. The parent classifies each outcome:
//!
//! - `agree`: consistency and the whole classification equal the oracle's.
//! - `disagree`: they differ (a finding, never loosened; `corpus/known_failures.txt` lists the
//!   understood ones, which report as `known`).
//! - `timeout`: over the limit; not a failure, reported separately.
//! - `declined`: the EL gate says the ontology is not EL (pellet-rs does not answer).
//! - `skipped`: not attempted: over the size cap, no oracle result, dead imports, manifest skip.
//! - `failed`: load error, panic, or child killed (for example out of memory).
//!
//! Consistency is checked first and reported on its own (a consistency disagreement is also a
//! `disagree`). Configuration (environment):
//! - `BIOPORTAL_TIMEOUT_SECS`: per-ontology limit, default 60; `SLOW_CASES` in the runner overrides
//!   it for named ontologies (a stated exception, not a loosening of everything).
//! - `BIOPORTAL_MAX_MB`: size cap on the source file, in MB; default 0 (no cap).
//! - `BIOPORTAL_ONLY=id,id` restricts the run (ids as in the manifest, e.g. `corpus/FAO`).
//! - `BIOPORTAL_REPORT_DIR`: where `bioportal.tsv` (one row per ontology) and `bioportal-summary.txt`
//!   are written; default `target/bioportal`.
//!
//! The test fails on any `disagree` or `failed` not listed in `known_failures.txt`, and on a listed
//! one that now agrees. Timeouts, declines and skips never fail it.

mod common;

use std::collections::BTreeMap;
use std::io::Read;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use common::runner::{
    known_failures, load_entry_file, oracle_result, CaseLimits, IMPORT_GAPS, SLOW_CASES,
};
use common::{corpus_dir, read_manifest, resolve};
use pellet::reasoner::{PelletReasoner, Reasoner};
use serde_json::Value;

const CHILD_ENV: &str = "BIOPORTAL_CHILD";

fn env_u64(name: &str, default: u64) -> u64 {
    std::env::var(name)
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(default)
}

/// What the child found, from its `KEY\tvalue...` stdout lines.
#[derive(Default, Debug)]
struct ChildReport {
    verdict: String,
    load_secs: f64,
    classify_secs: f64,
    subs: usize,
    unsat: usize,
    consistency: String,
    detail: Vec<String>,
}

/// The child: load, classify, compare with the oracle, print the report lines.
#[test]
fn bioportal_child() {
    let Ok(id) = std::env::var(CHILD_ENV) else {
        return;
    };
    // Classification recurses; give it a big stack like the conformance runner does.
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || child(&id))
        .unwrap()
        .join()
        .unwrap();
}

fn child(id: &str) {
    let manifest = read_manifest();
    let entry = manifest["entries"]
        .as_array()
        .unwrap()
        .iter()
        .find(|e| e["id"] == id)
        .expect("id in manifest");
    let say = |k: &str, v: &str| println!("{k}\t{v}");
    // The test harness has just printed "test bioportal_child ... " without a newline.
    println!();
    let t = Instant::now();
    let ont = match load_entry_file(
        &manifest,
        entry,
        entry["path"].as_str().unwrap(),
        entry["format"].as_str().unwrap(),
    ) {
        Ok(o) => o,
        Err(m) => {
            say("VERDICT", "failed");
            say("DETAIL", &format!("load: {m}"));
            return;
        }
    };
    say("LOAD_SECS", &format!("{:.3}", t.elapsed().as_secs_f64()));
    let t = Instant::now();
    let got = match PelletReasoner.classify(&ont) {
        Ok(c) => c,
        Err(u) => {
            say(
                "CLASSIFY_SECS",
                &format!("{:.3}", t.elapsed().as_secs_f64()),
            );
            say("VERDICT", "declined");
            say("DETAIL", &u.0);
            return;
        }
    };
    say(
        "CLASSIFY_SECS",
        &format!("{:.3}", t.elapsed().as_secs_f64()),
    );
    say("SUBS", &got.subs.len().to_string());
    say("UNSAT", &got.unsat.len().to_string());
    let want = match oracle_result(id) {
        Ok(Some(w)) => w,
        Ok(None) => {
            say("VERDICT", "skipped");
            say("DETAIL", "no oracle result");
            return;
        }
        Err(m) => {
            say("VERDICT", "failed");
            say("DETAIL", &m);
            return;
        }
    };
    say(
        "CONSISTENCY",
        if got.consistent == want.consistent {
            "agree"
        } else {
            "disagree"
        },
    );
    let diff = got.diff(&want, 10);
    say(
        "VERDICT",
        if diff.is_empty() { "agree" } else { "disagree" },
    );
    for d in diff {
        say("DETAIL", &d);
    }
}

/// Parse the child's stdout.
fn parse(out: &str) -> ChildReport {
    let mut r = ChildReport::default();
    for line in out.lines() {
        let Some((k, v)) = line.split_once('\t') else {
            continue;
        };
        match k {
            "VERDICT" => r.verdict = v.into(),
            "LOAD_SECS" => r.load_secs = v.parse().unwrap_or(0.0),
            "CLASSIFY_SECS" => r.classify_secs = v.parse().unwrap_or(0.0),
            "SUBS" => r.subs = v.parse().unwrap_or(0),
            "UNSAT" => r.unsat = v.parse().unwrap_or(0),
            "CONSISTENCY" => r.consistency = v.into(),
            "DETAIL" => r.detail.push(v.into()),
            _ => {}
        }
    }
    r
}

/// Peak resident memory of a process so far, MB (`VmHWM` of `/proc/<pid>/status`).
fn peak_mb(pid: u32) -> Option<u64> {
    let s = std::fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    let kb = s.lines().find_map(|l| l.strip_prefix("VmHWM:"))?;
    Some(
        kb.trim()
            .trim_end_matches("kB")
            .trim()
            .parse::<u64>()
            .ok()?
            / 1024,
    )
}

/// Run the child for `id`, killing it at `limit`. Returns `None` on timeout, with the peak memory.
fn run_child(id: &str, limit: Duration) -> (Option<(ChildReport, String)>, u64) {
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args([
            "bioportal_child",
            "--exact",
            "--nocapture",
            "--test-threads=1",
        ])
        .env(CHILD_ENV, id)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn child");
    // Drain the pipes on threads so a chatty child cannot block.
    let mut out = child.stdout.take().unwrap();
    let mut err = child.stderr.take().unwrap();
    let out_t = std::thread::spawn(move || {
        let mut s = String::new();
        let _ = out.read_to_string(&mut s);
        s
    });
    let err_t = std::thread::spawn(move || {
        let mut s = String::new();
        let _ = err.read_to_string(&mut s);
        s
    });
    let start = Instant::now();
    let mut peak = 0;
    let status = loop {
        peak = peak.max(peak_mb(child.id()).unwrap_or(0));
        if let Some(st) = child.try_wait().unwrap() {
            break Some(st);
        }
        if start.elapsed() >= limit {
            let _ = child.kill();
            let _ = child.wait();
            break None;
        }
        std::thread::sleep(Duration::from_millis(50));
    };
    let (out, err) = (out_t.join().unwrap(), err_t.join().unwrap());
    match status {
        None => (None, peak),
        Some(st) => {
            let mut rep = parse(&out);
            if rep.verdict.is_empty() {
                // Panic, abort or SIGKILL (usually the memory cap) before a verdict.
                rep.verdict = "failed".into();
                let tail: Vec<&str> = err.lines().rev().take(3).collect();
                rep.detail.push(format!("child {st}: {}", tail.join(" / ")));
            }
            (Some((rep, err)), peak)
        }
    }
}

struct Row {
    id: String,
    outcome: String,
    bytes: u64,
    wall: f64,
    report: ChildReport,
    peak_mb: u64,
    note: String,
}

impl Row {
    fn tsv(&self) -> String {
        let r = &self.report;
        format!(
            "{}\t{}\t{}\t{:.1}\t{:.2}\t{:.2}\t{}\t{}\t{}\t{}\t{}",
            self.id,
            self.outcome,
            self.bytes,
            self.wall,
            r.load_secs,
            r.classify_secs,
            self.peak_mb,
            r.subs,
            r.unsat,
            if r.consistency.is_empty() {
                "-"
            } else {
                &r.consistency
            },
            self.note.replace('\t', " "),
        )
    }
}

fn skip_reason(entry: &Value, id: &str) -> Option<String> {
    if let Some(why) = entry["skip"].as_str() {
        return Some(why.into());
    }
    if let Some((_, why)) = IMPORT_GAPS.iter().find(|(i, _)| *i == id) {
        return Some((*why).into());
    }
    match oracle_result(id) {
        Ok(None) => Some("no oracle result".into()),
        _ => None,
    }
}

#[test]
fn pellet_rs_over_bioportal_with_time_limits() {
    if std::env::var("BIOPORTAL_FULL").is_err() || !corpus_dir().join("data").exists() {
        eprintln!("skipping: set BIOPORTAL_FULL=1 (and build corpus/data)");
        return;
    }
    let default = Duration::from_secs(env_u64("BIOPORTAL_TIMEOUT_SECS", 60));
    let max_bytes = env_u64("BIOPORTAL_MAX_MB", 0) << 20;
    let only = std::env::var("BIOPORTAL_ONLY").ok();
    let limits = CaseLimits {
        default,
        overrides: SLOW_CASES,
    };
    let known = known_failures(&corpus_dir().join("known_failures.txt"));
    let manifest = read_manifest();
    let started = Instant::now();
    let mut rows: Vec<Row> = Vec::new();
    for e in manifest["entries"].as_array().unwrap() {
        let id = e["id"].as_str().unwrap().to_string();
        if !id.starts_with("corpus/")
            || only
                .as_ref()
                .is_some_and(|o| !o.split(',').any(|i| i == id))
        {
            continue;
        }
        let file = resolve(
            &manifest,
            e["root"].as_str().unwrap(),
            e["path"].as_str().unwrap(),
        );
        let bytes = std::fs::metadata(&file).map(|m| m.len()).unwrap_or(0);
        let mut row = Row {
            id: id.clone(),
            outcome: String::new(),
            bytes,
            wall: 0.0,
            report: ChildReport::default(),
            peak_mb: 0,
            note: String::new(),
        };
        if let Some(why) = skip_reason(e, &id) {
            row.outcome = "skipped".into();
            row.note = why;
        } else if max_bytes > 0 && bytes > max_bytes {
            row.outcome = "skipped".into();
            row.note = format!(
                "over size cap ({} MB > {} MB)",
                bytes >> 20,
                max_bytes >> 20
            );
        } else {
            let limit = limits.for_case(&id);
            let t = Instant::now();
            let (res, peak) = run_child(&id, limit);
            row.wall = t.elapsed().as_secs_f64();
            row.peak_mb = peak;
            match res {
                None => {
                    row.outcome = "timeout".into();
                    row.note = format!("no result in {}s", limit.as_secs());
                }
                Some((rep, _)) => {
                    let listed = known.contains_key(&id);
                    row.outcome = match (rep.verdict.as_str(), listed) {
                        ("agree", false) => "agree",
                        ("agree", true) => "unexpected-agree",
                        ("disagree", false) => "disagree",
                        ("disagree", true) => "known",
                        ("declined", _) => "declined",
                        ("skipped", _) => "skipped",
                        (_, false) => "failed",
                        (_, true) => "known",
                    }
                    .into();
                    row.note = rep
                        .detail
                        .iter()
                        .take(3)
                        .cloned()
                        .collect::<Vec<_>>()
                        .join(" | ");
                    row.report = rep;
                }
            }
        }
        eprintln!("{}", row.tsv());
        rows.push(row);
    }
    let summary = summarise(&rows, started.elapsed().as_secs_f64(), default, max_bytes);
    eprintln!("{summary}");
    let dir = PathBuf::from(
        std::env::var("BIOPORTAL_REPORT_DIR").unwrap_or_else(|_| "target/bioportal".into()),
    );
    std::fs::create_dir_all(&dir).unwrap();
    let header =
        "id\toutcome\tbytes\twall_s\tload_s\tclassify_s\tpeak_mb\tsubs\tunsat\tconsistency\tnote";
    let body: Vec<String> = rows.iter().map(Row::tsv).collect();
    std::fs::write(
        dir.join("bioportal.tsv"),
        format!("{header}\n{}\n", body.join("\n")),
    )
    .unwrap();
    std::fs::write(dir.join("bioportal-summary.txt"), &summary).unwrap();

    let bad: Vec<String> = rows
        .iter()
        .filter(|r| {
            matches!(
                r.outcome.as_str(),
                "disagree" | "failed" | "unexpected-agree"
            )
        })
        .map(|r| format!("{} {}: {}", r.outcome, r.id, r.note))
        .collect();
    assert!(
        bad.is_empty(),
        "{} regressions:\n{}",
        bad.len(),
        bad.join("\n")
    );
}

/// Counts per outcome, consistency agreement, the slowest ontologies and what dominated each.
fn summarise(rows: &[Row], wall: f64, limit: Duration, max_bytes: u64) -> String {
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for r in rows {
        *counts.entry(r.outcome.as_str()).or_default() += 1;
    }
    let n = |k: &str| counts.get(k).copied().unwrap_or(0);
    let cons_checked = rows
        .iter()
        .filter(|r| !r.report.consistency.is_empty())
        .count();
    let cons_bad = rows
        .iter()
        .filter(|r| r.report.consistency == "disagree")
        .count();
    let mut s = format!(
        "bioportal stage 2: {} ontologies, default limit {}s, size cap {}\n\
         agree {} | known disagreement {} | DISAGREE {} | timeout {} | declined {} | skipped {} | FAILED {} | unexpected-agree {}\n\
         consistency checked on {cons_checked}, disagreements {cons_bad}\n\
         total wall-clock {:.0}s\n",
        rows.len(),
        limit.as_secs(),
        if max_bytes == 0 { "none".into() } else { format!("{} MB", max_bytes >> 20) },
        n("agree"),
        n("known"),
        n("disagree"),
        n("timeout"),
        n("declined"),
        n("skipped"),
        n("failed"),
        n("unexpected-agree"),
        wall,
    );
    let mut by_time: Vec<&Row> = rows.iter().filter(|r| r.wall > 0.0).collect();
    by_time.sort_by(|a, b| b.wall.total_cmp(&a.wall));
    s.push_str("slowest (wall s, load s, classify s, peak MB, outcome):\n");
    for r in by_time.iter().take(10) {
        s.push_str(&format!(
            "  {} {:.1} {:.1} {:.1} {} {}\n",
            r.id, r.wall, r.report.load_secs, r.report.classify_secs, r.peak_mb, r.outcome
        ));
    }
    for (label, outcome) in [
        ("timeouts", "timeout"),
        ("disagreements", "disagree"),
        ("failed", "failed"),
    ] {
        let ids: Vec<&str> = rows
            .iter()
            .filter(|r| r.outcome == outcome)
            .map(|r| r.id.as_str())
            .collect();
        if !ids.is_empty() {
            s.push_str(&format!("{label}: {}\n", ids.join(", ")));
        }
    }
    s
}

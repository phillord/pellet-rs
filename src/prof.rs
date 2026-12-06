//! Unstable, not part of the public API: it may change in any release (see the crate docs).
//!
//! Phase timers (TASK-177), switched on by the environment variable `PELLET_PROF`; a run
//! without it pays one relaxed load per timer.

use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::OnceLock;
use std::time::Instant;

use crate::terms::{TermId, Terms};

/// Phases timed.
#[derive(Clone, Copy)]
pub enum Phase {
    KbPrep,
    Expressivity,
    Prepare,
    Lookup,
    Setup,
    Complete,
    IntoGraph,
    CachePut,
    GraphDrop,
    SatTotal,
    ElSetup,
    ElQueue,
    ElHierarchy,
    Load,
    ClassifyAll,
    Output,
    AboxRun,
}

const NAMES: [&str; 17] = [
    "kb-prep (nnf, tbox_has_no_model)",
    "expressivity_for",
    "run_graph prepare (chains, complements)",
    "cache lookup",
    "graph + completion setup",
    "completion",
    "into_graph",
    "cache put (model copy)",
    "graph drop",
    "satisfiable total",
    "el: create concepts",
    "el: process queue",
    "el: hierarchy and types",
    "load ontology",
    "classify_with total",
    "output",
    "abox tableau runs",
];

static NANOS: [AtomicU64; 17] = [const { AtomicU64::new(0) }; 17];
static COUNT: [AtomicU64; 17] = [const { AtomicU64::new(0) }; 17];

fn enabled() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("PELLET_PROF").is_some())
}

/// A running timer for a phase; stops when dropped.
pub struct Timer(Option<(Phase, Instant)>);

pub fn time(phase: Phase) -> Timer {
    Timer(enabled().then(|| (phase, Instant::now())))
}

impl Drop for Timer {
    fn drop(&mut self) {
        if let Some((p, t)) = self.0.take() {
            NANOS[p as usize].fetch_add(t.elapsed().as_nanos() as u64, Relaxed);
            COUNT[p as usize].fetch_add(1, Relaxed);
        }
    }
}

/// The report, one line per phase that ran.
pub fn report() -> String {
    let mut out = String::new();
    for (i, name) in NAMES.iter().enumerate() {
        let (n, c) = (NANOS[i].load(Relaxed), COUNT[i].load(Relaxed));
        if c > 0 {
            out += &format!("{name}: {:.2} s over {c}\n", n as f64 / 1e9);
        }
    }
    out += &format!(
        "subsumption queries {} (marked {}, relative walks {}, tests {}); bottom searches {}, leaves {}\n",
        QUERIES.load(Relaxed),
        QUERY_MARKED.load(Relaxed),
        QUERY_WALKS.load(Relaxed),
        QUERY_TESTS.load(Relaxed),
        BOTTOM_SEARCHES.load(Relaxed),
        BOTTOM_LEAVES.load(Relaxed)
    );
    out += &format!(
        "disjunction branches {}, alternatives tried {}, failed {}; backtracks {}\n",
        OR_BRANCHES.load(Relaxed),
        OR_TRIED.load(Relaxed),
        OR_FAILED.load(Relaxed),
        BACKTRACKS.load(Relaxed)
    );
    out += &format!(
        "unfolding applications {} (guarded disjunctions {}); eager domain applications {} (guarded disjunctions {})\n",
        UNFOLDED.load(Relaxed),
        UNFOLDED_GUARDED.load(Relaxed),
        DOMAINS_APPLIED.load(Relaxed),
        DOMAINS_APPLIED_GUARDED.load(Relaxed)
    );
    out += &format!(
        "tests from an ABox with open branches {}, additions made again {}\n",
        OPEN_ABOX_TESTS.load(Relaxed),
        RESEEDS.load(Relaxed)
    );
    out += &format!(
        "el: pairs {}, inherited tries {} new {}, edges {}\n",
        EL_PAIRS.load(Relaxed),
        EL_INHERIT_TRIES.load(Relaxed),
        EL_INHERIT_NEW.load(Relaxed),
        EL_EDGE_NEW.load(Relaxed)
    );
    out += &format!(
        "models cached {}, types {}, edges {}\n",
        MODELS.load(Relaxed),
        MODEL_TYPES.load(Relaxed),
        MODEL_EDGES.load(Relaxed)
    );
    out
}

/// Whether the timers are on.
pub fn is_on() -> bool {
    enabled()
}

/// Counters for what the caches hold: models, and the types and edges in them.
pub static MODELS: AtomicU64 = AtomicU64::new(0);
pub static MODEL_TYPES: AtomicU64 = AtomicU64::new(0);
pub static MODEL_EDGES: AtomicU64 = AtomicU64::new(0);

/// Counters for the classification builder's subsumption queries (TASK-191).
pub static QUERIES: AtomicU64 = AtomicU64::new(0);
pub static QUERY_MARKED: AtomicU64 = AtomicU64::new(0);
pub static QUERY_WALKS: AtomicU64 = AtomicU64::new(0);
pub static QUERY_TESTS: AtomicU64 = AtomicU64::new(0);
pub static BOTTOM_SEARCHES: AtomicU64 = AtomicU64::new(0);
pub static EL_PAIRS: AtomicU64 = AtomicU64::new(0);
pub static EL_INHERIT_TRIES: AtomicU64 = AtomicU64::new(0);
pub static EL_INHERIT_NEW: AtomicU64 = AtomicU64::new(0);
pub static EL_EDGE_NEW: AtomicU64 = AtomicU64::new(0);
pub static BOTTOM_LEAVES: AtomicU64 = AtomicU64::new(0);

/// Counters for disjunction search (TASK-192): branches opened, alternatives tried, alternatives that clashed,
/// and backtracks.
pub static OR_BRANCHES: AtomicU64 = AtomicU64::new(0);
pub static OR_TRIED: AtomicU64 = AtomicU64::new(0);
pub static OR_FAILED: AtomicU64 = AtomicU64::new(0);
pub static BACKTRACKS: AtomicU64 = AtomicU64::new(0);
/// Tests that started from a completed ABox with open branches, and how often a backtrack into
/// one of its branches made what the test adds again.
pub static OPEN_ABOX_TESTS: AtomicU64 = AtomicU64::new(0);
pub static RESEEDS: AtomicU64 = AtomicU64::new(0);

/// Types added by unfolding and by eager role domains (TASK-216), and how many of them are
/// disjunctions with a guard (`kb::rbox::guards`), which a lazy rule could hold back.
pub static UNFOLDED: AtomicU64 = AtomicU64::new(0);
pub static UNFOLDED_GUARDED: AtomicU64 = AtomicU64::new(0);
pub static DOMAINS_APPLIED: AtomicU64 = AtomicU64::new(0);
pub static DOMAINS_APPLIED_GUARDED: AtomicU64 = AtomicU64::new(0);

/// Count `concept` in `all`, and in `guarded` if it is a disjunction with a guard.
pub fn count_type(all: &AtomicU64, guarded: &AtomicU64, terms: &Terms, concept: TermId) {
    count(all, 1);
    if crate::kb::rbox::guards(terms, concept).next().is_some() {
        count(guarded, 1);
    }
}

/// Count one event (a relaxed add; the counters are only read when `PELLET_PROF` is set).
pub fn count(counter: &AtomicU64, n: u64) {
    counter.fetch_add(n, Relaxed);
}

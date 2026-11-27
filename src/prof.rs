//! Phase timers (TASK-177), switched on by the environment variable `PELLET_PROF`; a run
//! without it pays one relaxed load per timer.

use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::OnceLock;
use std::time::Instant;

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
}

const NAMES: [&str; 10] = [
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
];

static NANOS: [AtomicU64; 10] = [const { AtomicU64::new(0) }; 10];
static COUNT: [AtomicU64; 10] = [const { AtomicU64::new(0) }; 10];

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
pub static NODES_MAX: AtomicU64 = AtomicU64::new(0);

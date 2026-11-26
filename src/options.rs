//! Options for a reasoning run, and the means to stop or watch it.
//!
//! Pellet keeps its switches in the static fields of `PelletOptions` and its timeouts in
//! `Timers`, shared by everything in the JVM. Here an [`Options`] value is handed to each run
//! ([`crate::classify_with`]), so two runs in one process cannot affect each other, and nothing
//! is global. It carries
//!
//! - the switches ported so far (`caching`, `full_datatype_reasoning`),
//! - a `timeout` for the whole run (Pellet `KnowledgeBase.setTimeout`),
//! - an [`Interrupt`] handle to cancel it from another thread (Pellet `Timeout`/`isCanceled`),
//! - a [`ProgressMonitor`] that is told how far it has got (Pellet `ProgressMonitor`).
//!
//! A run that is stopped ends with an [`Unsupported`](crate::Unsupported) whose
//! [`interruption`](crate::Unsupported::interruption) says why; nothing partial is returned.

use std::cell::Cell;
use std::fmt;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

/// What the reasoner may use, and when it must stop (Pellet's `PelletOptions`, the ones ported
/// so far).
#[derive(Clone)]
pub struct Options {
    /// Use the concept caches and pseudo-models (`USE_CACHING`, `USE_ADVANCED_CACHING`; see
    /// [`crate::kb::KnowledgeBase::caching`]).
    pub caching: bool,
    /// Pellet's `USE_FULL_DATATYPE_REASONING` (on by default): a KB with data cardinalities or
    /// keys is not tested by the caching strategy (see [`crate::tableau::choice`]).
    pub full_datatype_reasoning: bool,
    /// Pellet's `USE_CD_CLASSIFICATION` (on by default): classify the completely defined and
    /// primitive classes without the searches their told subsumers make unnecessary. It is
    /// ignored (off) for a KB with general axioms left after absorption or with nominals.
    pub cd_classification: bool,
    /// Name the ontology axioms behind each conclusion (Pellet's `USE_TRACING`, the glass box of
    /// its explanations; off by default). A tracing run keeps, with every fact the tableau
    /// derives, the set of axioms it came from, so that the clash that closes an unsatisfiable
    /// test names a justification ([`crate::kb::KnowledgeBase::trace_unsatisfiable`]). It never
    /// changes an answer. It turns the concept caches off, since a cached answer has no axioms
    /// behind it, and keeps the tableau (not the EL classifier) for every question; some paths
    /// stay untraced, see `docs/architecture.md`, section 18.
    pub tracing: bool,
    /// Give up after this long. The clock starts when a call such as [`crate::classify_with`]
    /// starts, and covers the whole call.
    pub timeout: Option<Duration>,
    /// Cancel the run when this is triggered. Clone the handle before passing the options in.
    pub interrupt: Interrupt,
    /// Told how far the run has got, and asked whether to go on.
    pub monitor: Option<Arc<dyn ProgressMonitor>>,
}

impl Default for Options {
    fn default() -> Self {
        Options {
            caching: true,
            full_datatype_reasoning: true,
            cd_classification: true,
            tracing: false,
            timeout: None,
            interrupt: Interrupt::default(),
            monitor: None,
        }
    }
}

impl fmt::Debug for Options {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Options")
            .field("caching", &self.caching)
            .field("full_datatype_reasoning", &self.full_datatype_reasoning)
            .field("cd_classification", &self.cd_classification)
            .field("tracing", &self.tracing)
            .field("timeout", &self.timeout)
            .field("interrupt", &self.interrupt)
            .field("monitor", &self.monitor.as_ref().map(|_| "..."))
            .finish()
    }
}

/// A flag to stop a run from another thread. Clones share the flag.
#[derive(Clone, Debug, Default)]
pub struct Interrupt(Arc<AtomicBool>);

impl Interrupt {
    /// Ask the runs holding this handle to stop at their next check.
    pub fn cancel(&self) {
        self.0.store(true, Ordering::Relaxed);
    }

    pub fn is_cancelled(&self) -> bool {
        self.0.load(Ordering::Relaxed)
    }

    /// Clear the flag, so the handle can be used for another run.
    pub fn reset(&self) {
        self.0.store(false, Ordering::Relaxed);
    }
}

/// Why a run was stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Interruption {
    /// The [`Interrupt`] was triggered, or the monitor said to stop.
    Cancelled,
    /// The [`Options::timeout`] ran out.
    TimedOut,
}

impl fmt::Display for Interruption {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Interruption::Cancelled => "cancelled",
            Interruption::TimedOut => "timed out",
        })
    }
}

/// What a run has done so far.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Progress {
    /// Satisfiability tests started (each subsumption test is one).
    pub tests: u64,
    /// Nodes of the tableau expanded, over all tests.
    pub expansions: u64,
    /// Branches of the tableau retried after a clash.
    pub backtracks: u64,
    /// Named classes placed in the taxonomy, and how many there are to place (0 until known).
    pub classes_done: u64,
    pub classes_total: u64,
}

/// Watches a run (Pellet `ProgressMonitor`). Called from the thread that runs the reasoner,
/// every few hundred expansions and at the start of each test, so keep it quick.
pub trait ProgressMonitor: Send + Sync {
    fn progress(&self, progress: &Progress);

    /// Stop the run: the same as triggering the [`Interrupt`].
    fn is_cancelled(&self) -> bool {
        false
    }
}

/// How often, in expansions, the monitor hears of progress.
const REPORT_EVERY: u64 = 256;

/// The [`Options`] of the run in progress and its clock and counters, owned by the knowledge
/// base. Counters are `Cell`s so the tableau can share it read-only.
#[derive(Debug, Default)]
pub struct Control {
    options: Options,
    deadline: Cell<Option<Instant>>,
    progress: Cell<Progress>,
}

impl Control {
    pub fn new(options: Options) -> Self {
        let control = Control {
            options,
            ..Default::default()
        };
        control.start();
        control
    }

    pub fn options(&self) -> &Options {
        &self.options
    }

    /// Start the clock and zero the counters, for a new call.
    pub fn start(&self) {
        self.deadline
            .set(self.options.timeout.map(|t| Instant::now() + t));
        self.progress.set(Progress::default());
    }

    pub fn progress(&self) -> Progress {
        self.progress.get()
    }

    /// `Err` if the run is to stop.
    pub fn check(&self) -> Result<(), Interruption> {
        if self.options.interrupt.is_cancelled()
            || self
                .options
                .monitor
                .as_ref()
                .is_some_and(|m| m.is_cancelled())
        {
            return Err(Interruption::Cancelled);
        }
        match self.deadline.get() {
            Some(d) if Instant::now() >= d => Err(Interruption::TimedOut),
            _ => Ok(()),
        }
    }

    fn update(&self, change: impl FnOnce(&mut Progress)) {
        let mut p = self.progress.get();
        change(&mut p);
        self.progress.set(p);
    }

    fn report(&self) {
        if let Some(m) = &self.options.monitor {
            m.progress(&self.progress.get());
        }
    }

    /// A satisfiability test starts.
    pub fn test_started(&self) -> Result<(), Interruption> {
        self.update(|p| p.tests += 1);
        self.report();
        self.check()
    }

    /// A node of the tableau is about to be expanded.
    pub fn node_expanding(&self) -> Result<(), Interruption> {
        let mut expansions = 0;
        self.update(|p| {
            p.expansions += 1;
            expansions = p.expansions;
        });
        if expansions % REPORT_EVERY == 0 {
            self.report();
        }
        self.check()
    }

    pub fn backtracked(&self) {
        self.update(|p| p.backtracks += 1);
    }

    /// `total` classes are to be classified.
    pub fn classes_to_place(&self, total: usize) {
        self.update(|p| {
            p.classes_total = total as u64;
            p.classes_done = 0;
        });
    }

    pub fn class_placed(&self) {
        self.update(|p| p.classes_done += 1);
    }
}

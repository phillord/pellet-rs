//! Unstable, not part of the public API: it may change in any release (see the crate docs).
//!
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

use crate::terms::OperandOrder;
use std::fmt;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

/// What the reasoner may use, and when it must stop (Pellet's `PelletOptions`, the ones ported
/// so far).
#[derive(Clone)]
pub struct Options {
    /// Use the concept caches and pseudo-models (`USE_CACHING`, `USE_ADVANCED_CACHING`).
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
    /// Find explanations with the glass box where it can (on by default): one tracing run names
    /// the axioms of a contradiction, which a few entailment tests then shrink to a justification
    /// ([`crate::explain`]). Off, or where the trace is incomplete, every justification is found
    /// by the black box alone (many tests of fresh subsets).
    pub glass_box: bool,
    /// The order of the operands of `and` and `or`, so the order disjunctions are searched in. It
    /// changes times, never answers; a fixed order makes timings repeatable (TASK-201).
    pub operand_order: OperandOrder,
    /// Only an older node may block one that is not below it, from the start of every run
    /// (default: only once the blocked flags of a run are seen not to settle). It changes times,
    /// never answers; whether to have it always is being timed (TASK-289).
    pub order_blockers: bool,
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
            glass_box: true,
            operand_order: OperandOrder::default(),
            order_blockers: false,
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
            .field("glass_box", &self.glass_box)
            .field("operand_order", &self.operand_order)
            .field("order_blockers", &self.order_blockers)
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
    /// EL saturation: (sub, super) pairs processed, and concepts created so far.
    pub el_pairs: u64,
    pub el_concepts: u64,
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

/// The origin of [`Control`] deadlines, which are kept as nanoseconds since it so that they fit
/// an atomic.
fn epoch() -> Instant {
    static EPOCH: OnceLock<Instant> = OnceLock::new();
    *EPOCH.get_or_init(Instant::now)
}

/// No deadline.
const NO_DEADLINE: u64 = u64::MAX;

/// The counters of [`Progress`] as atomics (relaxed: the run is on one thread, and the others
/// only read), so that [`Control`] is `Sync`.
#[derive(Debug, Default)]
struct Counters {
    tests: AtomicU64,
    expansions: AtomicU64,
    backtracks: AtomicU64,
    classes_done: AtomicU64,
    classes_total: AtomicU64,
    el_pairs: AtomicU64,
    el_concepts: AtomicU64,
}

impl Counters {
    fn bump(counter: &AtomicU64) -> u64 {
        let n = counter.load(Ordering::Relaxed) + 1;
        counter.store(n, Ordering::Relaxed);
        n
    }

    fn get(&self) -> Progress {
        Progress {
            tests: self.tests.load(Ordering::Relaxed),
            expansions: self.expansions.load(Ordering::Relaxed),
            backtracks: self.backtracks.load(Ordering::Relaxed),
            classes_done: self.classes_done.load(Ordering::Relaxed),
            classes_total: self.classes_total.load(Ordering::Relaxed),
            el_pairs: self.el_pairs.load(Ordering::Relaxed),
            el_concepts: self.el_concepts.load(Ordering::Relaxed),
        }
    }

    fn reset(&self) {
        for c in [
            &self.tests,
            &self.expansions,
            &self.backtracks,
            &self.classes_done,
            &self.classes_total,
            &self.el_pairs,
            &self.el_concepts,
        ] {
            c.store(0, Ordering::Relaxed);
        }
    }
}

/// The [`Options`] of the run in progress and its clock and counters, owned by the knowledge
/// base. Counters are atomics so the tableau can share it read-only and the knowledge base is
/// `Send + Sync`.
#[derive(Debug)]
pub struct Control {
    options: Options,
    deadline: AtomicU64,
    progress: Counters,
}

impl Default for Control {
    fn default() -> Self {
        Control {
            options: Options::default(),
            deadline: AtomicU64::new(NO_DEADLINE),
            progress: Counters::default(),
        }
    }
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
        // A timeout beyond what the clock can hold is none.
        let at = self
            .options
            .timeout
            .and_then(|t| Instant::now().checked_add(t));
        let deadline = at.map_or(NO_DEADLINE, |at| {
            u64::try_from((at - epoch()).as_nanos()).unwrap_or(NO_DEADLINE - 1)
        });
        self.deadline.store(deadline, Ordering::Relaxed);
        self.progress.reset();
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
        match self.deadline.load(Ordering::Relaxed) {
            NO_DEADLINE => Ok(()),
            d if Instant::now().duration_since(epoch()).as_nanos() >= u128::from(d) => {
                Err(Interruption::TimedOut)
            }
            _ => Ok(()),
        }
    }

    /// Tell the monitor how far the run has got, then [`Self::check`].
    pub fn report_check(&self) -> Result<(), Interruption> {
        self.report();
        self.check()
    }

    fn report(&self) {
        if let Some(m) = &self.options.monitor {
            m.progress(&self.progress.get());
        }
    }

    /// A satisfiability test starts.
    pub fn test_started(&self) -> Result<(), Interruption> {
        Counters::bump(&self.progress.tests);
        self.report();
        self.check()
    }

    /// A node of the tableau is about to be expanded.
    pub fn node_expanding(&self) -> Result<(), Interruption> {
        let expansions = Counters::bump(&self.progress.expansions);
        if expansions.is_multiple_of(REPORT_EVERY) {
            self.report();
        }
        self.check()
    }

    pub fn backtracked(&self) {
        Counters::bump(&self.progress.backtracks);
    }

    /// `total` classes are to be classified.
    pub fn classes_to_place(&self, total: usize) {
        self.progress
            .classes_total
            .store(total as u64, Ordering::Relaxed);
        self.progress.classes_done.store(0, Ordering::Relaxed);
    }

    pub fn class_placed(&self) {
        Counters::bump(&self.progress.classes_done);
    }

    /// The EL saturation has processed `pairs` and created `concepts`: tell the monitor, then
    /// [`Self::check`].
    pub fn el_progress(&self, pairs: u64, concepts: usize) -> Result<(), Interruption> {
        self.progress.el_pairs.store(pairs, Ordering::Relaxed);
        self.progress
            .el_concepts
            .store(concepts as u64, Ordering::Relaxed);
        self.report_check()
    }
}

/// Counts the steps of a loop, so that it looks at the [`Control`] only every
/// [`Ticker::EVERY`] steps (one increment and a mask otherwise).
#[derive(Debug, Default)]
pub struct Ticker(u32);

impl Ticker {
    /// Steps between looks at the control.
    pub const EVERY: u32 = 1024;

    /// Count a step: true every [`Self::EVERY`] steps, when the loop should look.
    #[inline]
    pub fn due(&mut self) -> bool {
        self.0 = self.0.wrapping_add(1);
        self.0 & (Self::EVERY - 1) == 0
    }

    /// Count a step and, if one is due, [`Control::check`].
    #[inline]
    pub fn tick(&mut self, control: &Control) -> Result<(), Interruption> {
        if self.due() {
            control.check()
        } else {
            Ok(())
        }
    }
}

/// A [`Ticker`] with the [`Control`] it looks at, if there is one, for a loop below the tableau.
#[derive(Debug, Default)]
pub(crate) struct Watch<'a> {
    control: Option<&'a Control>,
    ticker: Ticker,
}

impl<'a> Watch<'a> {
    pub(crate) fn new(control: Option<&'a Control>) -> Self {
        Watch {
            control,
            ticker: Ticker::default(),
        }
    }

    /// Count a cheap step: [`Control::check`] every [`Ticker::EVERY`] of them.
    #[inline]
    pub(crate) fn step(&mut self) -> Result<(), Interruption> {
        match self.control {
            Some(control) => self.ticker.tick(control),
            None => Ok(()),
        }
    }

    /// [`Control::check`] at once, before a step that costs much more than the check.
    #[inline]
    pub(crate) fn now(&self) -> Result<(), Interruption> {
        self.control.map_or(Ok(()), Control::check)
    }
}

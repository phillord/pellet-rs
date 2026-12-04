//! `Options`: timeout, interrupt and progress monitor, on a small ontology that needs the
//! tableau.

use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use horned_owl::io::{ofn, ParserConfiguration};
use horned_owl::model::{Build, RcStr};
use horned_owl::ontology::set::SetOntology;
use pellet::{
    classify_properties_with, classify_with, Interruption, Options, Progress, ProgressMonitor,
};

const NON_EL: &str = "Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n\
                      SubClassOf(:A ObjectUnionOf(:B :C)) SubClassOf(:B :D) SubClassOf(:C :D)\n\
                      SubClassOf(:E ObjectSomeValuesFrom(:r :A)))\n";

fn parse(text: &str) -> SetOntology<RcStr> {
    ofn::reader::read(
        &mut text.as_bytes(),
        ParserConfiguration::new(Build::<RcStr>::new()),
    )
    .unwrap()
    .0
}

fn ontology() -> SetOntology<RcStr> {
    parse(NON_EL)
}

#[derive(Default)]
struct Recorder {
    reports: Mutex<Vec<Progress>>,
    cancel_after_tests: Option<u64>,
}

impl ProgressMonitor for Recorder {
    fn progress(&self, p: &Progress) {
        self.reports.lock().unwrap().push(*p);
    }

    fn is_cancelled(&self) -> bool {
        match (self.cancel_after_tests, self.reports.lock().unwrap().last()) {
            (Some(n), Some(p)) => p.tests >= n,
            _ => false,
        }
    }
}

#[test]
fn the_default_options_stop_nothing() {
    assert!(classify_with(&ontology(), Options::default()).is_ok());
}

#[test]
fn a_timeout_that_has_run_out_stops_the_run() {
    let options = Options {
        timeout: Some(Duration::ZERO),
        ..Default::default()
    };
    let err = classify_with(&ontology(), options.clone()).unwrap_err();
    assert_eq!(err.interruption(), Some(Interruption::TimedOut));
    let err = classify_properties_with(&ontology(), options).unwrap_err();
    assert_eq!(err.interruption(), Some(Interruption::TimedOut));
}

#[test]
fn a_generous_timeout_changes_nothing() {
    let options = Options {
        timeout: Some(Duration::from_secs(600)),
        ..Default::default()
    };
    assert!(classify_with(&ontology(), options).is_ok());
}

#[test]
fn a_triggered_interrupt_stops_the_run_and_can_be_reset() {
    let options = Options::default();
    let handle = options.interrupt.clone();
    handle.cancel();
    let err = classify_with(&ontology(), options.clone()).unwrap_err();
    assert_eq!(err.interruption(), Some(Interruption::Cancelled));
    handle.reset();
    assert!(classify_with(&ontology(), options).is_ok());
}

#[test]
fn a_timeout_stops_the_building_of_a_large_minimum() {
    let o = parse(
        "Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n\
         ClassAssertion(ObjectMinCardinality(1000000 :r) :a))\n",
    );
    let options = Options {
        timeout: Some(Duration::from_millis(200)),
        ..Default::default()
    };
    let started = Instant::now();
    let err = classify_with(&o, options).unwrap_err();
    assert_eq!(err.interruption(), Some(Interruption::TimedOut));
    assert!(started.elapsed() < Duration::from_secs(30));
}

#[test]
fn a_decline_is_not_an_interruption() {
    let nominal = "Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n\
                   SubClassOf(:A DataSomeValuesFrom(:d <http://www.w3.org/2001/XMLSchema#QName>)))\n";
    let err = classify_with(&parse(nominal), Options::default()).unwrap_err();
    assert_eq!(err.interruption(), None);
}

#[test]
fn the_monitor_hears_of_each_test_and_each_class() {
    let monitor = Arc::new(Recorder::default());
    let options = Options {
        monitor: Some(monitor.clone()),
        ..Default::default()
    };
    classify_with(&ontology(), options).unwrap();
    let reports = monitor.reports.lock().unwrap();
    assert!(!reports.is_empty());
    assert!(reports.windows(2).all(|w| w[0].tests < w[1].tests));
    // the first test (consistency) comes before the classes are counted
    // five named classes, and top and bottom are placed too
    assert_eq!(reports.last().unwrap().classes_total, 7);
}

#[test]
fn the_monitor_can_cancel_the_run() {
    let monitor = Arc::new(Recorder {
        cancel_after_tests: Some(3),
        ..Default::default()
    });
    let options = Options {
        monitor: Some(monitor.clone()),
        ..Default::default()
    };
    let err = classify_with(&ontology(), options).unwrap_err();
    assert_eq!(err.interruption(), Some(Interruption::Cancelled));
    assert_eq!(monitor.reports.lock().unwrap().last().unwrap().tests, 3);
}

/// A chain of `n` classes in functional syntax, which an EL classifier saturates in time
/// quadratic in `n`, so that the saturation dominates the run.
fn el_chain(n: usize) -> SetOntology<RcStr> {
    let axioms: String = (1..n)
        .map(|i| format!("SubClassOf(:C{} :C{i})\n", i - 1))
        .collect();
    parse(&format!(
        "Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n{axioms})\n"
    ))
}

const CHAIN: usize = 4000;

/// How long a full classification of the chain takes.
fn uncapped(ontology: &SetOntology<RcStr>) -> Duration {
    let start = Instant::now();
    classify_with(ontology, Options::default()).unwrap();
    start.elapsed()
}

#[test]
fn a_timeout_stops_el_saturation_part_way() {
    let ontology = el_chain(CHAIN);
    let full = uncapped(&ontology);
    let options = Options {
        timeout: Some(full / 20),
        ..Default::default()
    };
    let start = Instant::now();
    let err = classify_with(&ontology, options).unwrap_err();
    let stopped = start.elapsed();
    assert_eq!(err.interruption(), Some(Interruption::TimedOut));
    assert!(
        stopped < full / 2,
        "stopped after {stopped:?}, a full run takes {full:?}"
    );
}

#[test]
fn an_interrupt_from_another_thread_stops_el_saturation() {
    let ontology = el_chain(CHAIN);
    let full = uncapped(&ontology);
    let options = Options::default();
    let handle = options.interrupt.clone();
    let canceller = std::thread::spawn(move || {
        std::thread::sleep(full / 20);
        handle.cancel();
    });
    let start = Instant::now();
    let err = classify_with(&ontology, options).unwrap_err();
    let stopped = start.elapsed();
    canceller.join().unwrap();
    assert_eq!(err.interruption(), Some(Interruption::Cancelled));
    assert!(
        stopped < full / 2,
        "stopped after {stopped:?}, a full run takes {full:?}"
    );
}

/// `n` classes before and `n` after one transitive edge, `M` to `N`: the saturation composes
/// the `n * n` edges across it while it processes that one pair.
fn el_hub(n: usize) -> SetOntology<RcStr> {
    let axioms: String = (0..n)
        .map(|i| {
            format!(
                "SubClassOf(:B{i} ObjectSomeValuesFrom(:r :M))\n\
                 SubClassOf(:N ObjectSomeValuesFrom(:r :C{i}))\n"
            )
        })
        .collect();
    parse(&format!(
        "Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n\
         TransitiveObjectProperty(:r) SubClassOf(:M ObjectSomeValuesFrom(:r :N))\n{axioms})\n"
    ))
}

#[test]
fn a_timeout_stops_the_making_of_el_successors() {
    let ontology = el_hub(1500);
    let full = uncapped(&ontology);
    let options = Options {
        timeout: Some(full / 20),
        ..Default::default()
    };
    let start = Instant::now();
    let err = classify_with(&ontology, options).unwrap_err();
    let stopped = start.elapsed();
    assert_eq!(err.interruption(), Some(Interruption::TimedOut));
    assert!(
        stopped < full / 2,
        "stopped after {stopped:?}, a full run takes {full:?}"
    );
}

/// Many classes with a few axioms each: every phase of the EL classifier (loading, setting up,
/// saturating, building the taxonomy) goes round its loop more than a thousand times.
fn el_wide(n: usize) -> SetOntology<RcStr> {
    let axioms: String = (0..n)
        .map(|i| {
            format!("SubClassOf(:C{i} :Base) SubClassOf(:C{i} ObjectSomeValuesFrom(:r :Base))\n")
        })
        .collect();
    parse(&format!(
        "Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n{axioms})\n"
    ))
}

/// Logs the progress of each look at the monitor, and cancels at the `cancel_at`th look.
#[derive(Default)]
struct Looks {
    /// The last progress reported, and the progress at each look (cancelled or not).
    last: Mutex<Progress>,
    looks: Mutex<Vec<Progress>>,
    reports: Mutex<Vec<Progress>>,
    cancel_at: Option<usize>,
}

impl ProgressMonitor for Looks {
    fn progress(&self, p: &Progress) {
        *self.last.lock().unwrap() = *p;
        self.reports.lock().unwrap().push(*p);
    }

    fn is_cancelled(&self) -> bool {
        let mut looks = self.looks.lock().unwrap();
        looks.push(*self.last.lock().unwrap());
        self.cancel_at == Some(looks.len())
    }
}

/// The phases of the EL classifier, told apart by what has been reported when it looks.
#[derive(Clone, Copy, Debug)]
enum Phase {
    Loading,
    Setup,
    Saturation,
    Hierarchy,
}

impl Phase {
    fn of(p: &Progress) -> Phase {
        if p.classes_total > 0 {
            Phase::Hierarchy
        } else if p.el_pairs > 0 {
            Phase::Saturation
        } else if p.el_concepts > 0 {
            Phase::Setup
        } else {
            Phase::Loading
        }
    }
}

fn run_with(ontology: &SetOntology<RcStr>, monitor: &Arc<Looks>) -> Result<(), Interruption> {
    let options = Options {
        monitor: Some(monitor.clone()),
        ..Default::default()
    };
    classify_with(ontology, options)
        .map(|_| ())
        .map_err(|e| e.interruption().expect("only interruptions fail here"))
}

#[test]
fn el_progress_reaches_the_monitor() {
    let ontology = el_wide(3000);
    let monitor = Arc::new(Looks::default());
    run_with(&ontology, &monitor).unwrap();
    let reports = monitor.reports.lock().unwrap();
    let last = reports.last().unwrap();
    assert!(last.el_pairs >= 3000, "{last:?}");
    assert!(last.el_concepts >= 3000, "{last:?}");
    assert!(reports.iter().any(|p| p.el_pairs == 0 && p.el_concepts > 0));
    assert!(reports.windows(2).all(|w| w[0].el_pairs <= w[1].el_pairs));
    assert!(reports
        .windows(2)
        .all(|w| w[0].el_concepts <= w[1].el_concepts));
    // the taxonomy is built last, and says how many classes it places
    assert_eq!(last.classes_total, 3001);
    assert!(last.classes_done > 0);
}

#[test]
fn an_expired_timeout_stops_the_loading_before_any_work() {
    let ontology = el_wide(3000);
    let monitor = Arc::new(Looks::default());
    let options = Options {
        timeout: Some(Duration::ZERO),
        monitor: Some(monitor.clone()),
        ..Default::default()
    };
    let err = classify_with(&ontology, options).unwrap_err();
    assert_eq!(err.interruption(), Some(Interruption::TimedOut));
    assert!(monitor.reports.lock().unwrap().is_empty());
}

#[test]
fn the_monitor_can_cancel_each_phase_of_the_el_classifier() {
    let ontology = el_wide(3000);
    let baseline = Arc::new(Looks::default());
    run_with(&ontology, &baseline).unwrap();
    let looks: Vec<Phase> = baseline
        .looks
        .lock()
        .unwrap()
        .iter()
        .map(Phase::of)
        .collect();
    for phase in ["Loading", "Setup", "Saturation", "Hierarchy"] {
        // the last look in the phase is part way through it, with work after it
        let at = looks
            .iter()
            .rposition(|p| format!("{p:?}") == phase)
            .unwrap_or_else(|| panic!("no look during {phase}: {looks:?}"))
            + 1;
        let monitor = Arc::new(Looks {
            cancel_at: Some(at),
            ..Default::default()
        });
        assert_eq!(run_with(&ontology, &monitor), Err(Interruption::Cancelled));
        assert_eq!(monitor.looks.lock().unwrap().len(), at, "{phase}");
    }
}

#[test]
fn a_triggered_interrupt_stops_the_loading() {
    // the handle is triggered before the run, so the first look is in the loading
    let options = Options::default();
    options.interrupt.cancel();
    let err = classify_with(&el_wide(3000), options).unwrap_err();
    assert_eq!(err.interruption(), Some(Interruption::Cancelled));
}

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

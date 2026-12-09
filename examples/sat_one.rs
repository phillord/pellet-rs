//! Satisfiability of one named class, with a time limit: the tool for minimising a stalled test (TASK-374).
//! Usage: sat_one FILE CLASS_IRI_SUFFIX [SECONDS]   (FILE by extension: ofn, owl/rdf, owx;
//! the class is the one whose IRI ends with the suffix; `-` for none, only the consistency test). With `PELLET_PROF` set the phase
//! timers and counters are printed at the end.
use std::time::{Duration, Instant};

use pellet::kb::load::load;
use pellet::syntax::{read_file, Syntax};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let path = std::path::PathBuf::from(&args[1]);
    let suffix = &args[2];
    let secs: u64 = args.get(3).map_or(60, |s| s.parse().unwrap());
    let ontology = read_file(&path, Syntax::from_path(&path).unwrap()).unwrap();
    let loaded = load(&ontology);
    for w in &loaded.warnings {
        eprintln!("warning: {}", w.message);
    }
    let mut kb = loaded.kb;
    kb.set_options(pellet::Options {
        timeout: Some(Duration::from_secs(secs)),
        ..Default::default()
    });
    let t = Instant::now();
    let consistent = kb.is_consistent();
    println!("consistent {consistent:?} in {:?}", t.elapsed());
    if suffix == "-" {
        report();
        return;
    }
    let class = kb
        .classes()
        .find(|(_, iri)| iri.to_string().ends_with(suffix.as_str()))
        .map(|(id, _)| id)
        .expect("no such class");
    let term = kb.terms.class(class);
    let t = Instant::now();
    let r = kb.is_satisfiable(term);
    println!("sat {suffix} = {r:?} in {:?}", t.elapsed());
    report();
}

fn report() {
    if pellet::prof::is_on() {
        eprint!("{}", pellet::prof::report());
    }
}

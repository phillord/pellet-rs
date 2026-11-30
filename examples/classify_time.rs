//! In-process classification time of each ontology given (reading excluded): the minimum of RUNS
//! classifications, printed as `file TAB min_ms TAB classes`. `NO_CACHES=1` turns the concept caches
//! off. For comparing two builds on small ontologies (TASK-174).
//! Usage: [NO_CACHES=1] cargo run --release --example classify_time RUNS FILE...
use std::path::Path;
use std::time::Instant;

use pellet::syntax::{read_file, Syntax};
use pellet::{classify_with, Options};

fn main() {
    let mut args = std::env::args().skip(1);
    let runs: usize = args.next().and_then(|n| n.parse().ok()).expect("RUNS");
    for path in args {
        let path = Path::new(&path);
        let Ok(syntax) = Syntax::from_path(path) else {
            continue;
        };
        let Ok(ontology) = read_file(path, syntax) else {
            println!("{}\tunreadable", path.display());
            continue;
        };
        let options = Options {
            caching: std::env::var_os("NO_CACHES").is_none(),
            ..Default::default()
        };
        let mut best = f64::MAX;
        let mut classes = 0;
        for _ in 0..runs {
            let start = Instant::now();
            match classify_with(&ontology, options.clone()) {
                Ok(h) => classes = h.classes().count(),
                Err(_) => {
                    classes = usize::MAX;
                    break;
                }
            }
            best = best.min(start.elapsed().as_secs_f64() * 1000.0);
        }
        println!("{}\t{best:.2}\t{classes}", path.display());
    }
}

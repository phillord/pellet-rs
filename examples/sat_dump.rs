//! Prints what the tableau says about the TBox of each `.ofn` file given, in the layout of
//! `gold-standard/SatBatch.java` (Pellet's answers), so the two outputs can be compared with `diff`:
//!   FILE TAB path
//!   consistent TAB true|false|unsupported
//!   unsat TAB class IRI            (sorted)
//!   unsupported TAB class IRI      (the tableau declines this class)
//!   sub TAB class IRI TAB class IRI (with SAT_DUMP_SUBS=1: each subsumption between two different
//!                                    classes, asked after the satisfiability tests, TASK-174)
//!   type TAB individual TAB class IRI (with SAT_DUMP_TYPES=1: each class each individual is an
//!                                    instance of, TASK-276)
//! An ontology the loader could not fully translate prints `skipped` instead, since the
//! answers would not be about the whole ontology.
//! Usage: [SAT_DUMP_NO_CACHE=1] cargo run --release --example sat_dump FILE.ofn...
//! (the variable turns the concept caches off, TASK-25; the output must not change)
//! PELLET_LAZY_DOMAINS_MIN=n sets `KnowledgeBase::lazy_domains_min` (TASK-188).
use horned_owl::io::{ofn, ParserConfiguration};
use horned_owl::model::RcStr;
use pellet::kb::load::load;
use pellet::reasoner::Ontology;

// With `--features alloc-profile` (TASK-218): counts and attributes allocations, reported on stderr.
#[cfg(feature = "alloc-profile")]
#[global_allocator]
static ALLOC: pellet::alloc_profile::Profiler = pellet::alloc_profile::Profiler;

fn main() {
    run();
    #[cfg(feature = "alloc-profile")]
    pellet::alloc_profile::report_from_env();
}

fn run() {
    for path in std::env::args().skip(1) {
        println!("FILE\t{path}");
        let text = std::fs::read_to_string(&path).unwrap();
        let cfg = ParserConfiguration::<RcStr>::default();
        let Ok((ontology, _)): Result<(Ontology, _), _> =
            ofn::reader::read(&mut text.as_bytes(), cfg)
        else {
            println!("skipped\tparse");
            continue;
        };
        let loaded = load(&ontology);
        if let Some(w) = loaded.warnings.first() {
            println!("skipped\t{}", w.message.replace('\n', " "));
            continue;
        }
        let mut kb = loaded.kb;
        let lazy_domains_min = std::env::var("PELLET_LAZY_DOMAINS_MIN").ok();
        if let Some(min) = lazy_domains_min.and_then(|v| v.parse().ok()) {
            kb.lazy_domains_min = min;
        }
        kb.set_options(pellet::Options {
            caching: std::env::var_os("SAT_DUMP_NO_CACHE").is_none(),
            ..Default::default()
        });
        match kb.is_consistent() {
            Err(_) => println!("consistent\tunsupported"),
            Ok(false) => println!("consistent\tfalse"),
            Ok(true) => {
                println!("consistent\ttrue");
                let classes: Vec<_> = kb
                    .classes()
                    .map(|(id, iri)| (id, iri.to_string()))
                    .collect();
                let mut lines = Vec::new();
                // SAT_DUMP_INTERLEAVED: a class's subsumptions straight after its own test, the
                // order of tests/tracing.rs (the caches make the answers order-dependent, TASK-253).
                let subs = std::env::var_os("SAT_DUMP_SUBS").is_some();
                let interleaved = std::env::var_os("SAT_DUMP_INTERLEAVED").is_some();
                let sub_lines = |kb: &mut pellet::kb::KnowledgeBase<RcStr>,
                                 a: &_,
                                 a_iri: &String,
                                 lines: &mut Vec<String>| {
                    for (b, b_iri) in classes.iter().filter(|(b, _)| b != a) {
                        let (ta, tb) = (kb.terms.class(*a), kb.terms.class(*b));
                        match kb.is_subclass_of(ta, tb) {
                            Ok(true) => lines.push(format!("sub\t{a_iri}\t{b_iri}")),
                            Ok(false) => {}
                            Err(_) => lines.push(format!("unsupported\t{a_iri}\t{b_iri}")),
                        }
                    }
                };
                for (id, iri) in &classes {
                    let term = kb.terms.class(*id);
                    match kb.is_satisfiable(term) {
                        Ok(true) => {}
                        Ok(false) => lines.push(format!("unsat\t{iri}")),
                        Err(_) => lines.push(format!("unsupported\t{iri}")),
                    }
                    if subs && interleaved {
                        sub_lines(&mut kb, id, iri, &mut lines);
                    }
                }
                if subs && !interleaved {
                    for (a, a_iri) in &classes {
                        sub_lines(&mut kb, a, a_iri, &mut lines);
                    }
                }
                if std::env::var_os("SAT_DUMP_TYPES").is_some() {
                    let individuals: Vec<_> = kb
                        .individuals()
                        .map(|(i, name)| (i, format!("{name:?}")))
                        .collect();
                    for (i, name) in &individuals {
                        for (id, iri) in &classes {
                            let term = kb.terms.class(*id);
                            match kb.is_instance_of(*i, term) {
                                Ok(true) => lines.push(format!("type\t{name}\t{iri}")),
                                Ok(false) => {}
                                Err(_) => lines.push(format!("unsupported\t{name}\t{iri}")),
                            }
                        }
                    }
                }
                lines.sort();
                for l in lines {
                    println!("{l}");
                }
            }
        }
    }
    if pellet::prof::is_on() {
        eprint!("{}", pellet::prof::report());
    }
}

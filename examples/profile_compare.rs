//! Dumps, for every corpus manifest entry with a file, horned-profile's DL/EL/QL/RL verdicts and
//! pellet-rs's EL gate verdict, as TSV on stdout (one load per ontology, classification only to see whether pellet-rs declines):
//!   id TAB load TAB dl TAB el TAB ql TAB rl TAB gate TAB gate-reason TAB first-EL-violation TAB first-DL-violation
//! `load` is `ok`, `incomplete` (RDF parse dropped triples) or `fail`. Verdicts are 1/0.
//! Compared with Pellet's verdicts (gold-standard/run_profiles.sh) by `docs/reports/horned-profile-vs-pellet.md`.
//! Usage: cargo run --release --example profile_compare [ID_PREFIX | DIRECTORY_OF_OFN_FILES]
#[path = "../tests/common/mod.rs"]
mod common;

use common::{format_of, read_manifest, resolve};
use horned_owl::model::RcStr;
use horned_profile::{check, Profile};
use pellet::reasoner::{GoldStandardAdapter, Reasoner};
use std::path::Path;

/// One line, at most 300 characters.
fn flat(s: &str) -> String {
    s.chars()
        .take(300)
        .collect::<String>()
        .replace(['\t', '\n'], " ")
}

/// The ontologies to check: the `.ofn` files of a directory if the argument is one, else the
/// manifest entries whose id starts with the argument.
fn inputs(arg: &str) -> Vec<(String, std::path::PathBuf, String)> {
    if Path::new(arg).is_dir() {
        let mut files: Vec<_> = std::fs::read_dir(arg)
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect();
        files.sort();
        return files
            .into_iter()
            .filter(|p| p.extension().is_some_and(|x| x == "ofn"))
            .map(|p| {
                (
                    p.file_stem().unwrap().to_string_lossy().into(),
                    p,
                    "ofn".into(),
                )
            })
            .collect();
    }
    let manifest = read_manifest();
    let entries = manifest["entries"].as_array().unwrap();
    entries
        .iter()
        .filter(|e| {
            e["id"].as_str().unwrap().starts_with(arg) && e["root"].as_str() == Some("data")
        })
        .map(|e| {
            let p = e["path"].as_str().unwrap();
            let format = e["format"].as_str().unwrap_or_else(|| format_of(p));
            (
                e["id"].as_str().unwrap().into(),
                resolve(&manifest, "data", p),
                format.into(),
            )
        })
        .collect()
}

fn main() {
    let arg = std::env::args().nth(1).unwrap_or_default();
    for (id, path, format) in inputs(&arg) {
        match common::load_checked(&path, &format) {
            Err(m) => println!("{id}\tfail\t\t\t\t\t\t{}", m.replace(['\t', '\n'], " ")),
            Ok(pellet::syntax::Read {
                ontology: o,
                complete,
            }) => {
                let v = |p| check(&o, p);
                let (dl, el, ql, rl) = (
                    v(Profile::OWL2DL),
                    v(Profile::EL),
                    v(Profile::QL),
                    v(Profile::RL),
                );
                // The gate is whatever makes GoldStandardAdapter decline: load warnings or the classifier.
                let (gate, why) = match GoldStandardAdapter::default().classify(&o) {
                    Ok(_) => (1, String::new()),
                    Err(u) => (0, u.0),
                };
                let first = |r: &horned_profile::ProfileReport<RcStr>| {
                    r.violations()
                        .first()
                        .map(|x| format!("{x:?}"))
                        .unwrap_or_default()
                };
                println!(
                    "{id}\t{}\t{}\t{}\t{}\t{}\t{gate}\t{}\t{}\t{}",
                    if complete { "ok" } else { "incomplete" },
                    dl.is_conformant() as u8,
                    el.is_conformant() as u8,
                    ql.is_conformant() as u8,
                    rl.is_conformant() as u8,
                    flat(&why),
                    flat(&first(&el)),
                    flat(&first(&dl))
                );
            }
        }
    }
}

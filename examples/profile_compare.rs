//! Dumps, for every corpus manifest entry with a file, horned-profile's DL/EL/QL/RL verdicts and
//! pellet-rs's EL gate verdict, as TSV on stdout (one load per ontology, classification only to see whether pellet-rs declines):
//!   id TAB load TAB dl TAB el TAB ql TAB rl TAB gate TAB gate-reason TAB first-EL-violation TAB first-DL-violation
//! `load` is `ok`, `incomplete` (RDF parse dropped triples) or `fail`. Verdicts are 1/0.
//! Compared with Pellet's verdicts (oracle/run_profiles.sh) by `docs/reports/horned-profile-vs-pellet.md`.
//! Usage: cargo run --release --example profile_compare [ID_PREFIX | DIRECTORY_OF_OFN_FILES]
#[path = "../tests/common/mod.rs"]
mod common;

use common::{format_of, read_manifest, resolve};
use horned_owl::io::{rdf, RDFParserConfiguration};
use horned_owl::model::{RcAnnotatedComponent, RcStr};
use horned_profile::{check, Profile};
use pellet::reasoner::{Ontology, PelletReasoner, Reasoner};
use std::fs::File;
use std::io::BufReader;
use std::path::Path;

/// Like `common::load` but also says whether the RDF parse was complete.
fn read(path: &Path, format: &str) -> Result<(Ontology, bool), String> {
    if format != "rdf_xml" {
        return common::load(path, format).map(|o| (o, true));
    }
    let mut r = BufReader::new(File::open(path).map_err(|e| e.to_string())?);
    let c = RDFParserConfiguration::<RcStr>::default();
    let (o, inc) = rdf::reader::read::<_, RcAnnotatedComponent, _, _>(&mut r, c)
        .map_err(|e| e.to_string())?;
    Ok((o.into(), inc.is_complete()))
}

/// One line, at most 300 characters.
fn flat(s: &str) -> String {
    s.chars().take(300).collect::<String>().replace(['\t', '\n'], " ")
}

/// The ontologies to check: the `.ofn` files of a directory if the argument is one, else the
/// manifest entries whose id starts with the argument.
fn inputs(arg: &str) -> Vec<(String, std::path::PathBuf, String)> {
    if Path::new(arg).is_dir() {
        let mut files: Vec<_> = std::fs::read_dir(arg).unwrap().map(|e| e.unwrap().path()).collect();
        files.sort();
        return files
            .into_iter()
            .filter(|p| p.extension().is_some_and(|x| x == "ofn"))
            .map(|p| (p.file_stem().unwrap().to_string_lossy().into(), p, "ofn".into()))
            .collect();
    }
    let manifest = read_manifest();
    let entries = manifest["entries"].as_array().unwrap();
    entries
        .iter()
        .filter(|e| e["id"].as_str().unwrap().starts_with(arg) && e["root"].as_str() == Some("data"))
        .map(|e| {
            let p = e["path"].as_str().unwrap();
            let format = e["format"].as_str().unwrap_or_else(|| format_of(p));
            (e["id"].as_str().unwrap().into(), resolve(&manifest, "data", p), format.into())
        })
        .collect()
}

fn main() {
    let arg = std::env::args().nth(1).unwrap_or_default();
    for (id, path, format) in inputs(&arg) {
        match read(&path, &format) {
            Err(m) => println!("{id}\tfail\t\t\t\t\t\t{}", m.replace(['\t', '\n'], " ")),
            Ok((o, complete)) => {
                let v = |p| check(&o, p);
                let (dl, el, ql, rl) = (v(Profile::OWL2DL), v(Profile::EL), v(Profile::QL), v(Profile::RL));
                // The gate is whatever makes PelletReasoner decline: load warnings or the classifier.
                let (gate, why) = match PelletReasoner.classify(&o) {
                    Ok(_) => (1, String::new()),
                    Err(u) => (0, u.0),
                };
                let first = |r: &horned_profile::ProfileReport<RcStr>| {
                    r.violations().first().map(|x| format!("{x:?}")).unwrap_or_default()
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

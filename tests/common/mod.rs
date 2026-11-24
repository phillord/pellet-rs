//! Corpus manifest access shared by the integration tests.
#![allow(dead_code)]

pub mod conclusion;
pub mod runner;

use std::path::{Path, PathBuf};

use pellet::reasoner::Ontology;
use pellet::syntax::{read_file, read_file_lenient, Read, Syntax};
use serde_json::Value;

/// `SubClassOf(:C0 :C1) SubClassOf(:C1 :C2) ...` in functional syntax: a chain of `n` classes.
pub fn chain_axioms(n: usize) -> String {
    (1..n)
        .map(|i| format!("SubClassOf(:C{} :C{i})", i - 1))
        .collect::<Vec<_>>()
        .join("\n")
}

/// A number from the environment variable `name`, or `default` if unset or not a number.
pub fn env_u64(name: &str, default: u64) -> u64 {
    std::env::var(name)
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(default)
}

/// Whether `id` is selected by the comma-separated list in environment variable `var`
/// (everything is, if it is unset).
pub fn selected(var: &str, id: &str) -> bool {
    std::env::var(var).map_or(true, |only| only.split(',').any(|i| i == id))
}

pub fn corpus_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("corpus")
}

pub fn read_manifest() -> Value {
    serde_json::from_slice(&std::fs::read(corpus_dir().join("manifest.json")).unwrap()).unwrap()
}

/// Resolve a manifest path against its named root (`env` override, else `default`).
pub fn resolve(manifest: &Value, root: &str, path: &str) -> PathBuf {
    let r = &manifest["roots"][root];
    let base = r["env"]
        .as_str()
        .and_then(|v| std::env::var(v).ok())
        .unwrap_or_else(|| r["default"].as_str().unwrap().to_string());
    corpus_dir().join(base).join(path)
}

/// Companion files (expected results) are in the format their extension suggests.
pub fn format_of(path: &str) -> &'static str {
    if path.ends_with(".ofn") {
        "ofn"
    } else if path.ends_with(".owl") {
        "rdf_xml"
    } else {
        "owl_xml"
    }
}

fn syntax_of(format: &str) -> Result<Syntax, String> {
    match format {
        "ofn" => Ok(Syntax::Ofn),
        "owl_xml" => Ok(Syntax::Owx),
        "omn" => Ok(Syntax::Omn),
        "rdf_xml" => Ok(Syntax::Rdf),
        f => Err(format!("unsupported format {f}")),
    }
}

/// Load a file in the given manifest format; an incomplete RDF parse is an error.
pub fn load(path: &Path, format: &str) -> Result<Ontology, String> {
    read_file(path, syntax_of(format)?)
}

/// As [`load`], but an incomplete RDF parse is reported in the result, not refused.
pub fn load_checked(path: &Path, format: &str) -> Result<Read, String> {
    read_file_lenient(path, syntax_of(format)?)
}

/// Load `path` together with its `owl:imports` closure (the view the Pellet gold standard has). Imports resolve
/// only through `data/imports/catalog.xml`, made by `corpus/fetch_imports.py`; nothing is fetched.
/// An incomplete RDF parse is an error.
pub fn load_with_imports(path: &Path) -> Result<Ontology, String> {
    load_with_imports_checked(path)?.require_complete(path)
}

/// As [`load_with_imports`], but an incomplete RDF parse is reported in the result, not refused.
pub fn load_with_imports_checked(path: &Path) -> Result<Read, String> {
    let catalog = corpus_dir().join("data/imports/catalog.xml");
    pellet::imports::load_with_imports_lenient(path, &catalog)
        .map_err(|e| format!("{e} (run corpus/fetch_imports.py)"))
}

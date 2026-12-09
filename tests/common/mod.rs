//! Corpus manifest access shared by the integration tests.
#![allow(dead_code)]

pub mod conclusion;
pub mod runner;

use std::io::Write;
use std::path::{Path, PathBuf};

use horned_owl::io::{ofn, ParserConfiguration};
use horned_owl::model::{Build, ForIRI};
use horned_owl::ontology::set::SetOntology;
use pellet::reasoner::Ontology;
use pellet::syntax::{read_file, read_file_lenient, Read, Syntax};
use serde_json::Value;

/// What `:` stands for in the ontologies of [`parse`].
pub const NS: &str = "http://example.org/t#";

/// The ontology `<http://example.org/t>` with the axioms `body`, in functional syntax, with `:`
/// bound to [`NS`] and `owl:`, `rdf:`, `rdfs:` and `xsd:` to their usual namespaces.
pub fn parse(body: &str) -> Ontology {
    parse_as(body)
}

/// [`parse`] with another IRI representation.
pub fn parse_as<A: ForIRI>(body: &str) -> SetOntology<A> {
    let text = format!(
        "Prefix(:=<{NS}>)\n\
         Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
         Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\n\
         Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\n\
         Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
         Ontology(<http://example.org/t>\n{body}\n)"
    );
    ofn::reader::read(
        &mut text.as_bytes(),
        ParserConfiguration::new(Build::<A>::new()),
    )
    .unwrap()
    .0
}

/// The ontology `gold-standard/<name>.ofn`.
pub fn repro(name: &str) -> Ontology {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("gold-standard")
        .join(format!("{name}.ofn"));
    load(&path, "ofn").unwrap()
}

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

/// `rel` (relative to the crate) as it is in this checkout, else in a sibling `main` worktree.
/// Derived data is gitignored, so a feature worktree (`pellet-rs/feature/<name>`) has none of its own;
/// the nearest ancestor with a `main/<rel>` is the main worktree of the same bare-style repo.
fn in_this_or_main_worktree(rel: &str) -> PathBuf {
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    let own = here.join(rel);
    if own.exists() {
        return own;
    }
    here.ancestors()
        .map(|a| a.join("main").join(rel))
        .find(|p| p.exists())
        .unwrap_or(own)
}

/// The derived corpus data (`corpus/data`): `PELLET_CORPUS_DATA`, else this checkout's, else main's.
pub fn corpus_data_dir() -> PathBuf {
    std::env::var_os("PELLET_CORPUS_DATA")
        .map(PathBuf::from)
        .unwrap_or_else(|| in_this_or_main_worktree("corpus/data"))
}

/// The W3C conformance data directory (`conformance/data`): this checkout's, else main's.
pub fn conformance_data_dir() -> PathBuf {
    in_this_or_main_worktree("conformance/data")
}

/// The whelk-rs fixtures: `WHELK_RS_FIXTURES`, else the manifest default relative to `corpus/`,
/// else `whelk-rs/master` beside the nearest ancestor that has one (a feature worktree is deeper).
fn whelk_fixtures_dir(default: &str) -> PathBuf {
    if let Some(v) = std::env::var_os("WHELK_RS_FIXTURES") {
        return PathBuf::from(v);
    }
    let own = corpus_dir().join(default);
    if own.exists() {
        return own;
    }
    let tail = "whelk-rs/master/src/data/inference-tests";
    corpus_dir()
        .ancestors()
        .map(|a| a.join(tail))
        .find(|p| p.exists())
        .unwrap_or(own)
}

/// Resolve a manifest path against its named root (`env` override, else `default`).
pub fn resolve(manifest: &Value, root: &str, path: &str) -> PathBuf {
    let r = &manifest["roots"][root];
    let default = r["default"].as_str().unwrap();
    match root {
        "data" => corpus_data_dir().join(path),
        "whelk" => whelk_fixtures_dir(default).join(path),
        _ => {
            let base = r["env"]
                .as_str()
                .and_then(|v| std::env::var(v).ok())
                .unwrap_or_else(|| default.to_string());
            corpus_dir().join(base).join(path)
        }
    }
}

/// The corpus data and whelk fixtures, which the corpus tests need. Panics with the places looked
/// at and the way to supply them, rather than letting a test pass or half-fail without them.
pub fn require_corpus(manifest: &Value) -> PathBuf {
    let data = corpus_data_dir();
    assert!(
        data.exists(),
        "corpus data missing at {}: run corpus/build_manifest.py in the main worktree, or set PELLET_CORPUS_DATA",
        data.display()
    );
    let whelk = resolve(manifest, "whelk", "");
    assert!(
        whelk.exists(),
        "whelk-rs fixtures missing at {}: set WHELK_RS_FIXTURES to whelk-rs/master/src/data/inference-tests",
        whelk.display()
    );
    data
}

/// For the integration tests, which need data the repository does not carry: true, after saying
/// so, if `PELLET_SKIP_CORPUS` is set, as it is in CI. Without it such a test fails when its data
/// is missing.
pub fn skip_corpus_test() -> bool {
    let skip = std::env::var_os("PELLET_SKIP_CORPUS").is_some();
    if skip {
        // Written to stderr directly, as the test harness hides `eprintln!` of a passing test.
        let thread = std::thread::current();
        let name = thread.name().unwrap_or("test");
        let _ = writeln!(std::io::stderr(), "{name}: SKIPPED (PELLET_SKIP_CORPUS)");
    }
    skip
}

/// For the opt-in full runs: `None` (after saying why) unless `var` is set; then the data is required.
pub fn opt_in_corpus(var: &str, manifest: &Value) -> Option<PathBuf> {
    if std::env::var(var).is_err() {
        eprintln!("skipping: set {var}=1 to run (needs the corpus data)");
        return None;
    }
    Some(require_corpus(manifest))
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
    let catalog = corpus_data_dir().join("imports/catalog.xml");
    pellet::imports::load_with_imports_lenient(path, &catalog)
        .map_err(|e| format!("{e} (run corpus/fetch_imports.py)"))
}

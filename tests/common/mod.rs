//! Corpus manifest access shared by the integration tests.
#![allow(dead_code)]

pub mod runner;

use std::fs::File;
use std::io::BufReader;
use std::path::{Path, PathBuf};

use std::rc::Rc;

use horned_catalog::Catalog;
use horned_owl::io::closure_reader;
use horned_owl::io::rdf::reader::ConcreteRcRDFOntology;
use horned_owl::io::{ofn, omn, owx, rdf, ParserConfiguration, RDFParserConfiguration};
use horned_owl::model::{Build, Component, MutableOntology, RcAnnotatedComponent, RcStr};
use horned_owl::ontology::set::SetOntology;
use horned_owl::resolve::path_to_file_iri;
use pellet::reasoner::Ontology;
use serde_json::Value;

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

/// Load a file in the given manifest format.
pub fn load(path: &Path, format: &str) -> Result<Ontology, String> {
    let mut r = BufReader::new(File::open(path).map_err(|e| e.to_string())?);
    let cfg = ParserConfiguration::<RcStr>::default();
    Ok(match format {
        "ofn" => ofn::reader::read(&mut r, cfg).map_err(|e| e.to_string())?.0,
        "owl_xml" => owx::reader::read(&mut r, cfg).map_err(|e| e.to_string())?.0,
        "omn" => omn::reader::read(r, cfg).map_err(|e| e.to_string())?.0,
        "rdf_xml" => {
            let c = RDFParserConfiguration::<RcStr>::default();
            let (o, inc) = rdf::reader::read::<_, RcAnnotatedComponent, _, _>(&mut r, c)
                .map_err(|e| e.to_string())?;
            if !inc.is_complete() {
                eprintln!(
                    "note: {}: incomplete RDF parse (some triples not mapped to axioms)",
                    path.display()
                );
            }
            o.into()
        }
        f => return Err(format!("unsupported format {f}")),
    })
}

/// Load `path` together with its `owl:imports` closure, merged into one ontology (the view the
/// Pellet oracle has). Imports resolve only through `data/imports/catalog.xml`, made by
/// `corpus/fetch_imports.py`; nothing is fetched, and an import missing from the catalog is an error.
pub fn load_with_imports(path: &Path) -> Result<Ontology, String> {
    let catalog = Catalog::from_path(corpus_dir().join("data/imports/catalog.xml"))
        .map_err(|e| format!("import catalog (run corpus/fetch_imports.py): {e}"))?;
    let build = Build::new_rc();
    let mut common = ParserConfiguration::new(&build);
    common.local_only = true;
    common.catalog = Some(Rc::new(catalog));
    let root = path_to_file_iri(&build, &path.canonicalize().map_err(|e| e.to_string())?);
    let closure: Vec<(ConcreteRcRDFOntology, _)> =
        closure_reader::read_to_closure(&root, common.into()).map_err(|e| e.to_string())?;
    let mut merged = Ontology::default();
    for (o, _incomplete) in closure {
        for ac in SetOntology::from(o) {
            // Each document's own identity is not part of the merged ontology's content.
            if !matches!(
                ac.component,
                Component::OntologyID(_) | Component::DocIRI(_)
            ) {
                merged.insert(ac);
            }
        }
    }
    Ok(merged)
}

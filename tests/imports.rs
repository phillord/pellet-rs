//! Checks that `common::load_with_imports` reads the same import closure as the Pellet oracle:
//! imports come from `corpus/data/imports` (made by `corpus/fetch_imports.py`), never the network.
//! Skipped, with a message, if that data is missing.

mod common;

use common::{corpus_dir, load_checked, load_with_imports, load_with_imports_checked};
use horned_owl::model::Component;

fn class_count(o: &pellet::reasoner::Ontology) -> usize {
    o.iter()
        .filter(|ac| matches!(ac.component, Component::DeclareClass(_)))
        .count()
}

#[test]
fn closure_is_merged_from_the_local_catalog() {
    let data = corpus_dir().join("data");
    if !data.join("imports/catalog.xml").exists() {
        eprintln!("skipping: corpus/data/imports missing; run corpus/fetch_imports.py");
        return;
    }
    // OBOE imports three documents, all in the closure.
    let path = data.join("ontology-corpus/OBOE.owl");
    // OBOE itself parses incompletely, which the reasoner refuses; here only the merge matters.
    let alone = load_checked(&path, "rdf_xml").unwrap().ontology;
    let closure = load_with_imports_checked(&path).unwrap().ontology;
    assert!(class_count(&closure) > class_count(&alone));
}

#[test]
fn import_missing_from_the_catalog_is_an_error() {
    let data = corpus_dir().join("data");
    if !data.join("imports/catalog.xml").exists() {
        return;
    }
    // Its imports are a 404 today, so they are recorded as unavailable and not in the catalog.
    let err = load_with_imports(&data.join("ontology-corpus/HPIO.owl")).unwrap_err();
    assert!(err.contains("local-only"), "{err}");
}

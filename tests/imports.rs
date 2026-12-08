//! Checks that `common::load_with_imports` reads the same import closure as the Pellet gold standard:
//! imports come from `corpus/data/imports` (made by `corpus/fetch_imports.py`), never the network.
//! Without that data they fail, unless `PELLET_SKIP_CORPUS` is set.

mod common;

use common::{
    corpus_data_dir, load_checked, load_with_imports, load_with_imports_checked, skip_corpus_test,
};
use horned_owl::model::Component;

fn class_count(o: &pellet::reasoner::Ontology) -> usize {
    o.iter()
        .filter(|ac| matches!(ac.component, Component::DeclareClass(_)))
        .count()
}

#[test]
fn closure_is_merged_from_the_local_catalog() {
    if skip_corpus_test() {
        return;
    }
    let data = corpus_data_dir();
    assert!(
        data.join("imports/catalog.xml").exists(),
        "{}/imports missing: run corpus/fetch_imports.py in the main worktree, or set PELLET_CORPUS_DATA",
        data.display()
    );
    // OBOE imports three documents, all in the closure.
    let path = data.join("ontology-corpus/OBOE.owl");
    // OBOE itself parses incompletely, which the reasoner refuses; here only the merge matters.
    let alone = load_checked(&path, "rdf_xml").unwrap().ontology;
    let closure = load_with_imports_checked(&path).unwrap().ontology;
    assert!(class_count(&closure) > class_count(&alone));
}

#[test]
fn import_missing_from_the_catalog_is_an_error() {
    if skip_corpus_test() {
        return;
    }
    let data = corpus_data_dir();
    assert!(
        data.join("imports/catalog.xml").exists(),
        "corpus data missing at {}",
        data.display()
    );
    // Its imports are a 404 today, so they are recorded as unavailable and not in the catalog.
    let err = load_with_imports(&data.join("ontology-corpus/HPIO.owl")).unwrap_err();
    assert!(err.contains("local-only"), "{err}");
}

#[test]
fn unparsable_import_is_named_in_the_error() {
    let dir = std::env::temp_dir().join(format!("pellet-bad-import-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let rdf = |body: &str| {
        format!(
            r#"<?xml version="1.0"?>
<rdf:RDF xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#"
         xmlns:owl="http://www.w3.org/2002/07/owl#"
         xmlns:rdfs="http://www.w3.org/2000/01/rdf-schema#">
{body}
</rdf:RDF>"#
        )
    };
    std::fs::write(
        dir.join("root.owl"),
        rdf(r#"<owl:Ontology rdf:about="http://example.org/root">
                 <owl:imports rdf:resource="http://example.org/bad"/></owl:Ontology>"#),
    )
    .unwrap();
    // A trailing space in an IRI, as in the FNS-H import of CHEBI_26195.
    std::fs::write(
        dir.join("bad.owl"),
        rdf(r#"<owl:Ontology rdf:about="http://example.org/bad"/>
               <owl:Class rdf:about="http://example.org/A">
                 <rdfs:subClassOf rdf:resource="http://example.org/B "/></owl:Class>"#),
    )
    .unwrap();
    std::fs::write(
        dir.join("catalog.xml"),
        r#"<?xml version="1.0"?>
<catalog xmlns="urn:oasis:names:tc:entity:xmlns:xml:catalog">
  <uri name="http://example.org/bad" uri="bad.owl"/>
</catalog>"#,
    )
    .unwrap();
    let err = pellet::imports::load_with_imports(&dir.join("root.owl"), &dir.join("catalog.xml"))
        .unwrap_err();
    std::fs::remove_dir_all(&dir).ok();
    assert!(err.contains("bad.owl"), "{err}");
    assert!(err.contains("B "), "{err}");
}

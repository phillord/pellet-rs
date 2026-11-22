//! Loading an ontology together with its `owl:imports` closure, merged into one ontology
//! (the view Pellet's OWL API loader gives the reasoner).
//!
//! Imports resolve only through an OASIS XML catalog (see `horned-catalog`); nothing is
//! fetched from the network, and an import the catalog does not map is an error.

use std::path::{Path, PathBuf};
use std::rc::Rc;

use horned_catalog::Catalog;
use horned_owl::io::closure_reader;
use horned_owl::io::rdf::reader::ConcreteRcRDFOntology;
use horned_owl::io::ParserConfiguration;
use horned_owl::model::{Build, Component, MutableOntology};
use horned_owl::ontology::set::SetOntology;
use horned_owl::resolve::path_to_file_iri;

use crate::reasoner::Ontology;
use crate::syntax::Read;

/// Load `path` with its import closure, resolved through the catalog file `catalog`, into one
/// ontology. The syntax of each document is chosen by horned-owl's closure reader.
/// An incomplete RDF parse of any document in the closure is an error.
pub fn load_with_imports(path: &Path, catalog: &Path) -> Result<Ontology, String> {
    load_with_imports_lenient(path, catalog)?.require_complete(path)
}

/// As [`load_with_imports`], but an incomplete RDF parse is reported in [`Read::complete`]
/// instead. For tools that inspect partial ontologies; do not classify one.
pub fn load_with_imports_lenient(path: &Path, catalog: &Path) -> Result<Read, String> {
    closure_unnamed(path, catalog).map_err(|e| format!("{}: {e}", path.display()))
}

fn closure_unnamed(path: &Path, catalog_path: &Path) -> Result<Read, String> {
    let catalog = Catalog::from_path(catalog_path)
        .map_err(|e| format!("import catalog {}: {e}", catalog_path.display()))?;
    let build = Build::new_rc();
    let mut common = ParserConfiguration::new(&build);
    common.local_only = true;
    common.catalog = Some(Rc::new(catalog));
    let root = path_to_file_iri(&build, &path.canonicalize().map_err(|e| e.to_string())?);
    let closure: Vec<(ConcreteRcRDFOntology, _)> =
        closure_reader::read_to_closure(&root, common.into()).map_err(|e| {
            let msg = e.to_string();
            match failing_document(path, catalog_path, &msg) {
                Some(doc) => format!("in {}: {msg}", doc.display()),
                None => msg,
            }
        })?;
    let mut merged = Ontology::default();
    let mut complete = true;
    for (o, incomplete) in closure {
        complete &= incomplete.is_complete();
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
    Ok(Read {
        ontology: merged,
        complete,
    })
}

/// Which document of the closure made the closure reader fail with `message`. horned-owl's
/// error does not say, so on failure only: parse each document the catalog maps, and the root,
/// by itself, with no catalog (its own imports then fail differently), and name the first
/// whose own parse gives the same message. `None` if there is no such document, for example
/// when the failure came from resolving an import and not from parsing one.
fn failing_document(root: &Path, catalog: &Path, message: &str) -> Option<PathBuf> {
    let dir = catalog.parent().unwrap_or(Path::new("."));
    let xml = std::fs::read_to_string(catalog).unwrap_or_default();
    // The `uri` attribute of the catalog's `uri` and `system` entries.
    let mapped = xml
        .split(" uri=\"")
        .skip(1)
        .filter_map(|rest| rest.split('"').next())
        .map(|target| dir.join(target));
    // The root last: parsed alone it may still find siblings of itself on disk as imports.
    mapped
        .chain(std::iter::once(root.to_path_buf()))
        .find(|doc| parse_alone(doc).is_some_and(|m| m == message))
}

/// The error message of parsing `doc` alone, without resolving its imports.
fn parse_alone(doc: &Path) -> Option<String> {
    let build = Build::new_rc();
    let mut common = ParserConfiguration::new(&build);
    common.local_only = true;
    let iri = path_to_file_iri(&build, &doc.canonicalize().ok()?);
    let result: Result<Vec<(ConcreteRcRDFOntology, _)>, _> =
        closure_reader::read_to_closure(&iri, common.into());
    result.err().map(|e| e.to_string())
}

//! Checks that every entry in `corpus/manifest.json` exists and loads with horned-owl.
//!
//! The data under `corpus/data/` is derived: run `corpus/build_manifest.py` first
//! (see `corpus/README.md`). The test is skipped, with a message, if it is missing.
//! Set `CORPUS_FULL=1` to also load the large ontology-corpus entries.

use std::fs::File;
use std::io::BufReader;
use std::path::{Path, PathBuf};

use horned_owl::io::{ofn, omn, owx, rdf, ParserConfiguration, RDFParserConfiguration};
use horned_owl::model::{RcAnnotatedComponent, RcStr};
use horned_owl::ontology::set::SetOntology;
use serde_json::Value;

type Onto = SetOntology<RcStr>;

fn corpus_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("corpus")
}

/// Resolve a manifest path against its named root (`env` override, else `default`).
fn resolve(manifest: &Value, root: &str, path: &str) -> PathBuf {
    let r = &manifest["roots"][root];
    let base = r["env"]
        .as_str()
        .and_then(|v| std::env::var(v).ok())
        .unwrap_or_else(|| r["default"].as_str().unwrap().to_string());
    corpus_dir().join(base).join(path)
}

/// Load a file in the given manifest format; returns the axiom count.
fn load(path: &Path, format: &str) -> Result<usize, String> {
    let mut r = BufReader::new(File::open(path).map_err(|e| e.to_string())?);
    let cfg = ParserConfiguration::<RcStr>::default();
    let o: Onto = match format {
        "ofn" => ofn::reader::read(&mut r, cfg).map_err(|e| e.to_string())?.0,
        "owl_xml" => owx::reader::read(&mut r, cfg).map_err(|e| e.to_string())?.0,
        "omn" => omn::reader::read(r, cfg).map_err(|e| e.to_string())?.0,
        "rdf_xml" => {
            let c = RDFParserConfiguration::<RcStr>::default();
            let (o, inc) = rdf::reader::read::<_, RcAnnotatedComponent, _, _>(&mut r, c)
                .map_err(|e| e.to_string())?;
            if !inc.is_complete() {
                eprintln!("note: {}: incomplete RDF parse (some triples not mapped to axioms)", path.display());
            }
            o.into()
        }
        f => return Err(format!("unsupported format {f}")),
    };
    Ok(o.iter().count())
}

#[test]
fn manifest_entries_load() {
    let manifest: Value =
        serde_json::from_slice(&std::fs::read(corpus_dir().join("manifest.json")).unwrap()).unwrap();
    if !corpus_dir().join("data").exists() {
        eprintln!("skipping: corpus/data missing; run corpus/build_manifest.py");
        return;
    }
    let full = std::env::var("CORPUS_FULL").is_ok();
    let mut failures = Vec::new();
    let (mut loaded, mut skipped) = (0, 0);
    for e in manifest["entries"].as_array().unwrap() {
        let id = e["id"].as_str().unwrap();
        if !full && id.starts_with("corpus/") {
            skipped += 1;
            continue;
        }
        let root = e["root"].as_str().unwrap();
        let mut files = vec![(e["path"].as_str().unwrap(), e["format"].as_str().unwrap())];
        // Expected-result companion files are in the same format family as the data root.
        for key in ["entailed", "not_entailed", "conclusion", "non_conclusion"] {
            if let Some(p) = e["expected"][key].as_str() {
                let fmt = if p.ends_with(".ofn") { "ofn" } else if p.ends_with(".owl") { "rdf_xml" } else { "owl_xml" };
                files.push((p, fmt));
            }
        }
        for (p, fmt) in files {
            let path = resolve(&manifest, root, p);
            if !path.exists() {
                failures.push(format!("{id}: missing {}", path.display()));
            } else if let Err(err) = load(&path, fmt) {
                failures.push(format!("{id}: {p}: {err}"));
            } else {
                loaded += 1;
            }
        }
    }
    eprintln!("loaded {loaded} files, skipped {skipped} corpus entries");
    assert!(failures.is_empty(), "{} failures:\n{}", failures.len(), failures.join("\n"));
}

//! Checks that every entry in `corpus/manifest.json` exists and loads with horned-owl (an incomplete RDF parse still counts as loaded; the reasoner refuses it).
//!
//! The data under `corpus/data/` is derived: run `corpus/build_manifest.py` first
//! (see `corpus/README.md`). The test is skipped, with a message, if it is missing.
//! Set `CORPUS_FULL=1` to also load the large ontology-corpus entries.

mod common;

use common::{corpus_dir, format_of, load_checked, read_manifest, resolve};

#[test]
fn manifest_entries_load() {
    let manifest = read_manifest();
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
                files.push((p, format_of(p)));
            }
        }
        for (p, fmt) in files {
            let path = resolve(&manifest, root, p);
            if !path.exists() {
                failures.push(format!("{id}: missing {}", path.display()));
            } else if let Err(err) = load_checked(&path, fmt) {
                failures.push(format!("{id}: {p}: {err}"));
            } else {
                loaded += 1;
            }
        }
    }
    eprintln!("loaded {loaded} files, skipped {skipped} corpus entries");
    assert!(
        failures.is_empty(),
        "{} failures:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

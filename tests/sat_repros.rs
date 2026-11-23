//! Ontologies from `oracle/sat-repros` that once made the tableau slow, with the answers Pellet
//! and HermiT give.

use horned_owl::io::{ofn, ParserConfiguration};
use horned_owl::model::RcStr;
use pellet::kb::load::load;
use pellet::reasoner::Ontology;

fn consistent(file: &str) -> bool {
    let path = format!("{}/oracle/sat-repros/{file}", env!("CARGO_MANIFEST_DIR"));
    let text = std::fs::read_to_string(path).unwrap();
    let cfg = ParserConfiguration::<RcStr>::default();
    let (ontology, _): (Ontology, _) = ofn::reader::read(&mut text.as_bytes(), cfg).unwrap();
    let loaded = load(&ontology);
    assert!(loaded.warnings.is_empty());
    let mut kb = loaded.kb;
    kb.is_consistent().unwrap()
}

/// Pellet answers at once (about 40 clashes), because it tries the disjuncts in the order of
/// their ATerm hash codes and absorbs the domain axioms; with the disjuncts in the order of
/// their ids the tableau backtracked for minutes (TASK-127).
#[test]
fn card_454_is_inconsistent_quickly() {
    assert!(!consistent("slow-card-454.ofn"));
}

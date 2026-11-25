//! Ontologies from `gold-standard/sat-repros` that once made the tableau slow, with the answers Pellet
//! and HermiT give.

use horned_owl::io::{ofn, ParserConfiguration};
use horned_owl::model::RcStr;
use pellet::kb::load::load;
use pellet::reasoner::Ontology;

/// Answer of `consistent`, or None if it takes longer than `limit` (a search that does not end
/// must not hang the test run; the worker thread is left behind).
fn consistent_within(file: &'static str, limit: std::time::Duration) -> Option<bool> {
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let _ = tx.send(consistent(file));
    });
    rx.recv_timeout(limit).ok()
}

fn consistent(file: &str) -> bool {
    let path = format!(
        "{}/gold-standard/sat-repros/{file}",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(path).unwrap();
    let cfg = ParserConfiguration::<RcStr>::default();
    let (ontology, _): (Ontology, _) = ofn::reader::read(&mut text.as_bytes(), cfg).unwrap();
    let loaded = load(&ontology);
    assert!(loaded.warnings.is_empty());
    let mut kb = loaded.kb;
    kb.is_consistent().unwrap()
}

/// Found by `random_alc.py ... shoiq` (TASK-19): an ontology with no individual and a TBox with no model
/// (`Top subClassOf C2 or C4`, both unsatisfiable because `C0` needs three different `r1`-neighbours
/// out of the two nominals `{i1, i2}`). The consistency check must test `Top` at a node of its own;
/// with no node at all it called the ontology consistent. Pellet and hermit-rs: inconsistent.
#[test]
fn a_tbox_with_no_model_is_inconsistent_with_no_individuals() {
    assert!(!consistent("nominal-empty-consistency.ofn"));
}

/// Found by `random_alc.py ... shoiq` (TASK-19): the individual `i0` is only named inside a class
/// expression, but is an element every axiom holds for. `r0` is a symmetric functional role, so
/// `i0` needs an `r0`-successor that is not `i0` whose only `r0`-successor is `i0`; that one then
/// has none to satisfy `not all(r0, {i0})`. Pellet and hermit-rs: inconsistent.
#[test]
fn an_individual_named_only_in_a_class_expression_is_an_element() {
    assert!(!consistent("nominal-only-in-a-class-expression.ofn"));
}

/// Pellet answers at once (about 40 clashes), because it tries the disjuncts in the order of
/// their ATerm hash codes and absorbs the domain axioms; with the disjuncts in the order of
/// their ids the tableau backtracked for minutes (TASK-127).
#[test]
fn card_454_is_inconsistent_quickly() {
    assert!(!consistent("slow-card-454.ofn"));
}

/// `Reflexive(r0)` and `Self(r0) subClassOf some(r1-, C1)`: every node is a `Self(r0)` or fails
/// the axiom's other disjunct, so the model is an infinite chain that blocking cuts. Pellet calls
/// the ontology inconsistent (HermiT and pellet-rs: consistent). Pellet's clash of `not(self(r))`
/// with a self edge (`Individual.addType`) depends on the edge only, not on the `not(self(r))`
/// concept, so the disjunction that added it looks exhausted for no reason and the backjump goes
/// to the root (TASK-20; the dependency set here includes the concept).
#[test]
fn a_reflexive_role_and_a_self_axiom_are_consistent() {
    assert!(consistent("pellet-self-clash-ds.ofn"));
}

/// Found by `random_alc.py` in card mode (card-079, 12 axioms in `slow-card-079.ofn`, which
/// Pellet and pellet-rs both leave unanswered after 30 s); these six axioms are what is left
/// when the others are dropped. The ontology is consistent. The search ends, after millions of
/// clashes (up to 140 nodes and 80 open branches at once), 9 s in a release build and Pellet
/// takes about as long: it is slow, not a loop (TASK-137). Release builds only.
#[test]
#[cfg_attr(debug_assertions, ignore = "too slow without optimisation")]
fn card_079_minimised_is_consistent_within_a_minute() {
    let limit = std::time::Duration::from_secs(60);
    assert_eq!(
        consistent_within("slow-card-079-min.ofn", limit),
        Some(true)
    );
}

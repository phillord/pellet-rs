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
    load_kb(file).is_consistent().unwrap()
}

fn load_kb(file: &str) -> pellet::kb::KnowledgeBase<RcStr> {
    let path = format!(
        "{}/gold-standard/sat-repros/{file}",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(path).unwrap();
    let cfg = ParserConfiguration::<RcStr>::default();
    let (ontology, _): (Ontology, _) = ofn::reader::read(&mut text.as_bytes(), cfg).unwrap();
    let loaded = load(&ontology);
    assert!(loaded.warnings.is_empty());
    loaded.kb
}

/// The names (after `#`) of the unsatisfiable classes of `file`, sorted.
fn unsat_classes(file: &str) -> Vec<String> {
    let mut kb = load_kb(file);
    let classes: Vec<_> = kb
        .classes()
        .map(|(id, iri)| (id, iri.to_string()))
        .collect();
    let mut out: Vec<String> = classes
        .into_iter()
        .filter(|(id, _)| {
            let term = kb.terms.class(*id);
            !kb.is_satisfiable(term).unwrap()
        })
        .map(|(_, iri)| iri.rsplit('#').next().unwrap().to_string())
        .collect();
    out.sort();
    out
}

/// TASK-150. A `DisjointClasses` whose operands are one class expression once written (or
/// normalised) the same way says the class is disjoint with itself. The answers are Pellet's
/// (`gold-standard/sat_crosscheck.sh`); operands that repeat as a set (`A B A`) are one operand,
/// and `DisjointUnion` with a repeated operand makes nothing unsatisfiable.
#[test]
fn disjoint_classes_with_equal_operands() {
    assert_eq!(unsat_classes("disjoint-equal-named-operands.ofn"), ["A"]);
    assert_eq!(unsat_classes("disjoint-equal-or-operands.ofn"), ["A", "C"]);
    assert!(unsat_classes("disjoint-three-operands-two-equal.ofn").is_empty());
    assert!(unsat_classes("disjoint-union-equal-operands.ofn").is_empty());
    assert_eq!(
        unsat_classes("equivalent-disjoint-equal-complex.ofn"),
        ["D"]
    );
    // `A` and `not(not(A))` are two operands that are one term: still disjoint.
    assert_eq!(unsat_classes("disjoint-equal-after-normalising.ofn"), ["A"]);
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

/// TASK-143. The EL classifier panicked (`every sub-term of a concept has a concept`) when the
/// range of `q` rewrote the filler `some(q, C)` and a predecessor then asked for the existential
/// over the rewritten filler. Pellet's answer: A is a D, since the range makes the two fillers equal.
#[test]
fn el_existential_over_a_filler_rewritten_by_a_range() {
    use horned_owl::model::Build;
    let path = format!(
        "{}/gold-standard/sat-repros/el-range-rewritten-filler.ofn",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(path).unwrap();
    let cfg = ParserConfiguration::<RcStr>::default();
    let (ontology, _): (Ontology, _) = ofn::reader::read(&mut text.as_bytes(), cfg).unwrap();
    let hierarchy = pellet::api::classify(&ontology).unwrap();
    let build = Build::<RcStr>::new();
    let class = |name: &str| build.iri(format!("http://example.org/t#{name}"));
    assert!(hierarchy.is_subclass_of(&class("A"), &class("D")));
    assert!(!hierarchy.is_subclass_of(&class("D"), &class("A")));
}

/// TASK-141. Pellet forces a role to be simple when it is in a number restriction or `Self`, or
/// functional, inverse-functional, irreflexive, asymmetric or disjoint, and so is each of its
/// sub-roles; it then ignores the transitivity and chains of that role (the warning "Ignoring
/// transitivity and/or complex subproperty axioms"). In each file `A` is unsatisfiable only if
/// `r` is transitive (or `s o t` is a sub-role chain of `r`). The answers are Pellet's
/// (`gold-standard/sat_crosscheck.sh`).
#[test]
fn a_forced_simple_role_loses_its_transitivity_and_chains() {
    for what in [
        "transitive-card",
        "transitive-card-q",
        "transitive-self",
        "transitive-functional",
        "transitive-invfunctional",
        "transitive-irreflexive",
        "transitive-asymmetric",
        "transitive-disjoint",
        // `r` is below a functional role, so forced simple
        "transitive-superrole-forced",
        "transitive-forced-subrole-of-plain",
        "chain-card",
        "chain-self",
        "chain-functional",
        "chain-irreflexive",
        "chain-asymmetric",
        "chain-disjoint",
        "chain-subrole-forced",
    ] {
        let file = format!("forced-simple-{what}.ofn");
        assert!(unsat_classes(&file).is_empty(), "{file}");
    }
}

/// TASK-141. The same roles when only a sub-role (not `r` itself) is forced simple, and with no
/// forcing at all: `r` keeps its transitivity or chain, so `A` is unsatisfiable (as in Pellet).
#[test]
fn a_role_keeps_its_transitivity_unless_it_is_forced_simple() {
    for what in [
        "transitive",
        "transitive-subrole-forced",
        "chain-plain",
        "chain-over-forced-sub",
    ] {
        let file = format!("forced-simple-{what}.ofn");
        assert_eq!(unsat_classes(&file), ["A"], "{file}");
    }
}

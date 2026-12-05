//! Ontologies from `gold-standard/sat-repros` that once made the tableau slow, with the answers Pellet
//! and HermiT give.

mod common;

use horned_owl::model::RcStr;
use pellet::kb::load::load;
use pellet::reasoner::{GoldStandardAdapter, Reasoner};
use pellet::terms::RoleExpr;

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
    load_kb_lazy_from(file, 1)
}

/// `file` with domains that wait for their filler from `lazy_domains_min` of them on.
fn load_kb_lazy_from(file: &str, lazy_domains_min: usize) -> pellet::kb::KnowledgeBase<RcStr> {
    let ontology = common::repro(&format!("sat-repros/{}", file.trim_end_matches(".ofn")));
    let loaded = load(&ontology);
    assert!(loaded.warnings.is_empty());
    let mut kb = loaded.kb;
    // Domains that wait for their filler whenever there are any (TASK-188), so that the
    // repros of the lazy domains test them.
    kb.lazy_domains_min = lazy_domains_min;
    kb
}

/// The names (after `#`) of the unsatisfiable classes of `file`, sorted.
fn unsat_classes(file: &str) -> Vec<String> {
    unsat_classes_of(load_kb(file))
}

/// The term of the class `name` of the repros' namespace.
fn repro_class(kb: &mut pellet::kb::KnowledgeBase<RcStr>, name: &str) -> pellet::terms::TermId {
    let iri = horned_owl::model::Build::<RcStr>::new().iri(format!("http://example.org/t#{name}"));
    let id = kb.class(&iri);
    kb.terms.class(id)
}

fn unsat_classes_of(mut kb: pellet::kb::KnowledgeBase<RcStr>) -> Vec<String> {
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

/// TASK-173. The choose rule goes over the `r`-neighbours of a node with a maximum restriction
/// and opens a branch for each; an earlier branch can merge nodes (a functional super-role) and so
/// prune a neighbour later in the list, and the rule then added a type to the pruned node (a panic
/// found by `TRACING_RANDOM=15000`). `Q` is `not(A2)`, unsatisfiable here; HermiT agrees, Pellet
/// (`gold-standard/sat_crosscheck.sh`) times out on this ontology.
#[test]
fn choose_skips_neighbours_pruned_by_an_earlier_choice() {
    assert_eq!(unsat_classes("choose-on-pruned-neighbour.ofn"), ["Q"]);
}

/// TASK-252 (sroiq tracing seed 3). `r0` is functional and `r1` a symmetric sub-role of it, so a
/// node with a `r1`-neighbour has no other `r0`-neighbour. Blocking looked only at the maximum
/// restrictions in the blocker's label, not at functional roles, and blocked a node by one with
/// an `r0`-successor: the copy of that blocker would have given the parent a second `r0`-neighbour.
/// `A4` is unsatisfiable (so `A4 and not A2` is, HermiT agrees), but without the caches the
/// subsumption test found a model for `A4 and not A2`.
#[test]
fn blocking_counts_a_functional_role_as_a_maximum_restriction() {
    let mut kb = load_kb("subsumption-misses-unsat-uncached-sroiq.ofn");
    kb.set_options(pellet::Options {
        caching: false,
        ..Default::default()
    });
    let class = |kb: &mut pellet::kb::KnowledgeBase<RcStr>, name: &str| {
        let id = kb
            .classes()
            .find(|(_, iri)| iri.to_string().ends_with(name))
            .unwrap()
            .0;
        kb.terms.class(id)
    };
    let (a4, a2) = (class(&mut kb, "#A4"), class(&mut kb, "#A2"));
    assert!(!kb.is_satisfiable(a4).unwrap());
    assert!(kb.is_subclass_of(a4, a2).unwrap());
}

/// TASK-217, found by `option_crosscheck.py cache` on `shi` files. `r0` and
/// `r1` are inverse, `r1` is symmetric and transitive, so `C1 = all(r0, not(C1))` in a child sends
/// `all(r0, not(C1))` up to its parent, which sends it on to the child again and clashes. The
/// cache safety check looked only at the parent having the filler and took the cached model of
/// `C1` as safe: `C3` (below the unsatisfiable `C0`) was called satisfiable. Pellet, whose
/// check is the same, gets `C1` wrong the other way (calls it unsatisfiable); see deviations.md.
#[test]
fn cache_safety_sees_a_universal_go_up_over_a_transitive_role() {
    // The answers depend on what the consistency check (which `sat_dump` makes first) left in the cache.
    let mut kb = load_kb("cache-transitive-all-up.ofn");
    assert!(kb.is_consistent().unwrap());
    assert_eq!(unsat_classes_of(kb), ["C0", "C3"]);
}

/// TASK-217, found by `option_crosscheck.py cache` on `chaindr` files. The only inverse is a step of a
/// chain (`r1- o r1 o r1- <= r2`), which the expressivity does not count, so the cache safety
/// check was off: the cached model of `C1 = not(C2 or C0)` (which has `all(r2, ..)`) was used
/// below `r1`, where the chain gives it an `r2`-edge back to its parent. `C2` was called
/// satisfiable. Pellet gets `C2` right but calls `C1`, which is satisfiable, unsatisfiable.
#[test]
fn cache_safety_counts_an_inverse_in_a_chain() {
    let mut kb = load_kb("cache-chain-inverse.ofn");
    assert!(kb.is_consistent().unwrap());
    assert_eq!(unsat_classes_of(kb), ["C2"]);
}

/// The unsatisfiable classes of `file`, or None if that takes longer than `limit` (see
/// [`consistent_within`]).
fn unsat_classes_within(file: &'static str, limit: std::time::Duration) -> Option<Vec<String>> {
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let _ = tx.send(unsat_classes(file));
    });
    rx.recv_timeout(limit).ok()
}

/// TASK-199, the audit of rules that go on with a node an earlier merge pruned. `r1` is
/// functional (inverse functional and symmetric), so the minimum restriction's new `r0`-neighbours
/// are merged and the node itself is merged away while the rule still has restrictions to apply;
/// it then added an edge from the pruned node (a panic). Found by `random_alc.py ... shiqf`.
/// Nothing is unsatisfiable (HermiT and Pellet agree: `gold-standard/sat_crosscheck.sh`).
#[test]
fn min_rule_stops_at_a_node_merged_away() {
    assert!(unsat_classes("min-on-merged-node.ofn").is_empty());
}

/// TASK-199. An edge `r2` below the symmetric functional `r1` has the range `Self(r1)`; adding
/// the range to the target merged nodes and the domain or range still to be added went to a
/// pruned node (a panic). Found by `random_alc.py ... forced`.
#[test]
fn domain_and_range_skip_a_node_merged_away() {
    assert!(unsat_classes("domain-range-on-pruned-node.ofn").is_empty());
}

/// TASK-199. A rule that went on at a node merged away by its own merge made no progress and
/// never ended (the class tests after `consistent` did not return in 20 s); found by
/// `random_alc.py ... forced`, minimised.
#[test]
fn rules_stop_at_a_node_merged_away() {
    let limit = std::time::Duration::from_secs(60);
    assert_eq!(
        unsat_classes_within("merged-node-loop.ofn", limit),
        Some(vec![])
    );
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
/// their ATerm hash codes and absorbs the domain axioms; with the disjuncts in ascending id
/// order the tableau backtracked for minutes (TASK-127). Operands are ordered by descending id
/// (TASK-175), which is also fast.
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

/// TASK-294. The same clash of `not(self(r))` with individuals: Pellet calls each inconsistent,
/// but each has a model of one element (HermiT agrees). `not(self(r))` is tried at a node with a
/// self edge by the choose rule of a maximum with a `self(r)` filler (the first three, with the
/// self edge asserted, made by `some(t, self(s))` on an anonymous node, and inherited through
/// inverse and sub-roles) and by semantic branching after `min(3, r, self(r))` fails.
#[test]
fn a_maximum_over_a_self_restriction_is_consistent() {
    for file in [
        "pellet-self-max-self-filler.ofn",
        "pellet-self-max-successor.ofn",
        "pellet-self-max-inverse-sub-role.ofn",
        "pellet-self-semantic-branch.ofn",
    ] {
        assert!(consistent(file), "{file}");
    }
}

/// TASK-294, from `random_alc.py self`. Here Pellet misses what pellet-rs and HermiT find. A
/// self edge over `r` is one over its inverse, so the two `self` classes cannot be disjoint
/// without both being empty; and with `r` inverse-functional an `a` with `r(a, a)` cannot have
/// three successors over the inverse `s`.
#[test]
fn a_self_edge_is_one_over_the_inverse_role() {
    assert_eq!(
        unsat_classes("pellet-self-misses-disjoint-inverse-self.ofn"),
        ["C"]
    );
    assert!(!consistent("pellet-self-misses-inverse-functional-min.ofn"));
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
    let ontology = common::repro("sat-repros/el-range-rewritten-filler");
    let hierarchy = pellet::classify(&ontology).unwrap();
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

/// What the EL classifier says about `file` (an EL ontology): its unsatisfiable classes and the
/// entailed `(sub, super)` pairs, each class given by the name after `#`.
fn el_classification(file: &str) -> (Vec<String>, Vec<(String, String)>) {
    let ontology = common::repro(&format!("sat-repros/{}", file.trim_end_matches(".ofn")));
    let c = GoldStandardAdapter::default().classify(&ontology).unwrap();
    let short = |s: &String| s.rsplit(['#']).next().unwrap().to_string();
    (
        c.unsat.iter().map(short).collect(),
        c.subs.iter().map(|(a, b)| (short(a), short(b))).collect(),
    )
}

fn el_subsumes(file: &str, sub: &str, sup: &str) -> bool {
    el_classification(file)
        .1
        .contains(&(sub.to_string(), sup.to_string()))
}

/// TASK-156 (from el-pellet-differs-087 and -329). A reflexive role `r` gives every element an
/// `r`-edge to itself, so each concept `C` has `C subClassOf some(r, C)`, and the domain of `r`
/// and the existentials over `C` apply. Pellet's EL classifier only puts the range of `r` on
/// Top and misses all of this (the tableau, HermiT and a hand proof agree with us; Pellet's
/// tableau finds the unsatisfiable classes, so its `unsat` lines are right and its taxonomy,
/// which comes from the EL classifier, is not: it lists C3 below the unsatisfiable C0 without
/// making it unsatisfiable, and `isSatisfiable` after classifying answers from that taxonomy).
/// Deviation from Pellet's classification, on purpose.
#[test]
fn el_a_reflexive_role_gives_every_concept_a_self_edge() {
    // The domain of a reflexive role holds of everything.
    assert!(el_subsumes("el-reflexive-domain.ofn", "Thing", "D"));
    // 087: r1 is reflexive with domain `some(r1, C4)`, so every C0 has an r1-successor in C4 and,
    // r1 being below r0, an r0-successor in C4; it is also its own r1-successor in C0. Those are
    // the premises of the big axiom, so C0 is a C1 and a C3.
    let (unsat, _) = el_classification("el-reflexive-self-edge-087.ofn");
    assert!(unsat.is_empty());
    assert!(el_subsumes("el-reflexive-self-edge-087.ofn", "C0", "C1"));
    assert!(el_subsumes("el-reflexive-self-edge-087.ofn", "C0", "C3"));
    // 329: a C1 is a C3, so has an r1-successor in C3, which is its own r0-successor in C3 (r0 is
    // reflexive); so it has an r1-successor with an r0-successor in C3, which C2 excludes.
    assert_eq!(
        el_classification("el-reflexive-self-edge-329.ofn").0,
        ["C1"]
    );
    // The original reproducers: Pellet's tableau (and ours) give these unsatisfiable classes.
    assert_eq!(
        el_classification("el-pellet-differs-087.ofn").0,
        ["C0", "C3"]
    );
    assert_eq!(
        el_classification("el-pellet-differs-329.ofn").0,
        ["C0", "C1", "C3"]
    );
}

/// TASK-156. A chain of reflexive roles is reflexive, and so is a super-role of one: the range
/// and domain of the chain's super-role hold of everything. HermiT agrees with the EL
/// classifier. Pellet misses both in its EL classifier and in its tableau (and so does ours,
/// which follows Pellet here: follow-up), so Pellet is wrong and this is a deviation.
#[test]
fn el_a_chain_of_reflexive_roles_is_reflexive() {
    assert!(el_subsumes(
        "pellet-reflexive-chain-range.ofn",
        "Thing",
        "D"
    ));
    assert!(el_subsumes(
        "pellet-reflexive-chain-domain.ofn",
        "Thing",
        "D"
    ));
}

/// TASK-162. A chain of reflexive roles is reflexive, so with the domain or range on a super-role
/// of the chain `Thing` is a `D`. Java Pellet's tableau misses this (it only applies the asserted
/// reflexive roles; HermiT, the EL classifier and a hand proof agree with us), so the answer is a
/// deviation from Pellet on purpose.
#[test]
fn tableau_a_chain_of_reflexive_roles_is_reflexive() {
    for file in [
        "pellet-reflexive-chain-domain.ofn",
        "pellet-reflexive-chain-range.ofn",
    ] {
        let mut kb = load_kb(file);
        let id = kb
            .classes()
            .find(|(_, iri)| iri.to_string().ends_with("#D"))
            .map(|(id, _)| id)
            .unwrap();
        let d = kb.terms.class(id);
        let top = kb.terms.top();
        assert!(kb.is_subclass_of(top, d).unwrap(), "{file}");
    }
}

/// TASK-156 (el-pellet-differs-051; role chains are not needed to reproduce it). Pellet's EL
/// classifier uses the domains and ranges a role is asserted, not those of its super-roles
/// (`RoleRestrictionCache`), so it does not find that `A` is an `E` (`r` below `s`, `s` with
/// range `D`: the filler `B` of `A`'s `r`-successor is a `D`) or that `A` is a `D` for the
/// domain of `s`. Pellet's tableau, HermiT and a hand proof agree with us; Pellet is wrong and
/// the answer we give is a deviation. (The 051 reproducer also has an irregular role hierarchy,
/// which HermiT refuses; with it pellet-rs and Pellet's tableau find `C0` is a `C3` as well.)
#[test]
fn el_domain_and_range_of_a_super_role_apply() {
    assert!(el_subsumes("pellet-el-super-role-range.ofn", "A", "E"));
    assert!(el_subsumes("pellet-el-super-role-domain.ofn", "A", "D"));
    assert!(el_subsumes("el-pellet-differs-051.ofn", "C0", "C3"));
}

/// TASK-113 (found in TASK-110). `owl:topObjectProperty` in a restriction: `A subClassOf some(r, B)`,
/// `B subClassOf C` and `some(top, C) subClassOf X` entail `A subClassOf X` (and `B subClassOf X`:
/// `B` is a `C`, which `top` relates to itself). Pellet's EL classifier makes `A` unsatisfiable
/// instead. The saturation does not track what `some(top, C)` says globally (random_el.py `top`:
/// it misses some entailments that the tableau finds), so such ontologies are classified by the
/// tableau; HermiT and a hand proof agree with it. A domain on `top` is not passed on by Pellet
/// to `r`, so `A` is not a `Z`; it is, and so is everything. Deviations from Pellet, on purpose.
#[test]
fn a_top_role_in_a_restriction_or_domain_is_classified_correctly() {
    let (unsat, subs) = el_classification("pellet-el-top-role-restriction.ofn");
    assert!(unsat.is_empty(), "{unsat:?}");
    assert!(subs.contains(&("A".into(), "X".into())));
    assert!(subs.contains(&("B".into(), "X".into())));
    let (_, subs) = el_classification("pellet-el-top-role-domain.ofn");
    assert!(subs.contains(&("A".into(), "Z".into())));
    assert!(subs.contains(&("Thing".into(), "Z".into())));
}

/// TASK-275. A role above `owl:topObjectProperty` relates every pair too, and so does what a
/// chain through the top role reaches: `some(r, B) subClassOf X` with `top <= r` makes every
/// class that reaches a `B` (here `B` and `E`) an `X`, and `r o top <= t` gives `A` a
/// `t`-edge to its `C`. Pellet calls `E` and `A` unsatisfiable (one element related to itself by
/// every role, in every class, is a model), so these are deviations, on purpose.
#[test]
fn a_role_above_the_top_role_or_a_chain_through_it_is_not_missed() {
    let (unsat, subs) = el_classification("pellet-top-super-role.ofn");
    assert!(unsat.is_empty(), "{unsat:?}");
    assert!(subs.contains(&("B".into(), "X".into())));
    assert!(subs.contains(&("E".into(), "X".into())));
    let (unsat, subs) = el_classification("pellet-top-super-role-chain.ofn");
    assert!(unsat.is_empty(), "{unsat:?}");
    assert!(subs.contains(&("A".into(), "X".into())));
    // The tableau alone, which an ontology outside EL gets.
    for (file, sub) in [
        ("pellet-top-super-role.ofn", "E"),
        ("pellet-top-super-role-chain.ofn", "A"),
    ] {
        let mut kb = load_kb(file);
        let (sub, x) = (repro_class(&mut kb, sub), repro_class(&mut kb, "X"));
        assert!(kb.is_subclass_of(sub, x).unwrap(), "{file}");
    }
}

/// TASK-156. Pellet's EL classifier overflows its stack (error with no message) on a range that
/// has an existential over its own role: it rewrites `some(r, C)` to `some(r, range and C)`
/// again and again. Ours terminates. Pellet defect; 25 of 300 random EL ontologies showed it.
#[test]
fn el_a_range_over_its_own_role_terminates() {
    let (unsat, subs) = el_classification("pellet-el-range-stack-overflow.ofn");
    assert!(unsat.is_empty());
    assert!(subs.contains(&("C".to_string(), "Thing".to_string())));
}

/// TASK-156 (random EL ontology el-111). `DisjointClasses(C0, and(C0, C0))` makes C0 unsatisfiable:
/// the operands are equal as sets of instances. HermiT says unsatisfiable; Pellet misses it
/// in the tableau and in the EL classifier (it treats the operands as a single class and
/// drops the axiom; for plain `DisjointClasses(C0, C0)` it does not, see TASK-150). The tableau
/// and EL classifier here say unsatisfiable. Pellet defect.
#[test]
fn a_class_is_disjoint_with_the_intersection_of_itself() {
    assert_eq!(unsat_classes("pellet-disjoint-and-of-self.ofn"), ["C0"]);
    assert_eq!(
        el_classification("pellet-disjoint-and-of-self.ofn").0,
        ["C0"]
    );
}

/// TASK-239. `random_alc.py ... forced` at seed 208: forced-193, -423, -757 and -765, each cut
/// down to the axioms that matter (HermiT agrees with pellet-rs on all of them). A reflexive role makes
/// every node a `self(r)` node: the first three have a model, which Pellet calls inconsistent (the `not(self(r))` clash of
/// `pellet-self-clash-ds.ofn` is the likely cause: its dependency set misses the concept, so the
/// backjump goes too far); in the fourth, `r1` is the inverse of the reflexive `r0` and so is
/// reflexive too, which makes `C0` and `C3` disjoint with everything and so unsatisfiable, a
/// consequence Pellet misses.
#[test]
fn where_pellet_is_wrong_reflexive_self_forced_208() {
    for file in [
        "pellet-reflexive-self-and-concept.ofn",
        "pellet-reflexive-self-equivalent-min.ofn",
        "pellet-reflexive-self-inverse-max.ofn",
    ] {
        assert!(consistent(file), "{file}");
    }
    assert_eq!(
        unsat_classes("pellet-reflexive-inverse-is-reflexive.ofn"),
        ["C0", "C3"]
    );
    // forced-160: Pellet overflows its stack.
    assert!(consistent("pellet-stack-overflow-all-inverse-max0.ofn"));
}

/// TASK-160. Found by `random_alc.py ... forced` (seeds 160 to 162): Pellet answers differently
/// from pellet-rs, and HermiT (which accepts the ones that are valid OWL 2 DL) agrees with
/// pellet-rs on every one it accepts; the first four do not need a role forced simple. Pellet calls `C3`
/// unsatisfiable where only `C4` is, calls the functional-reflexive-inverse ontology consistent
/// (it is not: every node needs two distinct `r0`-predecessors, and `r0` is functional), calls
/// the reflexive-disjoint one inconsistent (it has an infinite model), and fails with a caching
/// error or a ConcurrentModificationException on two more. The answers here are pellet-rs's.
#[test]
fn where_pellet_is_wrong_random_forced() {
    assert_eq!(
        unsat_classes("pellet-reflexive-self-unsat-extra-c3.ofn"),
        ["C4"]
    );
    assert!(!consistent("pellet-self-inverse-reflexive-functional.ofn"));
    assert!(consistent("pellet-reflexive-disjoint-self-min.ofn"));
    assert!(consistent("pellet-disjoint-roles-card-self-004.ofn"));
    assert!(consistent("pellet-concurrent-modification-forced-214.ofn"));
    assert_eq!(
        unsat_classes("pellet-caching-inconsistent-forced-310.ofn"),
        ["C1"]
    );
}

/// TASK-307. `random_alc.py ... chaindr` (800 files, seed 277, 12 axioms) cut down: Pellet calls
/// the first five inconsistent and `C4` of the last unsatisfiable. All have a model with every
/// class non-empty (HermiT agrees; on the whole files too every class we call satisfiable has a
/// model, found by a finite model search and checked by direct evaluation). Models of the cut
/// down files: for 106, 376 and 516 one element in every class with a self loop
/// on every role; for 401 one element in `C0` and `C4` with `r1` and `r2` loops; for 232
/// elements 0 (in `C0`) and 1 with `r1 = {00, 11}`, `r2 = {10, 11}`; for 280 one element in `C1`,
/// `C3`, `C4` with `r1` and `r2` loops.
#[test]
fn where_pellet_is_wrong_random_chaindr_self() {
    for file in [
        "pellet-reflexive-self-union-some-chaindr-106.ofn",
        "pellet-reflexive-self-disjoint-chaindr-232.ofn",
        "pellet-reflexive-self-sub-role-chaindr-376.ofn",
        "pellet-reflexive-self-or-class-chaindr-401.ofn",
        "pellet-reflexive-self-universal-chaindr-516.ofn",
        "pellet-self-successor-chaindr-280.ofn",
    ] {
        assert!(consistent(file), "{file}");
        assert!(unsat_classes(file).is_empty(), "{file}");
    }
}

/// TASK-307, the other direction (HermiT agrees; Pellet misses both). 086: every element has an
/// `r1`-successor `y` in `C1`, with `r1(y, y)`, and `y` has an `r0`-successor `z` in `C4`; `y`
/// has no `r0` self edge (the chain would make `y` an `r2`-successor of itself, so not in `C1`),
/// and the chain makes `r2(z, z)`, so `z` is both in `C1` and not: inconsistent. 736: `r1` is
/// symmetric and asymmetric, so empty, and so is its sub-role `r0`: `C2` is unsatisfiable.
#[test]
fn where_pellet_misses_random_chaindr() {
    assert!(!consistent(
        "tableau-chain-range-and-restriction-chaindr-086.ofn"
    ));
    assert_eq!(
        unsat_classes("asymmetric-sub-role-of-symmetric-chaindr-736.ofn"),
        ["C2"]
    );
}

/// TASK-185. `TOP subClassOf BOTTOM` makes the ontology inconsistent whether the ABox is empty, has
/// only a declared individual or has a class assertion, as do other TBoxes with no model and no
/// individuals; an empty TBox is consistent. All answers are Pellet 2.4's (`gold-standard/sat_crosscheck.sh`).
#[test]
fn top_subclass_of_bottom_is_inconsistent() {
    for file in [
        "top-bottom-empty-abox.ofn",
        "top-bottom-declared-individual.ofn",
        "top-bottom-abox.ofn",
        "top-bottom-equivalent.ofn",
        "top-sub-a-a-sub-bottom.ofn",
        "top-sub-some-nothing.ofn",
    ] {
        assert!(!consistent(file), "{file}");
    }
    assert!(consistent("control-empty-tbox.ofn"));
}

/// TASK-171. With a reflexive and inverse-functional `r1` the tableau never ended: every node
/// meets `some(inv(r1), A4)` through its own self edge, but Block4 of double blocking counted only
/// out-edges over `inv(r1)`, so a node never matched its predecessor's label and the chain of
/// `r0`-successors grew for ever. Pellet (30 s) loops on both files too; HermiT says consistent.
/// The limit keeps a regression from hanging the run.
#[test]
fn reflexive_inverse_functional_chain_is_blocked() {
    let limit = std::time::Duration::from_secs(30);
    for file in [
        "sroiq-slow-reflexive-invfunc.ofn",
        "sroiq-slow-reflexive-invfunc-min.ofn",
    ] {
        assert_eq!(consistent_within(file, limit), Some(true), "{file}");
    }
}

/// TASK-171. The search for a blocker below the root followed out-edges without remembering the
/// nodes it had seen; a cycle (an edge back up the tree after a merge, or over an inverse role)
/// overflowed the stack. Pellet overflows the stack on this file too; HermiT answers consistent.
/// Random SROIQ seed 3 index 2618 of `tests/tracing.rs`.
#[test]
fn blocker_search_survives_a_cycle_of_edges() {
    let limit = std::time::Duration::from_secs(30);
    assert_eq!(
        consistent_within("sroiq-stack-overflow-blocker-search.ofn", limit),
        Some(true)
    );
}

/// TASK-169 (el-649 and el-019 of random EL; HermiT agrees). A chain `r0 o r2 <= r1` gives `A`'s
/// `r0`-successor an `r2`-successor that is also an `r1`-successor of `A`, though no `r1` edge is
/// built. The domain of `r1` then makes `A` a `D` and its range makes the end of the chain an `R`
/// (so `A` is unsatisfiable when that is disjoint with the end's class). The tableau used to
/// apply a domain or range only to a built edge. Pellet's tableau and EL classifier both miss
/// all of these; we keep the entailment (deviation, docs/deviations.md).
#[test]
fn tableau_a_chain_implied_edge_has_the_domain_and_range() {
    for file in [
        "tableau-chain-domain.ofn",
        "tableau-chain-domain-reflexive-successor.ofn",
    ] {
        let mut kb = load_kb(file);
        let class = |kb: &mut pellet::kb::KnowledgeBase<RcStr>, name: &str| {
            let id = kb
                .classes()
                .find(|(_, iri)| iri.to_string().ends_with(name))
                .map(|(id, _)| id)
                .unwrap();
            kb.terms.class(id)
        };
        let (a, d) = (class(&mut kb, "#A"), class(&mut kb, "#D"));
        assert!(kb.is_subclass_of(a, d).unwrap(), "{file}");
    }
    assert_eq!(unsat_classes("tableau-chain-range.ofn"), ["A"]);
}

/// TASK-277. A universal restriction that holds of everything (`Top <= all(r1, R)`, written so or
/// made by absorption from `some(r1, B) <= Nothing`) was absorbed into a range of `r1`, which is
/// applied to built edges only, so the end of the chain `r0 o r2 <= r1` was missed. Over a role
/// with such a chain it now stays a restriction. HermiT agrees; Pellet 2.4 misses both
/// (deviation, docs/deviations.md).
#[test]
fn tableau_a_restriction_on_everything_reaches_a_chain_implied_edge() {
    for file in [
        "tableau-chain-top-universal.ofn",
        "tableau-chain-restriction-unsat.ofn",
    ] {
        assert_eq!(unsat_classes(file), ["A"], "{file}");
    }
}

/// The same for the EL classifier, which composes edges without building them from existentials.
#[test]
fn el_a_chain_implied_edge_has_the_domain_and_range() {
    assert!(el_subsumes("tableau-chain-domain.ofn", "A", "D"));
    assert!(el_classification("tableau-chain-range.ofn")
        .0
        .contains(&"A".to_string()));
}

/// TASK-169 (el-708 of random EL). `C4` is `some(r1, C3)` and `r1` has range `C1`, so the
/// existential means `some(r1, C1 and C3)`. `C2`'s `r1`-successor reaches a `C3` along the chain
/// `r1 o r2 <= r1`, and that end needs the range `C1` as well: the classifier composed the edge
/// to the plain `C3` and missed `C2 subClassOf C4`. The tableau and HermiT find it.
#[test]
fn el_the_range_applies_to_a_composed_edge() {
    assert!(el_subsumes("el-classifier-miss-708.ofn", "C2", "C4"));
}

/// TASK-197. `max(0, r0, some(r1, A1))` makes the filler's complement `all(r1, not(A1))` at the
/// start of a run, after the universals were closed under the chain `inv(r0) inv(r0) -> r1`; the
/// rule then found no restriction for the step and panicked. Pellet and HermiT: consistent, `A1`
/// unsatisfiable.
#[test]
fn universal_from_a_filler_complement_is_closed_under_chains() {
    assert!(consistent("all-values-from-complement.ofn"));
    assert_eq!(unsat_classes("all-values-from-complement.ofn"), ["A1"]);
}

/// TASK-188. A domain `some(r, X) SubClassOf Y` waits for `X` to arrive at a neighbour instead of
/// going on every node with an `r` edge. Two cases the first version got wrong (random `gci`
/// ontologies 077 and 033 of seed 11; they have inverse roles and number restrictions, which now
/// switch the lazy domains off, so these only keep the eager path honest): `C4` has an equivalence
/// definition, so a node that satisfies the definition is in `C4` without the label saying so;
/// and the cached models of `C1` and of the negation of `C2` can merge only if the neighbour of
/// one root, whose domain `C1` is the filler of, is left alone by the other root's classes.
/// Pellet: inconsistent; `C1 subClassOf C2`.
#[test]
fn lazy_domain_with_a_defined_filler_and_cached_models() {
    assert!(!consistent("lazy-domain-defined-filler.ofn"));
    let mut kb = load_kb("lazy-domain-cache-merge.ofn");
    let class = |kb: &mut pellet::kb::KnowledgeBase<RcStr>, name: &str| {
        let id = kb
            .classes()
            .find(|(_, iri)| iri.to_string().ends_with(name))
            .map(|(id, _)| id)
            .unwrap();
        kb.terms.class(id)
    };
    let (c1, c2) = (class(&mut kb, "#C1"), class(&mut kb, "#C2"));
    assert_eq!(kb.is_subclass_of(c1, c2), Ok(true));
}

/// TASK-188 (random `alc` ontology 228 of seed 14). With lazy domains the first version cached
/// the concept of the clash node as unsatisfiable when a restore threw the node away, though the
/// clash came from a type a neighbour's class gave the node after it was expanded, and `C0`,
/// `C3` and `C4` came out unsatisfiable. Pellet: all satisfiable.
#[test]
fn lazy_domain_does_not_cache_a_clash_of_the_neighbours() {
    assert_eq!(
        unsat_classes("lazy-domain-unsat-cache.ofn"),
        Vec::<String>::new()
    );
}

/// TASK-217. Is the lazy-domain exclusion in `forget_cached_nodes` still needed after TASK-215? Yes:
/// with it taken out, cached against uncached differs on this ontology (`option_crosscheck.py cache`, `alc` files
/// with `PELLET_LAZY_DOMAINS_MIN=1`, seed 312): `C3` came out satisfiable. Pellet: `C0` and `C3`
/// unsatisfiable.
#[test]
fn lazy_domain_exclusion_is_still_needed() {
    let mut kb = load_kb("lazy-domain-cache-keeps-unsat.ofn");
    assert!(kb.is_consistent().unwrap());
    assert_eq!(unsat_classes_of(kb), ["C0", "C3"]);
}

/// TASK-215 (card-116 of the lazy domains cross-check). The cache called C3 unsatisfiable after a
/// clash at a node expanded as `C3` alone, where the clash was the parent's `all(r1, not(C3))`
/// (from `C2`) reaching the node after the lookup. Pellet and HermiT say every class is
/// satisfiable. Both with domains that wait for their filler (which never used that rule) and
/// without (the usual path below 100 domains).
#[test]
fn cache_does_not_blame_a_concept_for_its_parents_universal() {
    let file = "cache-unsat-parent-universal.ofn";
    assert!(unsat_classes_of(load_kb_lazy_from(file, 1)).is_empty());
    assert!(unsat_classes_of(load_kb_lazy_from(file, usize::MAX)).is_empty());
}

/// TASK-211 (random `alc` ontology 13131 at 15000). The TBox has no model, so every class is
/// unsatisfiable and every subsumption holds (HermiT; Pellet refuses to answer an inconsistent
/// ontology). After `is_satisfiable(A0)` the cache held `A0` as `Top` (its negation failed in the
/// search for a model of `Top`) and `is_subclass_of(A0, A2)` answered false.
#[test]
fn subsumption_holds_in_a_tbox_without_a_model_after_a_satisfiability_test() {
    let mut kb = load_kb("cache-subsumption-no-model-alc.ofn");
    let (a0, a2) = (repro_class(&mut kb, "A0"), repro_class(&mut kb, "A2"));
    assert!(!kb.is_satisfiable(a0).unwrap());
    assert!(kb.is_subclass_of(a0, a2).unwrap());
}

/// TASK-226 (WebOnt-description-logic-909/-910 in small form; HermiT: inconsistent, Pellet says
/// consistent). A blockable node must not be blocked by one that has an edge to a nominal the
/// blocked node has not made yet: the blocked node stands for a copy of its blocker, edges to
/// nominals included, and the nominal counts them (`max(5, r-)` at `d`).
#[test]
fn a_node_is_not_blocked_by_one_with_an_edge_to_a_nominal_it_lacks() {
    assert!(!consistent("blocked-node-misses-nominal-edge.ofn"));
}

/// TASK-151 (`nominal-hermit-rs-differs.ofn`: inconsistent by hand proof, HermiT says so, Pellet
/// fails; pellet-rs said consistent). A blocker that is a child of a nominal has an edge from it
/// that the blocked node, with another parent, has not made: it must not block.
#[test]
fn a_child_of_a_nominal_does_not_block_a_node_lacking_its_edge() {
    assert!(!consistent("nominal-hermit-rs-differs.ofn"));
    assert!(!consistent("nominal-blocker-child-of-nominal.ofn"));
}

/// TASK-228 (WebOnt-description-logic-910 with small counts n/m/k: d has n p-predecessors, each
/// has m q-predecessors that have an r edge to d, and d has k r-predecessors; consistent exactly
/// when n x m = k). The guess rule used to be off without a qualified number restriction, so a
/// blockable r-predecessor of the nominal d could be pruned by a merge higher up and d counted
/// too few. Checked against HermiT. 2/2/5 and the real cases (20/30/601) need a search that
/// neither pellet-rs nor HermiT finishes, so they stay out.
#[test]
fn counting_through_a_nominal_over_inverse_roles_is_exact() {
    assert!(!consistent("count-multiplication-1-2-3.ofn"));
    assert!(!consistent("count-multiplication-2-2-3.ofn"));
    assert!(consistent("count-multiplication-2-2-4.ofn"));
    assert!(consistent("count-multiplication-2-3-6.ofn"));
}

/// TASK-231: an alternative with a minimum of 10^9 + 1 is tried last, so the other one decides
/// (the `A` of W3C description-logic-909); a minimum that no run can build is declined, not built.
#[test]
fn a_huge_minimum_alternative_is_tried_last_and_never_built() {
    let mut kb = load_kb("huge-minimum-alternative.ofn");
    let class = |kb: &mut pellet::kb::KnowledgeBase<RcStr>, name: &str| {
        let id = kb
            .classes()
            .find(|(_, iri)| iri.ends_with(name))
            .map(|(id, _)| id)
            .unwrap();
        kb.terms.class(id)
    };
    let a = class(&mut kb, "#A");
    assert_eq!(kb.is_satisfiable(a).ok(), Some(true));
    let c = class(&mut kb, "#C");
    let declined = kb.is_satisfiable(c).unwrap_err();
    assert!(
        declined.to_string().contains("too large to build"),
        "{declined}"
    );
}

/// TASK-203 (`chaindr` of random_alc.py, chaindr-171 and -296; HermiT agrees with the tableau,
/// Pellet answers otherwise). 171: Pellet finds `C3` unsatisfiable, a chain `r2 o r0 <= r2` with
/// the reflexive `r0` and a domain and range on `r2` and its inverse. 296: Pellet finds the
/// ontology inconsistent, a chain into `r2` with the reflexive `r0 <= r1` and a range on `r1-`;
/// only `C1` is unsatisfiable.
#[test]
fn chain_implied_domains_and_ranges_with_reflexive_subroles() {
    assert!(unsat_classes("chain-random-reflexive-range.ofn").is_empty());
    assert!(consistent("chain-reflexive-subrole-inverse-range.ofn"));
    assert_eq!(
        unsat_classes("chain-reflexive-subrole-inverse-range.ofn"),
        ["C1"]
    );
}

/// TASK-208 (merge-551 and -751 of random_alc.py's `merge` mode). `min(n, r, {i, ..})` with
/// fewer than `n` nominals cannot hold, so the class is unsatisfiable; HermiT agrees with the
/// tableau, Pellet says satisfiable.
#[test]
fn a_minimum_over_fewer_nominals_is_unsatisfiable() {
    assert_eq!(unsat_classes("min-over-fewer-nominals.ofn"), ["A", "B"]);
}

/// TASK-262 (random_alc.py shoiq, seed 2, file 274; HermiT agrees with the tableau, Pellet says
/// consistent). The known "minimum over fewer nominals" deviation, reached through a GCI: every
/// individual must lie outside `max(3, r1, {i1})`, which is `min(4, r1, {i1})`, with one nominal.
#[test]
fn a_negated_maximum_over_one_nominal_makes_the_ontology_inconsistent() {
    assert!(!consistent(
        "pellet-min-over-fewer-nominals-via-gci-274.ofn"
    ));
}

/// TASK-208 (forced-580). Closing the role box under its chains (`r0 o r2 <= r0` with
/// `r0 o r0 o r0 <= r1 <= r2`, not regular) made ever longer chains and ran out of memory (4 GB)
/// before the term count limit; the tableau now declines it by the total length as well. Pellet
/// answers consistent, and so do we while nothing can have an edge (TASK-308); a query that can
/// brings in the restriction over the chains.
#[test]
fn a_chain_closure_that_only_grows_longer_is_declined_not_out_of_memory() {
    let mut kb = load_kb("chain-closure-not-regular-memory.ofn");
    assert_eq!(kb.is_consistent(), Ok(true));
    let r0 = kb
        .roles()
        .find(|(_, iri)| iri.to_string().ends_with("#r0"))
        .map(|(id, _)| RoleExpr::Named(id))
        .unwrap();
    let top = kb.terms.top();
    let some = kb.terms.some(r0, top);
    assert!(kb.is_satisfiable(some).is_err());
}

/// TASK-224. `min 53` over the integers 1..52 (or 53 values over 52 strings) made the datatype
/// reasoner enumerate assignments and never finish; it now counts. Pellet and HermiT agree.
#[test]
fn a_minimum_over_a_finite_range_is_counted_not_enumerated() {
    let limit = std::time::Duration::from_secs(30);
    for (file, expected) in [
        ("data-min-pigeonhole-integers.ofn", false),
        ("data-min-pigeonhole-integers-fits.ofn", true),
        ("data-min-pigeonhole-enumeration.ofn", false),
    ] {
        assert_eq!(consistent_within(file, limit), Some(expected), "{file}");
    }
}

/// TASK-240, TASK-249. `r1 <= r0`, `r0 <= r1` and `r0 o r0 <= r1` with `A3 = some(r1, A1)`,
/// `A3 <= A4` and `X = some(r1, A3)` entail `X <= A3` (so `X <= A4`): an `r1` edge to an `r1`
/// edge is an `r0` edge to an `r0` edge, hence an `r1` edge, to an `A1`. The tableau finds it.
/// Pellet's EL classifier does not (checked with the docker Pellet): its flags do not see the
/// chain as composition, since `r0` is below `r1`. pellet-rs is more complete there.
#[test]
fn el_saturation_finds_a_cycle_of_sub_roles_with_a_chain() {
    let file = "el-cyclic-subroles-chain-missed.ofn";
    assert!(el_subsumes(file, "A3", "A4"));
    assert!(el_subsumes(file, "X", "A3"));
    assert!(el_subsumes(file, "X", "A4"));
    let mut kb = load_kb(file);
    let class = |kb: &mut pellet::kb::KnowledgeBase<RcStr>, name: &str| {
        let id = kb
            .classes()
            .find(|(_, iri)| iri.to_string().ends_with(name))
            .unwrap()
            .0;
        kb.terms.class(id)
    };
    let (x, a4) = (class(&mut kb, "#X"), class(&mut kb, "#A4"));
    assert!(kb.is_subclass_of(x, a4).unwrap());
}

/// TASK-249. `a r0 b`, `r0 o r1 <= r0`, `range(r0) = A2`, `A2 <= some(r1, A4)`, `A2 <= A1`,
/// `A0 = some(r1, A1)` and `A0`, `A4` disjoint are inconsistent: `b` has an `r1` successor in
/// `A4`, which `a` reaches by `r0` too and so is in `A2`, hence has an `r1` successor in `A4`
/// that is in `A2`, hence `A1`, so is `A0` and `A4`. The saturation cannot see it (the concept
/// `A4` is a filler of an edge that is not an `r0` edge), so the ontology is left to the tableau.
#[test]
fn a_range_on_the_super_role_of_a_chain_is_left_to_the_tableau() {
    let file = "el-range-on-chain-super-role.ofn";
    assert!(!consistent(file));
    assert!(!pellet::el::classifier::is_el(&load_kb(file)));
}

/// TASK-235 (top-055, 176, 244 of random `top` seed 1, 7 axioms). The inverse of the top role is
/// the top role, so `some(inv(top), C)` holds everywhere once any `C` exists. Pellet misses `B
/// subClassOf A` for `A = some(inv(top), B)` and the unsatisfiability of `X subClassOf not(B)`
/// when `some(inv(top), not(B)) subClassOf B`; HermiT agrees with the answers here.
#[test]
fn where_pellet_is_wrong_inverse_of_top() {
    let (_, subs) = el_classification("pellet-top-inverse-existential-misses-subsumption.ofn");
    assert!(subs.contains(&("B".to_string(), "A".to_string())));
    assert_eq!(
        unsat_classes("pellet-top-inverse-existential-misses-unsat.ofn"),
        ["X"]
    );
}

/// TASK-243 (top-088 of random `top` seed 1, 7 axioms, and its reduction). `C1` is `not(C1 and
/// C3)`, so every node is a C1 (and no C3); `all(inv(top), some(inv(r0), C0))` makes every node
/// have a C0 `r0`-predecessor, whose own C0 predecessor then has `some(r0, C0)`, which is
/// `not(C1)`: inconsistent. Pellet misses the `all(inv(top), ...)` universal and says consistent;
/// HermiT (on the variant with `top` for `inv(top)`, which it can read) agrees with us.
#[test]
fn where_pellet_is_wrong_universal_over_inverse_of_top() {
    for file in [
        "pellet-top-universal-misses-inconsistency-088.ofn",
        "pellet-top-universal-misses-inconsistency-088-min.ofn",
    ] {
        assert!(!consistent(file), "{file}");
    }
}

/// Random shoiq ontology 4512 of the tracing test (TASK-210), and its minimum: a node had an edge
/// to its parent (inverse role, functional role, nominal) and the two queued each other for ever
/// on a graph of 13 nodes. Pellet and HermiT: consistent, every class satisfiable.
#[test]
fn a_node_and_its_parent_do_not_requeue_each_other() {
    for file in ["slow-shoiq-4512-min.ofn", "slow-shoiq-4512.ofn"] {
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let _ = tx.send((consistent(file), unsat_classes(file)));
        });
        let answer = rx.recv_timeout(std::time::Duration::from_secs(20));
        assert_eq!(answer, Ok((true, Vec::<String>::new())), "{file}");
    }
}

/// Random shoiq ontology 5023 of the tracing test (TASK-210) hit the same loop and grew until the
/// memory cap. It is not OWL 2 DL (a non-simple role in a cardinality: HermiT refuses it, Pellet
/// overflows its stack), so only the end of the run is checked.
#[test]
fn a_non_simple_role_ontology_is_finished() {
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let _ = tx.send(consistent("slow-shoiq-5023.ofn"));
    });
    assert!(rx.recv_timeout(std::time::Duration::from_secs(20)).is_ok());
}

/// TASK-242. `some(top, C3 and C0)` on the left of a disjointness is a universal over every
/// node, so a cached model of `C1` (made first) must not be reused for C0's `r0` successor.
/// TASK-235 had let existentials over the top role keep the caches on in every position.
#[test]
fn a_negative_existential_over_top_turns_the_caches_off() {
    let mut kb = load_kb("top-gci-cache-c0.ofn");
    let mut classes: Vec<_> = kb
        .classes()
        .map(|(id, iri)| (id, iri.to_string()))
        .collect();
    classes.sort_by(|a, b| b.1.cmp(&a.1));
    // Test the later classes first, so C1's model is cached before C0 is tested.
    let unsat: Vec<_> = classes
        .iter()
        .filter(|(id, _)| {
            let t = kb.terms.class(*id);
            !kb.is_satisfiable(t).unwrap()
        })
        .map(|(_, iri)| iri.rsplit('#').next().unwrap().to_string())
        .collect();
    assert_eq!(unsat, ["C0"]);
}

/// TASK-241. A child made for `some(inv(r), C)` is stored as an edge from the child over `r`, so
/// `r_successors_or_self_with_type` (what blocking counts as witnesses of the blocker's
/// existentials and minimums) missed it, no node was ever blocked and the tree grew for ever
/// (random shiq ontology of the TASK-210 tracing run at 15000). HermiT answers at once: `A3` is
/// the only unsatisfiable class; Pellet overflows its stack.
#[test]
fn a_child_over_an_inverse_role_witnesses_the_blockers_existential() {
    let file = "blocking-inverse-child-witness.ofn";
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let _ = tx.send((consistent(file), unsat_classes(file)));
    });
    let answer = rx.recv_timeout(std::time::Duration::from_secs(20));
    assert_eq!(answer, Ok((true, vec!["A3".to_string()])));
}

/// TASK-241. Random cross-check against Pellet after TASK-210 (`sat_crosscheck.sh` with `shoiq`,
/// `shiq`, `sroiq`, `merge`, `forced`): ontologies where Pellet is wrong and HermiT agrees with
/// pellet-rs, reduced by hand. A number restriction over a nominal class with fewer members than
/// the number (`=3 r1.{i0}`) is unsatisfiable, and an individual with it is inconsistent; Pellet
/// calls the classes satisfiable and the ontology consistent.
#[test]
fn where_pellet_is_wrong_exact_cardinality_over_nominals() {
    assert_eq!(unsat_classes("pellet-exact-card-nominal-203.ofn"), ["C2"]);
    assert_eq!(unsat_classes("pellet-exact-card-nominal-248.ofn"), ["C1"]);
    assert_eq!(unsat_classes("pellet-exact-card-nominal-049.ofn"), ["C2"]);
    assert!(!consistent("pellet-exact-card-nominal-036.ofn"));
}

/// TASK-241. As above, for `self(r)` with a reflexive role (the family of TASK-239): Pellet calls
/// `self(r1)` inconsistent when `r1` is reflexive, or loses a satisfiable class; and calls `C2`
/// unsatisfiable where it is not (a symmetric role and a number restriction over it).
#[test]
fn where_pellet_is_wrong_reflexive_self_and_max_card() {
    assert!(consistent("pellet-reflexive-self-subclass-209.ofn"));
    assert!(consistent("pellet-reflexive-self-all-046.ofn"));
    assert_eq!(
        unsat_classes("pellet-reflexive-self-all-inverse-236.ofn"),
        ["C1"]
    );
    assert_eq!(unsat_classes("pellet-reflexive-self-union-173.ofn"), ["C2"]);
    assert!(unsat_classes("pellet-self-sub-role-forced-202.ofn").is_empty());
    assert!(unsat_classes("pellet-max-card-symmetric-unsat-shiq-214.ofn").is_empty());
}

/// TASK-241, fixed in TASK-245. After other classes were asked about, the unsatisfiability test
/// of `C4` did not end (it did on a fresh KB; Pellet and HermiT answer). The filler of
/// `exactly(3, inv(r0), min(0, r0))` was kept as a restriction no node is typed with, while the
/// expressivity counted it as `Top` (so no choose rule), and the max rule counted nothing. Which
/// disjunct came first, and so whether it ended, depended on the term order the earlier queries
/// left. `min(0, ..)` is now `Top` when the term is made.
#[test]
fn an_exact_cardinality_over_a_symmetric_role_ends_after_other_classes() {
    let file = "slow-shiq-053-after-other-classes.ofn";
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let _ = tx.send(unsat_classes(file));
    });
    assert_eq!(
        rx.recv_timeout(std::time::Duration::from_secs(20)),
        Ok(Vec::<String>::new())
    );
}

/// TASK-241, fixed in TASK-244. Reflexive `r1` with `r0` and `r2` both its inverse and a maximum
/// and an exact number restriction (valid OWL 2 DL): the tree grew for ever, three unblocked
/// nodes a level, because the choose rule never saw the `max(0, r2, not A3)` it added itself, so
/// no node was decided `A3` or not and Block3 could not tell the parent had what the blocker
/// needs. HermiT: consistent, nothing unsatisfiable. Pellet throws a ConcurrentModificationException.
#[test]
fn a_reflexive_role_with_an_inverse_max_and_exact_cardinality_ends() {
    let file = "slow-reflexive-inverse-max-exact.ofn";
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let _ = tx.send((consistent(file), unsat_classes(file)));
    });
    assert_eq!(
        rx.recv_timeout(std::time::Duration::from_secs(20)),
        Ok((true, Vec::<String>::new()))
    );
}

/// TASK-246. `min(2, r0, max(2, r1, Nothing))` with `r1` the inverse of `r0` (`Expressivity` calls
/// `max(2, r1, Nothing)` `Top`, so no qualified restriction and no choose rule, while the term
/// stayed a real `max`): the consistency test did not end. The choose rule is now on whenever the
/// arena has a qualified number restriction. Pellet and HermiT: consistent.
#[test]
fn a_max_over_nothing_in_a_min_over_an_inverse_role_ends() {
    let file = "max-bottom-filler-loop.ofn";
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let _ = tx.send((consistent(file), unsat_classes(file)));
    });
    assert_eq!(
        rx.recv_timeout(std::time::Duration::from_secs(20)),
        Ok((true, Vec::<String>::new()))
    );
}

/// TASK-246 (`random_alc.py degen`; HermiT agrees with pellet-rs). `min(0, r, Nothing)` (also as
/// part of `exactly(0, r, Nothing)`, and over `and(A, not A)`) is `Top`, so nothing is
/// unsatisfiable; Pellet calls the three classes unsatisfiable.
#[test]
fn where_pellet_is_wrong_min_zero_over_a_bottom_filler() {
    assert!(consistent("pellet-min-zero-bottom-filler.ofn"));
    assert!(unsat_classes("pellet-min-zero-bottom-filler.ofn").is_empty());
}

/// TASK-246 (`random_alc.py degend`; HermiT agrees with pellet-rs). A data range `R or not R` is
/// every literal, so a class needing a value in it is satisfiable even when the range of the
/// property is `xsd:integer`; and `min(0, e, R and not R)` is `Top`. Pellet calls all three
/// classes unsatisfiable.
#[test]
fn where_pellet_is_wrong_data_range_of_a_union_with_its_complement() {
    assert!(consistent("pellet-data-range-union-complement.ofn"));
    assert!(unsat_classes("pellet-data-range-union-complement.ofn").is_empty());
}

/// TASK-241 (`classify_crosscheck.sh`, random `sroiq` and `forced`; HermiT agrees with pellet-rs
/// on both). With `r1` reflexive, `some(r1, C3)` holds at every `C3`, so `C3 <= C1`, which
/// Pellet's classification misses; and `self(r1)` with reflexive functional `r1` has a model,
/// which Pellet calls inconsistent.
#[test]
fn where_pellet_is_wrong_in_classification_with_reflexive_roles() {
    let mut kb = load_kb("pellet-reflexive-some-subsumption-013.ofn");
    let (c3, c1) = (repro_class(&mut kb, "C3"), repro_class(&mut kb, "C1"));
    assert!(kb.is_subclass_of(c3, c1).unwrap());
    assert!(consistent(
        "pellet-reflexive-self-functional-forced-003.ofn"
    ));
}

/// TASK-154 (card-170, shiqf-106 of the TASK-71 random runs). `C1 subClassOf not(not(C4))` entails
/// `C1 subClassOf C4`. Pellet's `makeNot` does not remove the double negation, so with `useCD`
/// its told information for the completely defined `C1` has no subsumer and `C1` goes under Top
/// with no top search (with `useCD` off Pellet finds it). Here the term arena removes the double
/// negation on load, so `C4` is a told subsumer. Kept on purpose: a deviation, more complete.
#[test]
fn a_double_negation_is_a_told_subsumer() {
    assert!(el_subsumes(
        "cd-double-negation-told-subsumer.ofn",
        "C1",
        "C4"
    ));
}

/// TASK-174 (`gold-standard/sat-repros/cache-subsumption-differs-shiq.ofn`). With inverse roles
/// a cached model answered `A0 subClassOf A1` false after `is_satisfiable(A4)`, though the tableau
/// says true (HermiT agrees; Pellet gives false). The cached answer must be the tableau's.
#[test]
fn cached_subsumption_agrees_with_the_tableau_under_inverse_roles() {
    let mut cached = load_kb("cache-subsumption-differs-shiq.ofn");
    let (a4, a0, a1) = (
        repro_class(&mut cached, "A4"),
        repro_class(&mut cached, "A0"),
        repro_class(&mut cached, "A1"),
    );
    cached.is_satisfiable(a4).unwrap();
    let with_caches = cached.is_subclass_of(a0, a1).unwrap();
    let mut plain = load_kb("cache-subsumption-differs-shiq.ofn");
    let (a0, a1) = (repro_class(&mut plain, "A0"), repro_class(&mut plain, "A1"));
    let tableau = plain.is_subclass_of(a0, a1).unwrap();
    assert!(tableau);
    assert_eq!(with_caches, tableau);
}

/// TASK-253 (tracing seed 3, ontology 58877): `r1 <= r2` with `r2` inverse functional. A cached
/// model of `A1` has its one `r2`-inverse neighbour (an `A2`-free one); under the parent edge `r1`
/// the parent is that neighbour, so the model cannot be used when the parent is an `A2`. The
/// safety check looked only at neighbours over the edge's own role, so `A2 subClassOf A1` came out
/// false with the caches on after `A1` and `A2` were tested.
#[test]
fn cache_checks_functional_super_roles_of_the_parent_edge() {
    let mut cached = load_kb("cache-functional-super-role.ofn");
    let (a1, a2) = (
        repro_class(&mut cached, "A1"),
        repro_class(&mut cached, "A2"),
    );
    assert!(cached.is_satisfiable(a1).unwrap());
    assert!(cached.is_satisfiable(a2).unwrap());
    assert!(cached.is_subclass_of(a2, a1).unwrap());
}

/// TASK-253 (tracing seed 2, ontology 55701): a node with two parents, one of them pruned by a
/// merge, keeps its edge from the live one. The existential rule, over a role with at most one
/// neighbour, took that edge's far end as the neighbour and added a type to the pruned node (a
/// panic). Needs the default lazy domains and no caches.
#[test]
fn existential_over_a_functional_role_skips_a_pruned_neighbour() {
    let mut kb = load_kb_lazy_from(
        "some-over-pruned-neighbour.ofn",
        pellet::kb::KnowledgeBase::<RcStr>::LAZY_DOMAINS_MIN,
    );
    kb.set_options(pellet::Options {
        caching: false,
        ..Default::default()
    });
    let classes: Vec<_> = kb.classes().map(|(id, _)| id).collect();
    for &a in &classes {
        let ta = kb.terms.class(a);
        kb.is_satisfiable(ta).unwrap();
        for &b in classes.iter().filter(|&&b| b != a) {
            let tb = kb.terms.class(b);
            kb.is_subclass_of(ta, tb).unwrap();
        }
    }
}

/// TASK-272. The roots of the cached models of `A` and `B` were taken to merge although each pair
/// clashes: self loops over disjoint roles, a self loop over a sub-role of a role whose self
/// restriction is negated, and one literal over disjoint data properties. `Z`, whose successor is
/// an `A` and a `B`, came out satisfiable.
#[test]
fn cache_merge_sees_clashes_over_self_loops_and_shared_literals() {
    for file in [
        "cache-merge-disjoint-self.ofn",
        "cache-merge-negated-self.ofn",
        "cache-merge-disjoint-data.ofn",
    ] {
        let mut kb = load_kb(file);
        for name in ["A", "B"] {
            let c = repro_class(&mut kb, name);
            assert!(kb.is_satisfiable(c).unwrap(), "{file} {name}");
        }
        let z = repro_class(&mut kb, "Z");
        assert!(!kb.is_satisfiable(z).unwrap(), "{file}");
    }
}

/// TASK-272. With inverse roles a conjunction answered by merging two cached models is used for a
/// node only if neither model sends anything up to the parent: the successor of `Y` is an `A` and
/// a `B`, and `A` sends `X` up; the successor of `Z` is an `A` and a `C`, and `C` does.
#[test]
fn cache_checks_both_models_of_a_merged_conjunction() {
    let mut kb = load_kb("cache-merged-models-send-up.ofn");
    for name in ["A", "B", "C"] {
        let c = repro_class(&mut kb, name);
        assert!(kb.is_satisfiable(c).unwrap(), "{name}");
    }
    for name in ["Y", "Z"] {
        let c = repro_class(&mut kb, name);
        assert!(!kb.is_satisfiable(c).unwrap(), "{name}");
    }
}

/// Subsumptions between the named classes of `file`, asked in the order of `sat_dump`
/// (`SAT_DUMP_INTERLEAVED`: each class's satisfiability test, then its subsumptions), with the
/// concept caches on or off.
fn subsumptions(file: &str, caching: bool) -> Vec<(String, String)> {
    let mut kb = load_kb(file);
    kb.set_options(pellet::Options {
        caching,
        ..Default::default()
    });
    let classes: Vec<_> = kb
        .classes()
        .map(|(id, iri)| (id, iri.to_string()))
        .collect();
    let mut out = Vec::new();
    for (a, a_iri) in &classes {
        let ta = kb.terms.class(*a);
        kb.is_satisfiable(ta).unwrap();
        for (b, b_iri) in classes.iter().filter(|(b, _)| b != a) {
            let tb = kb.terms.class(*b);
            if kb.is_subclass_of(ta, tb).unwrap() {
                out.push((a_iri.clone(), b_iri.clone()));
            }
        }
    }
    out.sort();
    out
}

/// TASK-255 (`cache-subsumption-differs-alc29456.ofn`, `-alc59605.ofn`, and `-alc22384.ofn` from TASK-256). A node's concept is
/// remembered when it is expanded, and cached as satisfiable if the test ends clash-free. A
/// restore that gave up a branch took back types the branch had sent to a node that survived (a
/// universal restriction sent down), and the node kept the concept it had with them: `A3` was
/// cached with a model that chose `all(r2, not A1)`, which is unsatisfiable, so `A3 subClassOf
/// A4` came out false.
#[test]
fn cache_does_not_keep_the_concept_of_a_node_the_restore_changed() {
    for file in [
        "cache-subsumption-differs-alc29456.ofn",
        "cache-subsumption-differs-alc59605.ofn",
        "cache-subsumption-differs-alc22384.ofn",
    ] {
        assert_eq!(
            subsumptions(file, true),
            subsumptions(file, false),
            "{file}"
        );
    }
}

/// TASK-255 (`cache-subsumption-differs-shiq23923.ofn`). With inverse roles a node the cache
/// stopped (its label is just `A3`) was taken as the blocker of the `A3` children of another
/// node, though a copy of it would send `all(r1, A4)` up to the parent, which the unexpanded
/// node never did: the parent missed the clash and `A4 subClassOf A3` came out false.
#[test]
fn a_node_stopped_by_the_cache_blocks_nothing() {
    let file = "cache-subsumption-differs-shiq23923.ofn";
    let plain = subsumptions(file, false);
    assert!(plain
        .iter()
        .any(|(a, b)| a.ends_with("#A4") && b.ends_with("#A3")));
    assert_eq!(subsumptions(file, true), plain);
}

/// TASK-254, found by `gold-standard/random_alc.py funcinv` (funcinv-262 of seed 12). `r0` is
/// functional and `C0`, `C3` and `C4` make a chain that reaches back (`C0 <= some(r0-, C4)`,
/// `C4 <= some(r0, C3)`, `C3 <= some(r0, C0)`), so every node on it ends as the same merged class.
/// After `C1` was tested (its model is cached), a node `{C1}` that the functional role merged
/// with `C0` and `C2` stayed marked as stopped by the cache, though it was expanded in full, and
/// a node stopped by the cache blocks nothing: the chain grew for ever. The caches off, or `C3`
/// first, were fine. Pellet answers at once. All the classes are satisfiable.
#[test]
fn a_node_the_cache_stopped_blocks_again_once_expanded() {
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let mut kb = load_kb("funcinv-functional-inverse-cycle-hangs.ofn");
        assert!(kb.is_consistent().unwrap());
        let ids: Vec<_> = kb.classes().map(|(id, _)| id).collect();
        let answers: Vec<bool> = [1, 3]
            .into_iter()
            .map(|i| {
                let t = kb.terms.class(ids[i]);
                kb.is_satisfiable(t).unwrap()
            })
            .collect();
        let _ = tx.send(answers);
    });
    let answers = rx.recv_timeout(std::time::Duration::from_secs(20));
    assert_eq!(answers, Ok(vec![true, true]));
}

/// TASK-254, found by `gold-standard/random_alc.py funcinv` (funcinv-110 of seed 12). `r0` and
/// `r1` are inverse functional, `r0-` is below `r1`, and a nominal (`i2 r0 i1`) with blockable
/// neighbours over them: the guess rule made a fresh nominal for each, each of those had
/// blockable neighbours of its own, and so on until memory ran out (all nominals were level 1;
/// the SHOIQ rule needs no level above the number of maximum restrictions). HermiT says the
/// ontology is consistent; Pellet runs out of heap (a Pellet defect, docs/deviations.md).
#[test]
fn guessed_nominals_stop_at_a_level() {
    assert_eq!(
        consistent_within(
            "funcinv-inverse-functional-nominal-chain.ofn",
            std::time::Duration::from_secs(20)
        ),
        Some(true)
    );
}

/// TASK-254, found by the funcinv tracing mode (ontology 262: a trace that does not entail what it
/// explains) and reduced to 9 axioms. `A0`, `A1` and `A2` are unsatisfiable (HermiT agrees; with
/// the caches on, `A0` is asked first and the cache gives the other two), but the tableau without
/// the caches called `A1` and `A2` satisfiable: Block4 counts the blocker's parent as a neighbour
/// that meets `some(r1, A2)`, and a node whose parent lacked `A2` was blocked by one that has it.
/// A blocked node's parent must now have at least the blocker's parent's concepts, over at least the same
/// roles (`Blocking::same_parent_edge`). Pellet fails on this file ("Caching inconsistent results").
#[test]

fn blocking_does_not_count_the_parent_as_the_witness_of_a_some() {
    let mut kb = load_kb("funcinv-trace-misses-an-axiom.ofn");
    kb.set_options(pellet::Options {
        caching: false,
        ..Default::default()
    });
    assert_eq!(unsat_classes_of(kb), ["A0", "A1", "A2"]);
}

/// TASK-254/260: found by the funcinv tracing mode (ontology 601), reduced to 8 axioms; HermiT says
/// all of `A0`, `A1`, `A3` and `A4` are unsatisfiable, and so is the hand proof (`r0` is
/// functional and below the inverse functional `r1`, so `A1`'s `r0`-predecessor `A4` is the
/// `r1`-predecessor `A3` it shares, and that one's `r0`-successors are one: `A3` is `A1`).
/// pellet-rs found only `A3` and `A4`: the functional max rule took a node for the child of the
/// node it merges when an edge to it was stored from the child (an edge over an inverse role is),
/// so it merged the ancestor into its own descendant, pruned the target with it, and pruning
/// followed that edge up and pruned the parent too. Now the rule asks for the real parent (and
/// merges a descendant into its ancestor), and `prune` spares the ancestors. That made
/// `funcinv-edge-to-a-pruned-node.ofn` (the test below) grow a chain for ever, until blocking
/// stopped counting the in-edges of pruned nodes (`Graph::r_successors_or_self_with_type`).
/// Pellet runs out of stack on this file.
#[test]
fn merging_into_a_descendant_and_pruning_through_an_edge_up() {
    for caching in [false, true] {
        let mut kb = load_kb("funcinv-functional-chain-sat-but-unsat.ofn");
        kb.set_options(pellet::Options {
            caching,
            ..Default::default()
        });
        assert_eq!(unsat_classes_of(kb), ["A0", "A1", "A3", "A4"]);
    }
}

/// TASK-254, funcinv tracing ontology 177: all classes are satisfiable (HermiT agrees). Merging
/// the descendant into the ancestor makes this one grow for ever (and, if `prune` spares the
/// parent, panic with "adding an edge to a pruned node" at the move of an edge from a pruned
/// node), so it guards the fix of the test above.
#[test]
fn a_chain_of_merges_into_the_grandparent_ends() {
    for caching in [false, true] {
        let mut kb = load_kb_lazy_from("funcinv-edge-to-a-pruned-node.ofn", usize::MAX);
        kb.set_options(pellet::Options {
            caching,
            ..Default::default()
        });
        assert!(unsat_classes_of(kb).is_empty());
    }
}

/// TASK-254/260: funcinv tracing ontology 6680, reduced to 6 axioms (`A3` is `exactly(2, r1)`
/// and a nominal, `A1 <= some(r0, A0)` with `r0` inverse functional, `max(1, r0, A1) <= A3`). The ontology is
/// inconsistent (HermiT). pellet-rs panicked with an index out of bounds: a merge still waiting in the
/// merge list after a clash named nodes that a restore took back (the list is now dropped when an
/// alternative is undone). Then "clash depends on a branch that does not exist": a merge in a max
/// branch can open branches of its own (at a node it moved edges to), the clash depended on one of
/// those and on the max branch, and the max branch dropped its alternative and forgot the nested
/// branch (the max branch now leaves a clash that depends on a later branch to backtracking).
#[test]
fn a_clash_never_depends_on_a_branch_that_was_dropped() {
    assert!(!consistent("funcinv-stale-merge-list.ofn"));
}

/// TASK-254/260: funcinv tracing ontology 327, reduced to nine axioms (`A5` is `A2 and not A4`; `A0`
/// is below `A4` here, and so is `A2` below `A0`). A node was blocked by a copy of itself whose
/// edge to the parent is stored from the child to the parent (`r1-`, where the parent has a
/// functional `r1` successor already): `Blocking::incoming_roles` read only the edges stored
/// parent to child, so the blocked node's parent looked as good as the blocker's, and the clash
/// of the copy (a second `r1` successor of the parent, merged with the root) was never reached.
/// HermiT: `A5` is unsatisfiable.
#[test]
fn blocking_reads_an_edge_to_the_parent_stored_from_the_child() {
    let mut kb = load_kb("funcinv-blocked-copy-needs-parent-edge.ofn");
    kb.set_options(pellet::Options {
        caching: false,
        ..Default::default()
    });
    assert_eq!(unsat_classes_of(kb), ["A5"]);
}

/// TASK-260: the file of the test above with the concept caches on: the answer for `A5` was
/// satisfiable (and classification stopped with "inconsistent classification result"), since
/// the merge of a node with its descendant (see the test of ontology 601) pruned the target.
#[test]
fn the_caches_do_not_hide_the_clash_of_a_functional_parent_edge() {
    let mut kb = load_kb("funcinv-blocked-copy-needs-parent-edge.ofn");
    kb.set_options(pellet::Options {
        caching: true,
        ..Default::default()
    });
    assert_eq!(unsat_classes_of(kb), ["A5"]);
}

/// TASK-260: funcinv ontology 12/074, reduced to seven axioms (a nominal `C3` with `max(2, r0)`; HermiT:
/// consistent). `prune` spares the ancestors of a node, but a root that is an ancestor (here the
/// nominal) must still lose the in-edge from the pruned node, else the pruned node counted as one
/// of its `r0` neighbours for ever and the max rule merged it again and again.
#[test]
fn a_pruned_node_is_no_neighbour_of_the_root_above_it() {
    assert_eq!(
        consistent_within(
            "funcinv-prune-keeps-the-in-edge-of-a-root-ancestor.ofn",
            std::time::Duration::from_secs(20)
        ),
        Some(true)
    );
}

/// TASK-260: funcinv ontology 9935, reduced to six axioms (`A1`, `A2` and `A3` are equivalent, and
/// satisfiable; HermiT agrees). A merge of a node into the root (a descendant into its ancestor,
/// see the test of ontology 601) added an edge to it over an inverse functional role, which asks
/// the guess rule for a `max(1, r, Top)` that is interned only when the KB has nominals, and
/// panicked ("guess restrictions are interned up front"). The root of a test is no nominal a
/// node could be, so without those terms the rule has nothing to guess.
#[test]
fn an_edge_to_the_root_over_an_inverse_functional_role_needs_no_guess_without_nominals() {
    let mut kb = load_kb("funcinv-edge-to-the-root-needs-no-guess.ofn");
    let (a1, a2, a3) = (
        repro_class(&mut kb, "A1"),
        repro_class(&mut kb, "A2"),
        repro_class(&mut kb, "A3"),
    );
    for (sub, sup) in [(a1, a2), (a1, a3), (a2, a1), (a2, a3), (a3, a1), (a3, a2)] {
        assert!(kb.is_subclass_of(sub, sup).unwrap());
    }
    assert!(unsat_classes_of(load_kb("funcinv-edge-to-the-root-needs-no-guess.ofn")).is_empty());
}

/// TASK-266: funcinv tracing ontology 14459, reduced. `A2` occurs only in the filler of a
/// maximum, so nothing is below it but an unsatisfiable class, and `A1` is satisfiable (HermiT
/// and Pellet agree). The guess rule guessed a nominal `r0`-neighbour with the filler though no
/// blockable neighbour had it, so `A1` came out below `A2`.
#[test]
fn a_guess_needs_a_blockable_neighbour_with_the_filler() {
    let mut kb = load_kb("funcinv-guess-needs-a-neighbour-with-the-filler.ofn");
    let (a1, a2) = (repro_class(&mut kb, "A1"), repro_class(&mut kb, "A2"));
    assert!(kb.is_satisfiable(a1).unwrap());
    assert!(!kb.is_subclass_of(a1, a2).unwrap());
}

/// TASK-266: funcinv tracing ontology 10856, the axioms its trace names (HermiT: `A0` is
/// unsatisfiable; Pellet overflows its stack). Each node of an endless chain gets `some(r0, A1)`
/// from the node two below it, which was not expanded again until the queue was empty, so
/// nothing was ever blocked and the clash never found.
#[test]
fn an_ancestor_given_work_from_below_is_expanded_while_the_tree_grows() {
    let mut kb = load_kb("funcinv-ancestor-left-waiting.ofn");
    kb.set_options(pellet::Options {
        timeout: Some(std::time::Duration::from_secs(20)),
        ..Default::default()
    });
    assert_eq!(unsat_classes_of(kb), ["A0"]);
}

/// TASK-266: the successors of `A` over `r` and `s`, both below the functional `t`, are one node,
/// which the parent reaches over `r` and over `s`. The cache safety check looked at one of the
/// two edges only, so with a model of `D` cached the `all(s-, B)` of `D` was never sent up
/// and `A` came out satisfiable.
#[test]
fn cache_checks_every_edge_from_the_parent() {
    let mut kb = load_kb("cache-edges-both-roles-of-the-parent.ofn");
    let (a, d) = (repro_class(&mut kb, "A"), repro_class(&mut kb, "D"));
    assert!(kb.is_satisfiable(d).unwrap());
    assert!(!kb.is_satisfiable(a).unwrap());
}

/// A `some(d, "2")` at every node of a chain of `r`-successors (an exact cardinality with a data
/// value filler, an inverse functional role to make blocking pairwise) kept every node from being
/// blocked, since Block4 looked for the data value among the concepts of the blocker's literal
/// (TASK-261). HermiT and Pellet answer consistent.
#[test]
fn a_data_value_at_each_node_does_not_stop_blocking() {
    assert_eq!(
        consistent_within(
            "data-value-successor-blocks-nothing.ofn",
            std::time::Duration::from_secs(20)
        ),
        Some(true)
    );
}

/// TASK-270, from the funcinv tracing mode (ontologies 10797 and 13260, cut down): two runs that
/// went round for ever on a finished graph. In the first an edge from a node to its grandparent
/// (merged nodes) made three nodes queue each other after expansion. In the second, without the
/// caches, the sweep for nodes with work found some unblocked that were blocked again when
/// expanded, and that unblocked others, in turn. Pellet (first file) and HermiT (both) give the
/// one subsumption.
#[test]
fn a_finished_graph_is_not_expanded_for_ever() {
    for (file, sub, sup) in [
        ("funcinv-queue-cycle-grandparent.ofn", "A1", "A4"),
        ("funcinv-blocking-flags-never-settle.ofn", "A1", "A2"),
    ] {
        for caching in [true, false] {
            let (tx, rx) = std::sync::mpsc::channel();
            std::thread::spawn(move || {
                let _ = tx.send(subsumptions(file, caching));
            });
            let answer = rx.recv_timeout(std::time::Duration::from_secs(20));
            let iri = |name| format!("http://example.org/t#{name}");
            assert_eq!(
                answer,
                Ok(vec![(iri(sub), iri(sup))]),
                "{file}, caching {caching}"
            );
        }
    }
}

/// TASK-293. A rule can merge the node it is working on away: the min rule, by the edge to a new
/// successor (which is then pruned, unmerged), and a self restriction, at once. Each of these
/// panicked or lost an edge. Pellet agrees where it answers; it throws on
/// `self-restriction-merges-node-away` and wrongly finds the last consistent.
#[test]
fn rules_that_merge_their_own_node_away() {
    for (file, expected) in [
        ("min-successor-pruned.ofn", false),
        ("min-successor-pruned-small.ofn", true),
        ("min-successor-pruned-grouped.ofn", false),
        ("self-restriction-merges-node-away.ofn", true),
        ("self-restriction-merges-reused-successor.ofn", false),
        ("unfolding-merges-node-away.ofn", true),
    ] {
        assert_eq!(consistent(file), expected, "{file}");
    }
}

/// TASK-296. A maximum merged blockable neighbours of a nominal from different trees, as the
/// guess rule had left it to a maximum of another filler; pruning one tree then left an edge to a
/// pruned node, which a later merge added to (a panic; Pellet throws too). HermiT: consistent,
/// nothing unsatisfiable.
#[test]
fn a_merge_across_trees_leaves_no_edge_to_a_pruned_node() {
    let limit = std::time::Duration::from_secs(60);
    assert_eq!(
        unsat_classes_within("merge-prunes-cross-edge.ofn", limit),
        Some(vec![])
    );
}

/// TASK-296. The same gap in the guess rule missed an unsatisfiable class. HermiT: `C1` is
/// unsatisfiable; Pellet says it is not.
#[test]
fn a_maximum_of_another_filler_does_not_stop_a_guess() {
    assert_eq!(
        unsat_classes("guess-smaller-max-of-another-filler.ofn"),
        ["C1"]
    );
}

/// TASK-271. Small forms of Pellet 2.4 defects; the
/// expected answers are HermiT's, and Pellet gives the other answer on each.
#[test]
fn answers_pellet_gets_wrong_on_reduced_repros() {
    assert!(consistent("guess-predecessor-without-filler.ofn"));
    assert!(!consistent("guess-skipped-for-smaller-max.ofn"));
    assert!(!consistent("guess-skipped-for-other-nominals.ofn"));
    assert!(!consistent("negated-self-over-sub-role.ofn"));
    assert_eq!(unsat_classes("ancestor-never-requeued.ofn"), ["A"]);
    let successor = "negated-self-over-sub-role-successor.ofn";
    assert_eq!(unsat_classes(successor), ["Z"]);
}

/// TASK-297. A merge gave a node an edge to a child of another's subtree, which was then pruned:
/// the node kept the edge and its existential counted as met, so the contradiction its witness
/// would make was missed. Pellet and HermiT: inconsistent.
#[test]
fn a_node_whose_witness_is_pruned_gets_another() {
    assert!(!consistent("merge-prunes-only-witness.ofn"));
}

/// TASK-297. Pellet 2.4 says inconsistent; the file has a finite model, and HermiT agrees.
#[test]
fn a_model_with_a_forced_predecessor_that_pellet_misses() {
    assert!(consistent("pellet-inconsistent-identity-model.ofn"));
}

/// TASK-344. The shortcuts of CD classification (no top search for a completely defined class,
/// no bottom search for a primitive one) lost subsumptions that the tableau finds, most of them
/// in Java Pellet too (the `pellet-cd-*` files: a deviation from Pellet on purpose).
#[test]
fn cd_classification_finds_what_the_tableau_does() {
    for (file, sub, sup) in [
        ("pellet-cd-reflexive-universal.ofn", "A", "B"),
        ("pellet-cd-self-from-a-told-subsumer.ofn", "A", "B"),
        ("pellet-cd-choice-of-a-told-subsumer.ofn", "A", "B"),
        ("pellet-cd-negated-defined-name.ofn", "A", "B"),
        ("pellet-cd-successor-over-an-inverse.ofn", "A", "B"),
        ("cd-below-a-domain-class.ofn", "A", "C"),
        // TASK-235 listed this one as missed.
        (
            "cd-classification-misses-subsumption-of-completely-defined.ofn",
            "A",
            "B",
        ),
    ] {
        let (_, subsumptions) = el_classification(file);
        assert!(
            subsumptions.contains(&(sub.to_string(), sup.to_string())),
            "{file}: {sub} < {sup}"
        );
    }
}

/// TASK-347 (`blocking-chain-inverse.ofn`). With inverses only in role chains Pellet's subset
/// blocking calls the ontology consistent; HermiT agrees with us that it is not.
#[test]
fn blocking_counts_an_inverse_in_a_chain() {
    assert!(!consistent("blocking-chain-inverse.ofn"));
}

/// TASK-347 (`cache-key-negated-self.ofn`). `C` is unsatisfiable (HermiT too), but only without the
/// caches unless a node's negated self restrictions are part of what it is looked up by.
#[test]
fn cache_key_has_the_negated_self_restrictions() {
    let mut kb = load_kb("cache-key-negated-self.ofn");
    // As classification does, so that the cache has a model of `D`.
    let d = repro_class(&mut kb, "D");
    assert!(kb.is_satisfiable(d).unwrap());
    let c = repro_class(&mut kb, "C");
    assert!(!kb.is_satisfiable(c).unwrap());
}

/// TASK-349. A universal over `owl:topObjectProperty`, or what is one (a negated existential, a
/// property above it, a chain through it), says of every element what an individual says, so
/// class tests need the ABox though no nominal names an individual. Pellet leaves it out and
/// misses these (`docs/deviations.md`); HermiT agrees with the answers here.
#[test]
fn where_pellet_is_wrong_the_top_role_brings_in_the_abox() {
    let subsumes = |file: &str, sub: &str, sup: &str| {
        assert!(el_subsumes(file, sub, sup), "{file}: {sub} {sup}");
    };
    subsumes("pellet-top-abox-assertion.ofn", "C", "P");
    // `a` is an `A`, so everything is a `B`.
    for file in [
        "pellet-top-abox-axiom.ofn",
        "pellet-top-abox-super-role.ofn",
        "pellet-top-abox-rule.ofn",
    ] {
        subsumes(file, "C", "B");
    }
    subsumes("pellet-top-abox-chain.ofn", "C", "X");
    assert_eq!(unsat_classes("pellet-top-abox-not-some.ofn"), ["A", "B"]);
}

/// TASK-349. No role assertion relates `a` and `b`, but `a` says that nothing is a `C`.
#[test]
fn the_top_role_relates_individuals_asserted_nothing_of_each_other() {
    assert!(!consistent("top-abox-individuals-inconsistent.ofn"));
}

use super::*;
use crate::taxonomy::printer;

fn set(xs: &[&'static str]) -> BTreeSet<&'static str> {
    xs.iter().copied().collect()
}

fn tax() -> Taxonomy<&'static str> {
    Taxonomy::new("Thing", "Nothing")
}

/// Thing > A > {B = B2, C}; Thing > D.
fn diamond() -> Taxonomy<&'static str> {
    let mut t = tax();
    t.add_leaf("A");
    t.add_node(vec!["B", "B2"], &["A"], &[], false);
    t.add_node(vec!["C"], &["A"], &[], false);
    t.add_leaf("D");
    t
}

#[test]
fn empty_taxonomy() {
    let t = tax();
    assert_eq!(t.node(t.top()).subs(), &BTreeSet::from([t.bottom()]));
    assert_eq!(t.flattened_subs(&"Thing", true), set(&["Nothing"]));
    assert_eq!(t.flattened_supers(&"Nothing", false), set(&["Thing"]));
}

#[test]
fn leaf_goes_between_top_and_bottom() {
    let mut t = tax();
    t.add_leaf("A");
    assert_eq!(t.flattened_supers(&"A", true), set(&["Thing"]));
    assert_eq!(t.flattened_subs(&"A", true), set(&["Nothing"]));
    assert_eq!(t.node(t.top()).subs().len(), 1);
    assert_eq!(t.subs(&"Thing", true).len(), 1);
}

#[test]
fn direct_and_indirect_queries() {
    let t = diamond();
    assert_eq!(t.flattened_subs(&"Thing", true), set(&["A", "D"]));
    assert_eq!(
        t.flattened_subs(&"Thing", false),
        set(&["A", "B", "B2", "C", "D", "Nothing"])
    );
    assert_eq!(t.flattened_supers(&"C", true), set(&["A"]));
    assert_eq!(t.flattened_supers(&"C", false), set(&["A", "Thing"]));
    assert_eq!(t.flattened_supers(&"B2", true), set(&["A"]));
    assert!(t.flattened_subs(&"nope", false).is_empty());
}

#[test]
fn equivalents() {
    let t = diamond();
    assert_eq!(t.equivalents(&"B"), set(&["B2"]));
    assert_eq!(t.equivalents(&"A"), set(&[]));
    assert_eq!(t.is_equivalent(&"B", &"B2"), Bool::True);
    assert_eq!(t.is_equivalent(&"B", &"C"), Bool::False);
    assert_eq!(t.is_equivalent(&"B", &"zzz"), Bool::Unknown);
    let mut t = t;
    t.add_equivalent(&"D", "D2");
    assert_eq!(t.equivalents(&"D2"), set(&["D"]));
    assert_eq!(t.flattened_subs(&"Thing", true), set(&["A", "D", "D2"]));
}

#[test]
fn sub_node_of() {
    let t = diamond();
    assert_eq!(t.is_sub_node_of(&"B", &"A"), Bool::True);
    assert_eq!(t.is_sub_node_of(&"B", &"Thing"), Bool::True);
    assert_eq!(t.is_sub_node_of(&"A", &"B"), Bool::False);
    assert_eq!(t.is_sub_node_of(&"B", &"B2"), Bool::True);
    assert_eq!(t.is_sub_node_of(&"B", &"D"), Bool::False);
    assert_eq!(t.is_sub_node_of(&"B", &"zzz"), Bool::Unknown);
}

#[test]
fn add_node_between_removes_redundant_links() {
    let mut t = diamond();
    // M sits between A and {B, C}.
    t.add_node(vec!["M"], &["A"], &["B", "C"], false);
    assert_eq!(t.flattened_subs(&"A", true), set(&["M"]));
    assert_eq!(t.flattened_supers(&"B", true), set(&["M"]));
    assert_eq!(
        t.flattened_subs(&"A", false),
        set(&["M", "B", "B2", "C", "Nothing"])
    );
}

#[test]
fn multiple_supers() {
    let mut t = diamond();
    t.add_node(vec!["E"], &["B", "D"], &[], false);
    assert_eq!(t.flattened_supers(&"E", true), set(&["B", "B2", "D"]));
    assert_eq!(
        t.flattened_supers(&"E", false),
        set(&["A", "B", "B2", "D", "Thing"])
    );
    assert_eq!(t.flattened_subs(&"D", true), set(&["E"]));
}

#[test]
fn add_super_relinks_and_tidies_top_and_bottom() {
    let mut t = tax();
    t.add_leaf("A");
    t.add_leaf("B");
    t.add_super(&"B", &"A");
    assert_eq!(t.flattened_subs(&"Thing", true), set(&["A"]));
    assert_eq!(t.flattened_subs(&"A", true), set(&["B"]));
    assert_eq!(t.flattened_supers(&"B", true), set(&["A"]));
}

#[test]
#[should_panic(expected = "equivalent")]
fn add_super_rejects_equivalents() {
    let mut t = diamond();
    t.add_super(&"B", &"B2");
}

#[test]
fn remove_reattaches_subs() {
    let mut t = diamond();
    t.remove(&"A");
    assert!(!t.contains(&"A"));
    assert_eq!(
        t.flattened_subs(&"Thing", true),
        set(&["B", "B2", "C", "D"])
    );
    assert_eq!(t.flattened_supers(&"C", true), set(&["Thing"]));
    assert_eq!(t.nodes().count(), 5);
}

#[test]
fn remove_one_of_several_equivalents() {
    let mut t = diamond();
    t.remove(&"B");
    assert_eq!(*t.node(t.node_of(&"B2").unwrap()).name(), "B2");
    assert_eq!(t.flattened_subs(&"A", true), set(&["B2", "C"]));
}

#[test]
fn hidden_nodes_are_invisible_to_queries() {
    let mut t = tax();
    t.add_leaf("A");
    let h = t.add_node(vec!["H"], &["A"], &[], true);
    // Hidden: links one way only.
    assert!(t.node(h).supers().contains(&t.node_of(&"A").unwrap()));
    assert_eq!(t.flattened_subs(&"A", false), set(&["Nothing"]));
    assert_eq!(t.flattened_supers(&"H", false), set(&["A", "Thing"]));
    assert_eq!(t.is_sub_node_of(&"H", &"A"), Bool::True);
    assert_eq!(t.is_sub_node_of(&"A", &"H"), Bool::False);
}

#[test]
fn unsat_equivalent_to_bottom() {
    let mut t = diamond();
    t.add_equivalent(&"Nothing", "U");
    assert_eq!(t.equivalents(&"Nothing"), set(&["U"]));
    assert_eq!(
        t.flattened_supers(&"U", true),
        t.flattened_supers(&"Nothing", true)
    );
}

fn thing_tax() -> Taxonomy<&'static str> {
    // Mirrors gold-standard/samples/small: A < B = E < C, D free.
    let mut t = tax();
    t.add_leaf("C");
    t.add_node(vec!["B", "E"], &["C"], &[], false);
    t.add_node(vec!["A"], &["B"], &[], false);
    t.add_leaf("D");
    t
}

#[test]
fn tree_printer() {
    let t = thing_tax();
    let expected = "\n Thing\n    C\n       B = E\n          A\n    D\n\n";
    assert_eq!(printer::tree(&t), expected);
}

#[test]
fn tree_printer_shows_unsat_last() {
    let mut t = tax();
    t.add_leaf("A");
    t.add_equivalent(&"Nothing", "U");
    assert_eq!(printer::tree(&t), "\n Thing\n    A\n Nothing = U\n\n");
}

#[test]
fn tsv_matches_gold_standard_sample() {
    let iri = |s: &&str| format!("http://example.org/t#{s}");
    let t = thing_tax();
    let got = printer::tsv(&t, |s| {
        if *s == "Thing" {
            "http://www.w3.org/2002/07/owl#Thing".into()
        } else {
            iri(s)
        }
    });
    let want = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/gold-standard/samples/small.tsv"
    ))
    .unwrap();
    assert_eq!(got, want);
}

#[test]
fn tsv_unsat_matches_gold_standard_sample() {
    // gold-standard/samples/unsat: E < A, B free, C and D unsatisfiable.
    let mut t = tax();
    t.add_leaf("A");
    t.add_leaf("B");
    t.add_node(vec!["E"], &["A"], &[], false);
    t.add_equivalent(&"Nothing", "C");
    t.add_equivalent(&"Nothing", "D");
    let got = printer::tsv(&t, |s| match *s {
        "Thing" => "http://www.w3.org/2002/07/owl#Thing".into(),
        s => format!("http://example.org/u#{s}"),
    });
    let want = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/gold-standard/samples/unsat.tsv"
    ))
    .unwrap();
    assert_eq!(got, want);
}

#[test]
fn the_tree_of_a_deep_chain_is_printed_without_recursion() {
    let n: usize = 2_000;
    let tree = crate::test_support::on_small_stack(move || {
        let mut t: Taxonomy<String> = Taxonomy::new("Thing".into(), "Nothing".into());
        for i in 0..n {
            let sups: Vec<String> = i
                .checked_sub(1)
                .map(|j| format!("C{j}"))
                .into_iter()
                .collect();
            t.add_node(vec![format!("C{i}")], &sups, &[], false);
        }
        printer::tree(&t)
    });
    let lines: Vec<&str> = tree.lines().collect();
    assert_eq!(lines.len(), n + 3);
    assert_eq!(lines[1], " Thing");
    assert_eq!(lines[n + 1], format!("{}C{}", " ".repeat(3 * n + 1), n - 1));
}

#[test]
fn merge_makes_equivalents_and_keeps_neighbours() {
    let mut t = diamond();
    // C is below A and D below Thing; merging them leaves one node below A.
    let (c, d) = (t.node_of(&"C").unwrap(), t.node_of(&"D").unwrap());
    t.merge(c, d);
    assert_eq!(t.equivalents(&"C"), set(&["D"]));
    assert_eq!(t.flattened_supers(&"D", true), set(&["A"]));
    assert_eq!(t.flattened_subs(&"Thing", true), set(&["A"]));
    // Merging with top absorbs the node: its elements are equivalent to Thing.
    let a = t.node_of(&"A").unwrap();
    t.merge(t.top(), a);
    assert_eq!(t.equivalents(&"Thing"), set(&["A"]));
    assert_eq!(t.flattened_subs(&"A", true), set(&["B", "B2", "C", "D"]));
}

#[test]
fn a_super_link_that_makes_a_cycle_merges_it() {
    let mut t = tax();
    for x in ["A", "B", "C"] {
        t.add_leaf(x);
    }
    t.add_super(&"A", &"B");
    t.add_super(&"B", &"C");
    assert_eq!(t.flattened_supers(&"A", true), set(&["B"]));
    t.add_super(&"C", &"A");
    let c = t.node_of(&"C").unwrap();
    t.remove_cycles(c);
    assert_eq!(t.equivalents(&"A"), set(&["B", "C"]));
    assert_eq!(t.flattened_supers(&"A", true), set(&["Thing"]));
    assert_eq!(t.flattened_subs(&"A", true), set(&["Nothing"]));
    // a link to bottom makes the class unsatisfiable
    t.add_leaf("D");
    t.add_super(&"D", &"Nothing");
    let d = t.node_of(&"D").unwrap();
    t.remove_cycles(d);
    assert_eq!(t.equivalents(&"Nothing"), set(&["D"]));
}

#[test]
fn lca_and_topological_sort() {
    let t = diamond();
    assert_eq!(t.compute_lca(&["B", "C"]), Some(vec!["A"]));
    assert_eq!(t.compute_lca(&["B", "D"]), Some(vec!["Thing"]));
    assert_eq!(t.compute_lca(&[]), None);
    let sorted = t.topological_sort();
    let at = |x| sorted.iter().position(|e| *e == x).unwrap();
    assert_eq!(sorted.len(), 7);
    assert!(at("Thing") < at("A") && at("A") < at("B") && at("A") < at("C"));
    assert!(at("B") + 1 == at("B2") || at("B2") + 1 == at("B"));
    assert_eq!(sorted[6], "Nothing");
}

#[test]
fn cycles_in_a_deep_chain_are_found_without_recursion() {
    let n: usize = 3_000;
    let closed = crate::test_support::on_small_stack(move || {
        let mut t: Taxonomy<usize> = Taxonomy::new(usize::MAX, usize::MAX - 1);
        for i in 0..n {
            t.add_leaf(i);
        }
        for i in 1..n {
            t.add_super(&(i - 1), &i);
            let node = t.node_of(&(i - 1)).unwrap();
            t.remove_cycles(node);
        }
        t.add_super(&(n - 1), &0);
        let last = t.node_of(&(n - 1)).unwrap();
        t.remove_cycles(last);
        t.equivalents(&0).len()
    });
    assert_eq!(closed, n - 1);
}

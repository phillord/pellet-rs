use std::collections::{BTreeSet, HashMap};

use super::*;

/// A told-subsumption stub: direct told edges, closed transitively.
struct Told(HashMap<&'static str, Vec<&'static str>>);

impl Told {
    fn new(edges: &[(&'static str, &'static str)]) -> Self {
        let mut m: HashMap<_, Vec<_>> = HashMap::new();
        for &(sub, sup) in edges {
            m.entry(sub).or_default().push(sup);
        }
        Told(m)
    }
}

impl Subsumption<&'static str> for Told {
    fn is_subsumed_by(&mut self, sub: &&'static str, sup: &&'static str) -> bool {
        let mut stack = vec![*sub];
        let mut seen = HashSet::default();
        while let Some(x) = stack.pop() {
            if x == *sup {
                return true;
            }
            if seen.insert(x) {
                stack.extend(self.0.get(x).into_iter().flatten().copied());
            }
        }
        false
    }
}

fn builder(
    classes: &[&'static str],
    edges: &[(&'static str, &'static str)],
) -> PoTaxonomyBuilder<&'static str, SubsumptionOrder<Told>> {
    PoTaxonomyBuilder::new(
        "Thing",
        "Nothing",
        classes.to_vec(),
        SubsumptionOrder(Told::new(edges)),
    )
}

fn set(xs: &[&'static str]) -> BTreeSet<&'static str> {
    xs.iter().copied().collect()
}

#[test]
fn compare_maps_subsumption_to_order() {
    let mut o = SubsumptionOrder(Told::new(&[("A", "B"), ("C", "D"), ("D", "C")]));
    assert_eq!(o.compare(&"A", &"B"), Order::Less);
    assert_eq!(o.compare(&"B", &"A"), Order::Greater);
    assert_eq!(o.compare(&"C", &"D"), Order::Equal);
    assert_eq!(o.compare(&"A", &"C"), Order::Incomparable);
}

#[test]
fn classifies_told_hierarchy_in_any_order() {
    let edges = [("B", "A"), ("C", "A"), ("D", "B"), ("D", "C"), ("E", "B")];
    let classes = ["A", "B", "C", "D", "E"];
    // Insert in several orders: the taxonomy must not depend on it.
    for order in [
        ["A", "B", "C", "D", "E"],
        ["D", "E", "C", "B", "A"],
        ["C", "A", "E", "D", "B"],
    ] {
        let mut b = builder(&order, &edges);
        assert!(b.classify());
        let t = b.taxonomy();
        assert_eq!(t.flattened_supers(&"A", true), set(&["Thing"]));
        assert_eq!(t.flattened_subs(&"A", true), set(&["B", "C"]));
        assert_eq!(t.flattened_supers(&"D", true), set(&["B", "C"]));
        assert_eq!(t.flattened_supers(&"E", true), set(&["B"]));
        assert_eq!(t.flattened_subs(&"D", true), set(&["Nothing"]));
        assert_eq!(t.flattened_subs(&"C", true), set(&["D"]));
        assert_eq!(t.elements().count(), classes.len() + 2);
    }
}

#[test]
fn equivalent_classes_share_a_node() {
    let mut b = builder(&["A", "B", "C"], &[("B", "A"), ("A", "B"), ("C", "A")]);
    assert!(b.classify());
    let t = b.taxonomy();
    assert_eq!(t.equivalents(&"A"), set(&["B"]));
    assert_eq!(t.flattened_subs(&"A", true), set(&["C"]));
}

#[test]
fn classify_one_extends_the_taxonomy() {
    let mut b = builder(&[], &[("B", "A"), ("C", "B")]);
    b.classify_one(&"A");
    b.classify_one(&"C");
    b.classify_one(&"B");
    b.classify_one(&"B");
    let t = b.taxonomy();
    assert_eq!(t.flattened_supers(&"C", true), set(&["B"]));
    assert_eq!(t.flattened_subs(&"A", true), set(&["B"]));
}

#[test]
fn closure_is_accepted_as_subsumption() {
    let told = |a: &&'static str, b: &&'static str| a == b || (*a, *b) == ("B", "A");
    let mut b = PoTaxonomyBuilder::new("Thing", "Nothing", vec!["A", "B"], SubsumptionOrder(told));
    assert!(b.classify());
    assert_eq!(b.taxonomy().flattened_supers(&"B", true), set(&["A"]));
}

#[test]
fn monitor_sees_progress_and_can_cancel() {
    #[derive(Default)]
    struct Log(std::rc::Rc<std::cell::RefCell<Vec<String>>>, bool);
    impl ProgressMonitor for Log {
        fn task_started(&mut self, n: usize) {
            self.0.borrow_mut().push(format!("start {n}"));
        }
        fn progress(&mut self, d: usize) {
            self.0.borrow_mut().push(format!("done {d}"));
        }
        fn task_finished(&mut self) {
            self.0.borrow_mut().push("finish".into());
        }
        fn is_canceled(&self) -> bool {
            self.1
        }
    }
    let log = Log::default();
    let events = log.0.clone();
    let mut b = builder(&["A", "B"], &[]);
    b.base_mut().set_monitor(Some(Box::new(log)));
    assert!(b.classify());
    assert_eq!(*events.borrow(), ["start 2", "done 1", "done 2", "finish"]);

    let mut b = builder(&["A"], &[]);
    b.base_mut()
        .set_monitor(Some(Box::new(Log(Default::default(), true))));
    assert!(!b.classify());
    assert!(!b.taxonomy().contains(&"A"));
}

#[test]
fn reset_starts_again() {
    let mut b = builder(&["A"], &[]);
    b.classify();
    assert!(b.taxonomy().contains(&"A"));
    b.base_mut().reset(vec!["B"]);
    assert!(!b.taxonomy().contains(&"A"));
    assert_eq!(b.base_mut().classes(), ["B"]);
    b.base_mut().set_monitor(None);
}

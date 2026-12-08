//! Explanations (justifications) by the black box and hitting set tree.

use std::collections::BTreeSet;
use std::time::Duration;

use horned_owl::io::{ofn, ParserConfiguration};
use horned_owl::model::{
    AnnotatedComponent, Build, ClassExpression, Component, Individual, MutableOntology, RcStr,
};
use horned_owl::ontology::set::SetOntology;
use pellet::reasoner::{OWL_NOTHING, OWL_THING};
use pellet::{classify, explain, explain_all, Entailment, Error, Interruption, Options};

type Ont = SetOntology<RcStr>;
type Justification = BTreeSet<AnnotatedComponent<RcStr>>;

fn parse(body: &str) -> Ont {
    let text =
        format!("Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n{body}\n)");
    ofn::reader::read(
        &mut text.as_bytes(),
        ParserConfiguration::new(Build::<RcStr>::new()),
    )
    .unwrap()
    .0
}

fn class(name: &str) -> ClassExpression<RcStr> {
    ClassExpression::Class(Build::new().class(format!("http://example.org/t#{name}")))
}

fn sub(a: &str, b: &str) -> Entailment<RcStr> {
    Entailment::SubClassOf {
        sub: class(a),
        sup: class(b),
    }
}

/// The axioms of `body` (without the ontology header), to compare with a justification.
fn axioms_of(body: &str) -> BTreeSet<AnnotatedComponent<RcStr>> {
    parse(body)
        .iter()
        .filter(|a| !matches!(a.component, Component::OntologyID(_)))
        .cloned()
        .collect()
}

fn same(j: &BTreeSet<AnnotatedComponent<RcStr>>, body: &str) {
    assert_eq!(j, &axioms_of(body));
}

#[test]
fn single_justification_ignores_irrelevant_axioms() {
    let o = parse(
        "SubClassOf(:A :B) SubClassOf(:B :C) SubClassOf(:A :X) SubClassOf(:Y :Z) \
         SubClassOf(:C :W)",
    );
    let j = explain(&o, &sub("A", "C"), Options::default())
        .unwrap()
        .unwrap();
    same(&j, "SubClassOf(:A :B) SubClassOf(:B :C)");
}

#[test]
fn not_entailed_has_no_justification() {
    let o = parse("SubClassOf(:A :B) SubClassOf(:B :C)");
    assert_eq!(
        explain(&o, &sub("C", "A"), Options::default()).unwrap(),
        None
    );
    let all = explain_all(&o, &sub("C", "A"), None, Options::default()).unwrap();
    assert!(all.justifications.is_empty());
    assert_eq!(all.stopped, None);
}

#[test]
fn all_justifications_by_hitting_set_tree() {
    let o = parse(
        "SubClassOf(:A :B) SubClassOf(:B :D) SubClassOf(:A :C) SubClassOf(:C :D) \
         EquivalentClasses(:A :D) SubClassOf(:Q :R)",
    );
    let all = explain_all(&o, &sub("A", "D"), None, Options::default()).unwrap();
    assert_eq!(all.stopped, None);
    let mut found = all.justifications.clone();
    let mut expected = vec![
        axioms_of("SubClassOf(:A :B) SubClassOf(:B :D)"),
        axioms_of("SubClassOf(:A :C) SubClassOf(:C :D)"),
        axioms_of("EquivalentClasses(:A :D)"),
    ];
    found.sort_by_key(|o| o.len());
    expected.sort_by_key(|o| o.len());
    assert_eq!(found.len(), 3);
    for e in &expected {
        assert!(found.contains(e), "missing {e:?}");
    }
    let limited = explain_all(&o, &sub("A", "D"), Some(2), Options::default()).unwrap();
    assert_eq!(limited.justifications.len(), 2);
    let none = explain_all(&o, &sub("A", "D"), Some(0), Options::default()).unwrap();
    assert!(none.justifications.is_empty());
}

/// Each justification entails the subsumption and no proper subset does.
#[test]
fn justifications_are_minimal_with_the_tableau() {
    let o = parse(
        "SubClassOf(:A ObjectUnionOf(:B :C)) SubClassOf(:B :D) SubClassOf(:C :D) \
         SubClassOf(:A :D2) SubClassOf(:D2 :D) SubClassOf(:D :E)",
    );
    let target = sub("A", "E");
    let all = explain_all(&o, &target, None, Options::default()).unwrap();
    assert_eq!(all.justifications.len(), 2);
    let entails = |j: &BTreeSet<AnnotatedComponent<RcStr>>| {
        let mut o = Ont::default();
        for a in j {
            o.insert(a.clone());
        }
        let h = classify(&o).unwrap();
        h.is_subclass_of(
            &Build::<RcStr>::new().iri("http://example.org/t#A"),
            &Build::<RcStr>::new().iri("http://example.org/t#E"),
        )
    };
    for j in &all.justifications {
        assert!(entails(j));
        for leave in j {
            let mut smaller = j.clone();
            smaller.remove(leave);
            assert!(!entails(&smaller), "{j:?} is not minimal");
        }
    }
}

#[test]
fn unsatisfiable_class() {
    let o = parse(
        "SubClassOf(:A :B) SubClassOf(:A :C) DisjointClasses(:B :C) SubClassOf(:A :Z) \
         SubClassOf(:U :V)",
    );
    let j = explain(
        &o,
        &Entailment::Unsatisfiable(class("A")),
        Options::default(),
    )
    .unwrap()
    .unwrap();
    same(
        &j,
        "SubClassOf(:A :B) SubClassOf(:A :C) DisjointClasses(:B :C)",
    );
}

#[test]
fn inconsistency_and_instances() {
    let o = parse(
        "ClassAssertion(:A :a) ClassAssertion(:B :a) DisjointClasses(:A :B) \
         ClassAssertion(:K :b) SubClassOf(:K :L)",
    );
    let j = explain(&o, &Entailment::Inconsistent, Options::default())
        .unwrap()
        .unwrap();
    same(
        &j,
        "ClassAssertion(:A :a) ClassAssertion(:B :a) DisjointClasses(:A :B)",
    );

    let o = parse("ClassAssertion(:K :b) SubClassOf(:K :L) ClassAssertion(:K :c)");
    let b = Individual::Named(Build::<RcStr>::new().named_individual("http://example.org/t#b"));
    let instance = Entailment::ClassAssertion {
        individual: b,
        class: class("L"),
    };
    let j = explain(&o, &instance, Options::default()).unwrap().unwrap();
    same(&j, "ClassAssertion(:K :b) SubClassOf(:K :L)");
}

#[test]
fn an_inconsistent_ontology_explains_only_its_inconsistency() {
    // As Pellet, which throws for every other question (both explanation methods).
    let o = parse(
        "ClassAssertion(:A :a) ClassAssertion(:B :a) DisjointClasses(:A :B) SubClassOf(:X :Y)",
    );
    let thing = ClassExpression::Class(Build::<RcStr>::new().class(OWL_THING));
    let nothing = ClassExpression::Class(Build::<RcStr>::new().class(OWL_NOTHING));
    let a = Individual::Named(Build::<RcStr>::new().named_individual("http://example.org/t#a"));
    for options in [Options::default(), black_box()] {
        for target in [
            Entailment::Inconsistent,
            Entailment::Unsatisfiable(thing.clone()),
            Entailment::SubClassOf {
                sub: thing.clone(),
                sup: nothing.clone(),
            },
        ] {
            let j = explain(&o, &target, options.clone()).unwrap().unwrap();
            same(
                &j,
                "ClassAssertion(:A :a) ClassAssertion(:B :a) DisjointClasses(:A :B)",
            );
        }
        for target in [
            sub("X", "Y"),
            sub("X", "Q"),
            Entailment::Unsatisfiable(class("X")),
            Entailment::ClassAssertion {
                individual: a.clone(),
                class: class("Y"),
            },
        ] {
            assert_eq!(
                explain(&o, &target, options.clone()),
                Err(Error::Inconsistent),
                "{target:?}"
            );
            assert_eq!(
                explain_all(&o, &target, None, options.clone()),
                Err(Error::Inconsistent),
                "{target:?}"
            );
        }
    }
}

#[test]
fn a_timeout_or_interrupt_stops_the_search() {
    let o = parse("SubClassOf(:A :B) SubClassOf(:B :C)");
    let options = Options {
        timeout: Some(Duration::ZERO),
        ..Options::default()
    };
    let e = explain(&o, &sub("A", "C"), options).unwrap_err();
    assert_eq!(e.interruption(), Some(Interruption::TimedOut));

    // Too long for the clock to hold: no deadline.
    let options = Options {
        timeout: Some(Duration::MAX),
        ..Options::default()
    };
    assert!(explain(&o, &sub("A", "C"), options).unwrap().is_some());

    let options = Options::default();
    options.interrupt.cancel();
    let e = explain_all(&o, &sub("A", "C"), None, options).unwrap_err();
    assert_eq!(e.interruption(), Some(Interruption::Cancelled));
}

#[test]
fn component_kinds_are_not_lost() {
    // Declarations and annotations are not axioms of a justification.
    let o = parse("Declaration(Class(:A)) Declaration(Class(:B)) SubClassOf(:A :B)");
    let j = explain(&o, &sub("A", "B"), Options::default())
        .unwrap()
        .unwrap();
    assert_eq!(j.len(), 1);
    assert!(matches!(
        j.iter().next().unwrap().component,
        Component::SubClassOf(_)
    ));
}

#[test]
fn an_entailment_that_does_not_hold_has_no_explanation() {
    let o = parse("SubClassOf(:A :B)");
    assert_eq!(explain(&o, &sub("A", "Z"), Options::default()), Ok(None));
}

fn black_box() -> Options {
    Options {
        glass_box: false,
        ..Options::default()
    }
}

/// TASK-275. What holds of every ontology needs no axiom, however the search gets there.
#[test]
fn a_tautology_is_explained_by_no_axioms() {
    let o = parse("SubClassOf(:A :B) SubClassOf(:B :C) SubClassOf(:C ObjectUnionOf(:A :B))");
    for options in [Options::default(), black_box()] {
        let j = explain(&o, &sub("A", "A"), options.clone()).unwrap();
        assert_eq!(j, Some(Justification::new()), "{options:?}");
        let all = explain_all(&o, &sub("A", "A"), None, options).unwrap();
        assert_eq!(all.justifications, [Justification::new()]);
    }
}

/// A small pseudo-random ontology over classes A0..A4, roles r0, r1 and individuals a, b.
fn random_ontology(seed: u64) -> String {
    let mut state = seed
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    let mut next = move |n: u64| {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 33) % n
    };
    let ce = |next: &mut dyn FnMut(u64) -> u64, depth: u32| -> String {
        fn go(next: &mut dyn FnMut(u64) -> u64, depth: u32) -> String {
            let c = format!(":A{}", next(5));
            if depth == 0 {
                return c;
            }
            match next(9) {
                0 => format!("ObjectComplementOf({c})"),
                1 => format!(
                    "ObjectSomeValuesFrom(:r{} {})",
                    next(2),
                    go(next, depth - 1)
                ),
                2 => format!("ObjectAllValuesFrom(:r{} {})", next(2), go(next, depth - 1)),
                3 => format!("ObjectUnionOf({c} {})", go(next, depth - 1)),
                4 => format!("ObjectIntersectionOf({c} {})", go(next, depth - 1)),
                5 => format!("ObjectMaxCardinality(1 :r{})", next(2)),
                _ => c,
            }
        }
        go(next, depth)
    };
    let mut out = String::new();
    for _ in 0..(4 + next(6)) {
        let (l, r) = (ce(&mut next, 1), ce(&mut next, 2));
        out += &match next(8) {
            0 => format!("DisjointClasses(:A{} :A{})\n", next(5), next(5)),
            1 => format!("SubObjectPropertyOf(:r{} :r{})\n", next(2), next(2)),
            2 => format!("SubObjectPropertyOf(:r{} :r{})\n", next(2), next(2)),
            3 => format!("ObjectPropertyDomain(:r{} :A{})\n", next(2), next(5)),
            4 => format!("ClassAssertion({l} :{})\n", ["a", "b"][next(2) as usize]),
            5 => format!("ObjectPropertyAssertion(:r{} :a :b)\n", next(2)),
            _ => format!("SubClassOf({l} {r})\n"),
        };
    }
    out
}

/// The glass box and the black box find the same justifications, and each is a justification.
#[test]
fn glass_box_and_black_box_agree() {
    let mut explained = 0;
    for seed in 0..200 {
        let body = random_ontology(seed);
        let o = parse(&body);
        let mut targets = vec![Entailment::Inconsistent, sub("A0", "A1"), sub("A2", "A3")];
        targets.push(Entailment::Unsatisfiable(class("A4")));
        targets.push(Entailment::ClassAssertion {
            individual: Individual::Named(Build::new().named_individual("http://example.org/t#a")),
            class: class("A1"),
        });
        for target in &targets {
            let limit = Duration::from_secs(10);
            let run = |options: Options| {
                let options = Options {
                    timeout: Some(limit),
                    ..options
                };
                explain_all(&o, target, None, options)
            };
            let (glass, black) = (run(Options::default()), run(black_box()));
            let (Ok(glass), Ok(black)) = (glass, black) else {
                continue; // declined, timed out or an inconsistent ontology
            };
            if glass.stopped.is_some() || black.stopped.is_some() {
                continue;
            }
            let set = |e: &pellet::Explanations<RcStr>| {
                e.justifications.iter().cloned().collect::<BTreeSet<_>>()
            };
            assert_eq!(set(&glass), set(&black), "{target:?} in\n{body}");
            explained += glass.justifications.len();
        }
    }
    assert!(explained > 50, "only {explained} justifications tested");
}

/// A small pseudo-random EL ontology over classes A0..A4, roles r0, r1 and individuals a, b:
/// conjunctions, existentials, sub-roles, transitivity, role chains, domains, ranges,
/// disjointness and assertions.
fn random_el_ontology(seed: u64) -> String {
    let mut state = seed
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    let mut next = move |n: u64| {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 33) % n
    };
    fn ce(next: &mut dyn FnMut(u64) -> u64, depth: u32) -> String {
        let c = format!(":A{}", next(5));
        if depth == 0 {
            return c;
        }
        match next(5) {
            0 => format!(
                "ObjectSomeValuesFrom(:r{} {})",
                next(2),
                ce(next, depth - 1)
            ),
            1 => format!("ObjectIntersectionOf({c} {})", ce(next, depth - 1)),
            _ => c,
        }
    }
    let mut out = String::new();
    for _ in 0..(5 + next(8)) {
        let (l, r) = (ce(&mut next, 2), ce(&mut next, 2));
        out += &match next(12) {
            0 => format!("DisjointClasses(:A{} :A{})\n", next(5), next(5)),
            1 => format!("SubObjectPropertyOf(:r{} :r{})\n", next(2), next(2)),
            2 => match next(3) {
                0 => format!("TransitiveObjectProperty(:r{})\n", next(2)),
                1 => format!("SubObjectPropertyOf(:r{} :r{})\n", next(2), next(2)),
                _ => format!(
                    "SubObjectPropertyOf(ObjectPropertyChain(:r{} :r{}) :r{})\n",
                    next(2),
                    next(2),
                    next(2)
                ),
            },
            3 => format!("ObjectPropertyDomain(:r{} :A{})\n", next(2), next(5)),
            4 => format!("ObjectPropertyRange(:r{} :A{})\n", next(2), next(5)),
            5 => format!("ClassAssertion({l} :{})\n", ["a", "b"][next(2) as usize]),
            6 => format!("ObjectPropertyAssertion(:r{} :a :b)\n", next(2)),
            7 => format!(
                "ClassAssertion(:A{} :{})\n",
                next(5),
                ["a", "b"][next(2) as usize]
            ),
            8 => format!("EquivalentClasses(:A{} {l})\n", next(5)),
            _ => format!("SubClassOf({l} {r})\n"),
        };
    }
    out
}

/// On EL ontologies the glass box is the EL saturation's trace, shrunk. It finds the same
/// justifications as the black box (which runs the tableau), so the trace is sufficient and the
/// saturation agrees with the tableau on every test the shrinking makes.
#[test]
fn glass_box_and_black_box_agree_on_el() {
    let mut explained = 0;
    let seeds: u64 = std::env::var("EL_EXPLAIN_RANDOM")
        .ok()
        .and_then(|n| n.parse().ok())
        .unwrap_or(300);
    for seed in 0..seeds {
        let body = random_el_ontology(seed);
        let o = parse(&body);
        let some = |r: &str, c: &str| ClassExpression::ObjectSomeValuesFrom {
            ope: horned_owl::model::ObjectPropertyExpression::ObjectProperty(
                Build::new().object_property(format!("http://example.org/t#{r}")),
            ),
            bce: Box::new(class(c)),
        };
        let mut targets = vec![
            Entailment::Inconsistent,
            sub("A0", "A1"),
            sub("A2", "A3"),
            sub("A4", "A0"),
            Entailment::SubClassOf {
                sub: class("A1"),
                sup: some("r0", "A2"),
            },
            Entailment::SubClassOf {
                sub: some("r1", "A3"),
                sup: class("A4"),
            },
            Entailment::Unsatisfiable(class("A4")),
            Entailment::Unsatisfiable(some("r0", "A0")),
        ];
        targets.push(Entailment::ClassAssertion {
            individual: Individual::Named(Build::new().named_individual("http://example.org/t#a")),
            class: class("A1"),
        });
        targets.push(Entailment::ClassAssertion {
            individual: Individual::Named(Build::new().named_individual("http://example.org/t#b")),
            class: some("r0", "A2"),
        });
        for target in &targets {
            let run = |options: Options| {
                let options = Options {
                    timeout: Some(Duration::from_secs(10)),
                    ..options
                };
                explain_all(&o, target, None, options)
            };
            let (glass, black) = (run(Options::default()), run(black_box()));
            let (Ok(glass), Ok(black)) = (glass, black) else {
                continue; // declined, timed out or an inconsistent ontology
            };
            if glass.stopped.is_some() || black.stopped.is_some() {
                continue;
            }
            let set = |e: &pellet::Explanations<RcStr>| {
                e.justifications.iter().cloned().collect::<BTreeSet<_>>()
            };
            let (g, b) = (set(&glass), set(&black));
            if g != b {
                let show = |s: &BTreeSet<Justification>, o: &BTreeSet<Justification>| {
                    s.difference(o)
                        .map(|j| {
                            j.iter()
                                .map(|a| {
                                    format!("{:?}", a.component)
                                        .replace("http://example.org/t#", "")
                                })
                                .collect::<Vec<_>>()
                                .join("\n    ")
                        })
                        .collect::<Vec<_>>()
                        .join("\n  --\n    ")
                };
                panic!(
                    "{target:?} in\n{body}\nonly glass:\n    {}\nonly black:\n    {}",
                    show(&g, &b),
                    show(&b, &g)
                );
            }
            explained += glass.justifications.len();
        }
    }
    assert!(explained > 100, "only {explained} justifications tested");
}

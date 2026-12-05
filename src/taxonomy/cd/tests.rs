use super::*;
use crate::kb::load::load;
use crate::taxonomy::{printer, Bool};
use crate::test_support::parse_ofn;

fn kb(body: &str) -> KnowledgeBase<horned_owl::model::RcStr> {
    let loaded = load(&parse_ofn(body));
    assert!(loaded.warnings.is_empty(), "{:?}", loaded.warnings);
    loaded.kb
}

/// The tableau classification of `body` as the gold standard TSV, with short names.
fn tsv(body: &str) -> String {
    let mut kb = kb(body);
    let taxonomy = classify(&mut kb).unwrap().expect("consistent");
    let name = |t: &TermId| match kb.terms.get(*t) {
        Term::Top => "Thing".to_string(),
        Term::Bottom => "Nothing".to_string(),
        Term::Class(c) => kb
            .class_iri(*c)
            .to_string()
            .replace("http://example.org/t#", ""),
        other => panic!("{other:?} is not a name"),
    };
    printer::tsv(&taxonomy, name)
}

fn lines(text: &str) -> Vec<&str> {
    text.lines().collect()
}

#[test]
fn told_subsumers_equivalents_and_unions() {
    let got = tsv(
        // A < B < C < A is a cycle (so they are equivalent); U = X or Y, both below Z, so U < Z;
        // D is told disjoint with E, and F is below both.
        "SubClassOf(:A :B) SubClassOf(:B :C) SubClassOf(:C :A) \
         EquivalentClasses(:U ObjectUnionOf(:X :Y)) SubClassOf(:X :Z) SubClassOf(:Y :Z) \
         DisjointClasses(:D :E) SubClassOf(:F :D) SubClassOf(:F :E)",
    );
    let got = lines(&got);
    for (a, b) in [
        ("A", "B"),
        ("B", "C"),
        ("C", "A"),
        ("X", "U"),
        ("Y", "U"),
        ("U", "Z"),
        ("X", "Z"),
    ] {
        assert!(
            got.contains(&format!("sub\t{a}\t{b}").as_str()),
            "{a} < {b}"
        );
    }
    assert!(got.contains(&"unsat\tF"));
    assert!(!got.iter().any(|l| l.starts_with("sub\tZ\tU")));
}

#[test]
fn tableau_subsumption_not_told() {
    // F = some r D, G < some r B, B < D: G < F though nothing says so by name; and the
    // equivalence of H with D is found because H is below D and D below H by the tableau.
    let got = tsv(
        "EquivalentClasses(:F ObjectSomeValuesFrom(:r :D)) SubClassOf(:G ObjectSomeValuesFrom(:r :B)) \
         SubClassOf(:B :D) EquivalentClasses(:H ObjectIntersectionOf(:D ObjectUnionOf(:H :D))) \
         SubClassOf(:D ObjectUnionOf(:B :K)) SubClassOf(:K :B)",
    );
    let got = lines(&got);
    assert!(got.contains(&"sub\tG\tF"));
    assert!(got.contains(&"sub\tD\tB") && got.contains(&"sub\tB\tD"));
}

#[test]
fn inconsistent_and_individuals() {
    let mut inconsistent = kb(
        "SubClassOf(<http://www.w3.org/2002/07/owl#Thing> :A) DisjointClasses(:A :A2) \
         SubClassOf(<http://www.w3.org/2002/07/owl#Thing> :A2)",
    );
    assert!(classify(&mut inconsistent).unwrap().is_none());
    let mut with_individual = kb("ClassAssertion(:A :i) SubClassOf(:A :B)");
    let t = classify(&mut with_individual).unwrap().unwrap();
    assert!(t.contains(&with_individual.terms.top()));
    let mut empty = kb("");
    let t = classify(&mut empty).unwrap().unwrap();
    assert_eq!(t.node(t.top()).subs().len(), 1);
}

/// A tiny deterministic generator, so the random ontologies are the same on every run.
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }

    fn class(&mut self, depth: u32) -> String {
        let name = |r: &mut Self| format!(":C{}", r.below(5));
        if depth == 0 {
            return name(self);
        }
        match self.below(7) {
            0 | 1 => name(self),
            2 => format!(
                "ObjectIntersectionOf({} {})",
                self.class(depth - 1),
                self.class(depth - 1)
            ),
            3 => format!(
                "ObjectUnionOf({} {})",
                self.class(depth - 1),
                self.class(depth - 1)
            ),
            4 => format!("ObjectComplementOf({})", self.class(depth - 1)),
            5 => format!(
                "ObjectSomeValuesFrom(:r{} {})",
                self.below(2),
                self.class(depth - 1)
            ),
            _ => format!(
                "ObjectAllValuesFrom(:r{} {})",
                self.below(2),
                self.class(depth - 1)
            ),
        }
    }

    fn axiom(&mut self) -> String {
        match self.below(6) {
            0..=2 => format!("SubClassOf({} {})", self.class(2), self.class(2)),
            3 | 4 => format!("EquivalentClasses(:C{} {})", self.below(5), self.class(2)),
            _ => {
                let (a, b) = (self.below(5), (self.below(4) + 1 + self.below(5)) % 5);
                format!(
                    "DisjointClasses(:C{a} :C{})",
                    if a == b { (b + 1) % 5 } else { b }
                )
            }
        }
    }
}

/// The taxonomy of random ALC ontologies agrees with the tableau on every pair of classes: the
/// search and the marks lose and invent nothing.
#[test]
fn the_taxonomy_is_the_tableau_subsumption() {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let mut placed = 0;
    for case in 0..120 {
        let axioms: Vec<String> = (0..rng.below(8) + 3).map(|_| rng.axiom()).collect();
        let body = axioms.join(" ") + " Declaration(Class(:C0)) Declaration(Class(:C1)) Declaration(Class(:C2)) Declaration(Class(:C3)) Declaration(Class(:C4))";
        let mut kb = kb(&body);
        let Some(taxonomy) = classify(&mut kb).unwrap() else {
            assert!(!kb.is_consistent().unwrap(), "{body}");
            continue;
        };
        placed += 1;
        let classes = kb.class_terms();
        for &a in &classes {
            for &b in &classes {
                let want = kb.is_subclass_of(a, b).unwrap();
                let got = taxonomy.is_sub_node_of(&a, &b);
                assert_eq!(got, Bool::from(want), "case {case}: {body}\n{a:?} < {b:?}");
            }
        }
    }
    assert!(placed > 60, "{placed} consistent cases");
}

/// The subclass axioms absorption derives are told information (Pellet lists them beside the
/// asserted ones): `Disjoint(not C0, C3 or C4)` is absorbed as `C3 < C0` and `C4 < C0`, so the
/// completely defined C3 and C4 are placed below C0 without a top search.
#[test]
fn absorbed_axioms_are_told_subsumers() {
    let body = "DisjointClasses(ObjectComplementOf(:C0) ObjectUnionOf(:C4 :C3)) \
                SubClassOf(:C2 ObjectUnionOf(:C3 ObjectIntersectionOf(:C0 :C1)))";
    let got = tsv(body);
    let got = lines(&got);
    assert!(got.contains(&"sub\tC3\tC0") && got.contains(&"sub\tC4\tC0"));
    let mut kb = kb(body);
    let with_cd = kb.control().options().cd_classification;
    assert!(with_cd);
    let cd = classify(&mut kb).unwrap().unwrap();
    kb.set_options(crate::Options {
        cd_classification: false,
        ..Default::default()
    });
    let plain = classify(&mut kb).unwrap().unwrap();
    let classes = kb.class_terms();
    for a in &classes {
        for b in &classes {
            assert_eq!(cd.is_sub_node_of(a, b), plain.is_sub_node_of(a, b));
        }
    }
}

/// Two told subsumers that the tableau finds equivalent are one node: it is a super of the
/// completely defined class once, not twice.
#[test]
fn cd_supers_lists_a_node_once() {
    // D2 < D1 only through the union, so the told taxonomy has D1 < D2 alone; C is told below both.
    let mut kb = kb(
        "SubClassOf(:D1 :D2) SubClassOf(:D2 ObjectUnionOf(:D1 :D3)) SubClassOf(:D3 :D1) \
                     SubClassOf(:C :D1) SubClassOf(:C :D2)",
    );
    let classes = kb.class_terms();
    kb.ensure_prepared();
    let c = *classes
        .iter()
        .find(|&&t| matches!(kb.terms.get(t), Term::Class(id) if kb.class_iri(*id).to_string().ends_with("#C")))
        .unwrap();
    let mut builder = Builder::new(&mut kb, classes, true);
    builder.run().unwrap();
    builder.clear_marks();
    let supers = builder.cd_supers(c).unwrap();
    let distinct: BTreeSet<_> = supers.iter().collect();
    assert_eq!(supers.len(), distinct.len(), "{supers:?}");
}

/// Completely defined classes skip the one-super equivalence check (as in Pellet's
/// `getCDSupers`); the classification must still be that of the plain two-search placement,
/// told cycles and absorbed definitions included.
#[test]
fn cd_classification_agrees_with_the_plain_one() {
    let mut rng = Rng(0x2545_f491_4f6c_dd1d);
    let fixed = [
        "SubClassOf(:A :B) SubClassOf(:B :C) SubClassOf(:C :A) SubClassOf(:D :A)",
        "DisjointClasses(ObjectComplementOf(:A) ObjectUnionOf(:B :C)) SubClassOf(:D ObjectUnionOf(:B :E))",
        "EquivalentClasses(:A :B) SubClassOf(:C :A) SubClassOf(:C :B) SubClassOf(:A :A)",
    ];
    let mut bodies: Vec<String> = fixed.iter().map(|s| s.to_string()).collect();
    for _ in 0..150 {
        let axioms: Vec<String> = (0..rng.below(8) + 3).map(|_| rng.axiom()).collect();
        bodies.push(axioms.join(" ") + " Declaration(Class(:C0)) Declaration(Class(:C1)) Declaration(Class(:C2)) Declaration(Class(:C3)) Declaration(Class(:C4))");
    }
    for body in bodies {
        let mut kb = kb(&body);
        let Some(cd) = classify(&mut kb).unwrap() else {
            continue;
        };
        kb.set_options(crate::Options {
            cd_classification: false,
            ..Default::default()
        });
        let plain = classify(&mut kb).unwrap().unwrap();
        let classes = kb.class_terms();
        for a in &classes {
            for b in &classes {
                assert_eq!(
                    cd.is_sub_node_of(a, b),
                    plain.is_sub_node_of(a, b),
                    "{body}\n{a:?} < {b:?}"
                );
            }
        }
    }
}

/// A class that no axiom mentions is placed without tests, as the searches would place it: the
/// answers are those with the same class mentioned in a tautology.
#[test]
fn unmentioned_classes() {
    let thing = "<http://www.w3.org/2002/07/owl#Thing>";
    // with `useCD`, and (a nominal) without it
    for nominal in ["", "SubClassOf(:N ObjectOneOf(:i))"] {
        let body = format!(
            "Declaration(Class(:F)) Declaration(Class(:G)) \
             SubClassOf({thing} :T) DisjointClasses(:U :T) SubClassOf(:A :B) \
             EquivalentClasses(:D ObjectSomeValuesFrom(:r :A)) \
             SubClassOf(:E ObjectSomeValuesFrom(:r :A)) {nominal}"
        );
        let mentioned = format!("{body} SubClassOf(:F {thing}) SubClassOf(:G {thing})");
        assert_eq!(class_terms(&mut kb(&body)).1.len(), 2);
        assert!(class_terms(&mut kb(&mentioned)).1.is_empty());
        let got = tsv(&body);
        assert_eq!(got, tsv(&mentioned));
        assert!(lines(&got).contains(&"sub\tE\tD"));
    }
}

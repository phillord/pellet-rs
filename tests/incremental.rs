//! The buffering reasoner against a from-scratch classification of the same final ontology.

use horned_owl::io::{ofn, ParserConfiguration};
use horned_owl::model::{AnnotatedComponent, Build, HigherKinded, RcStr, IRI};
use horned_owl::ontology::set::SetOntology;
use pellet::{classify, Options, PelletReasoner, Refresh};
use std::time::Duration;

fn parse(body: &str) -> SetOntology<RcStr> {
    let text =
        format!("Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n{body}\n)");
    ofn::reader::read(
        &mut text.as_bytes(),
        ParserConfiguration::new(Build::<RcStr>::new()),
    )
    .unwrap()
    .0
}

fn axiom(body: &str) -> AnnotatedComponent<RcStr> {
    let ont = parse(body);
    let mut all = ont.iter().filter(|c| c.component.is_axiom()).cloned();
    let first = all.next().expect("one axiom");
    assert!(all.next().is_none(), "one axiom only: {body}");
    first
}

fn iri(name: &str) -> IRI<RcStr> {
    Build::<RcStr>::new().iri(format!("http://example.org/t#{name}"))
}

/// What a from-scratch run says, as text (`Err` for a declined ontology).
fn scratch(r: &PelletReasoner<RcStr>) -> Result<String, ()> {
    classify(r.ontology()).map(|h| h.to_tsv()).map_err(|_| ())
}

fn incremental(r: &mut PelletReasoner<RcStr>) -> Result<String, ()> {
    r.hierarchy().map(|h| h.to_tsv()).map_err(|_| ())
}

/// Axioms for the random walk: EL, beyond EL (tableau), a declined one, and ones without
/// logical content.
fn pool() -> Vec<AnnotatedComponent<RcStr>> {
    [
        "SubClassOf(:A :B)",
        "SubClassOf(:B :C)",
        "SubClassOf(:C :D)",
        "EquivalentClasses(:D :E)",
        "SubClassOf(:E ObjectSomeValuesFrom(:r :F))",
        "SubClassOf(ObjectSomeValuesFrom(:r :F) :G)",
        "SubClassOf(:A ObjectUnionOf(:H :I))",
        "SubClassOf(:H :J)",
        "SubClassOf(:I :J)",
        "DisjointClasses(:H :I)",
        "DisjointClasses(:A :J)",
        "SubClassOf(:K ObjectAllValuesFrom(:r :H))",
        "SubClassOf(:L ObjectIntersectionOf(:K :E))",
        "SubObjectPropertyOf(:s :r)",
        "TransitiveObjectProperty(:r)",
        "ClassAssertion(:A :i)",
        "ClassAssertion(:L :j)",
        "ClassAssertion(ObjectOneOf(:k) :M)",
        "AnnotationAssertion(<http://www.w3.org/2000/01/rdf-schema#label> :A \"a\")",
        "AnnotationAssertion(<http://www.w3.org/2000/01/rdf-schema#comment> :B \"b\")",
        "Declaration(Class(:A))",
        "Declaration(Datatype(:dt))",
        "Declaration(Class(:Z))",
    ]
    .iter()
    .map(|b| axiom(b))
    .collect()
}

#[test]
fn random_edits_agree_with_a_fresh_classification() {
    let pool = pool();
    let mut seed = 0x2545_f491_4f6c_dd1du64;
    let mut next = move |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed % n as u64) as usize
    };
    let (mut reused, mut reclassified) = (0, 0);
    for _ in 0..12 {
        let mut r = PelletReasoner::<RcStr>::default();
        for _ in 0..40 {
            for _ in 0..1 + next(4) {
                let ax = &pool[next(pool.len())];
                if next(3) == 0 {
                    r.remove(ax);
                } else {
                    r.insert(ax.clone());
                }
            }
            let (got, want) = (incremental(&mut r), scratch(&r));
            assert_eq!(got, want, "ontology: {:?}", r.ontology());
            if got.is_ok() {
                match r.last_refresh() {
                    Some(Refresh::Reused) => reused += 1,
                    _ => reclassified += 1,
                }
                assert_eq!(r.pending_changes(), 0);
            }
        }
    }
    assert!(reused > 0 && reclassified > 0, "{reused} {reclassified}");
}

#[test]
fn changes_without_logical_content_reuse_the_classification() {
    let mut r = PelletReasoner::new(parse("SubClassOf(:A :B)"));
    assert!(r.is_dirty());
    r.flush().unwrap();
    assert_eq!(r.last_refresh(), Some(Refresh::Reclassified));
    assert!(!r.is_dirty());

    let label = axiom("AnnotationAssertion(<http://www.w3.org/2000/01/rdf-schema#label> :A \"a\")");
    r.insert(label.clone());
    assert_eq!(r.pending_changes(), 1);
    r.flush().unwrap();
    assert_eq!(r.last_refresh(), Some(Refresh::Reused));
    assert!(r.is_subclass_of(&iri("A"), &iri("B")).unwrap());

    // Added and removed again, or removed and put back: no net change, even for a logical axiom.
    let bridge = axiom("SubClassOf(:B :C)");
    r.insert(bridge.clone());
    r.remove(&bridge);
    assert_eq!(r.pending_changes(), 0);
    let ab = axiom("SubClassOf(:A :B)");
    r.remove(&ab);
    r.insert(ab);
    assert_eq!(r.pending_changes(), 0);
    r.flush().unwrap();
    assert_eq!(r.last_refresh(), Some(Refresh::Reused));

    // A logical change is not reused.
    r.insert(bridge);
    assert!(r.is_subclass_of(&iri("A"), &iri("C")).unwrap());
    assert_eq!(r.last_refresh(), Some(Refresh::Reclassified));
}

#[test]
fn many_changes_are_classified_once_and_a_failure_keeps_them_pending() {
    let mut r = PelletReasoner::new(parse("SubClassOf(:A :B)"));
    r.flush().unwrap();
    r.insert(axiom(
        "SubClassOf(:M DataSomeValuesFrom(:d <http://www.w3.org/2001/XMLSchema#QName>))",
    ));
    r.insert(axiom("SubClassOf(:B :C)"));
    assert_eq!(r.pending_changes(), 2);
    assert!(r.flush().is_err());
    assert_eq!(r.pending_changes(), 2);
    r.remove(&axiom(
        "SubClassOf(:M DataSomeValuesFrom(:d <http://www.w3.org/2001/XMLSchema#QName>))",
    ));
    assert!(r.is_subclass_of(&iri("A"), &iri("C")).unwrap());
    assert_eq!(r.pending_changes(), 0);
}

#[test]
fn a_timeout_in_the_options_stops_the_classification() {
    let options = Options {
        timeout: Some(Duration::ZERO),
        ..Options::default()
    };
    let mut r = PelletReasoner::with_options(parse("SubClassOf(:A :B)"), options);
    assert!(r.flush().is_err());
    r.set_options(Options::default());
    r.flush().unwrap();
}

#[test]
fn new_options_apply_to_the_next_query_not_the_cached_classification() {
    let mut r = PelletReasoner::new(parse("SubClassOf(:A :B)"));
    r.flush().unwrap();
    r.set_options(Options {
        timeout: Some(Duration::ZERO),
        ..Options::default()
    });
    assert!(r.is_dirty());
    assert!(r.flush().is_err());
}

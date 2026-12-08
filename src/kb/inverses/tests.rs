//! One test for each way an inverse axiom is observed, and for what is kept of one left out.

use horned_owl::model::RcStr;

use crate::kb::abox::Assertion;
use crate::kb::load::load;
use crate::kb::KnowledgeBase;
use crate::options::Options;
use crate::terms::{IndividualId, RoleExpr, TermId};
use crate::test_support::parse_ofn;

const INVERSE: &str = "InverseObjectProperties(:p :q) ";

/// The knowledge base of `InverseObjectProperties(p q)` and `body`, prepared.
fn prepared(body: &str) -> KnowledgeBase<RcStr> {
    let mut kb = load(&parse_ofn(&format!("{INVERSE}{body}"))).kb;
    kb.ensure_prepared();
    kb
}

fn left_out(kb: &KnowledgeBase<RcStr>) -> bool {
    !kb.prepared.as_ref().expect("prepared").grown.is_empty()
}

fn class(kb: &mut KnowledgeBase<RcStr>, name: &str) -> TermId {
    let id = kb
        .classes()
        .find(|(_, iri)| iri.ends_with(&format!("#{name}")))
        .map(|(c, _)| c)
        .unwrap_or_else(|| panic!("no class {name}"));
    kb.terms.class(id)
}

fn role(kb: &KnowledgeBase<RcStr>, name: &str) -> RoleExpr {
    let found = kb.roles().find(|(_, i)| i.ends_with(&format!("#{name}")));
    RoleExpr::Named(found.unwrap_or_else(|| panic!("no role {name}")).0)
}

fn individual(kb: &KnowledgeBase<RcStr>, name: &str) -> IndividualId {
    kb.individuals()
        .find(|(_, i)| format!("{i:?}").contains(&format!("#{name}\"")))
        .map(|(i, _)| i)
        .unwrap_or_else(|| panic!("no individual {name}"))
}

/// Consistency, and the satisfiability and subsumptions of the named classes, with each named
/// class asked of each individual.
fn answers(kb: &mut KnowledgeBase<RcStr>) -> Vec<bool> {
    let ids: Vec<_> = kb.classes().map(|(c, _)| c).collect();
    let classes: Vec<_> = ids.into_iter().map(|c| kb.terms.class(c)).collect();
    let mut found = vec![kb.is_consistent().unwrap()];
    for &a in &classes {
        found.push(kb.is_satisfiable(a).unwrap());
        for &b in &classes {
            found.push(kb.is_subclass_of(a, b).unwrap());
        }
        for i in 0..kb.individual_count() as u32 {
            found.push(kb.is_instance_of(IndividualId(i), a).unwrap());
        }
    }
    found
}

/// The axiom is left out of `body` (or not, `out` false), and either way the answers are those
/// with it. Gives the knowledge base.
fn check(body: &str, out: bool) -> KnowledgeBase<RcStr> {
    let mut kb = prepared(body);
    assert_eq!(left_out(&kb), out, "{body}");
    let mut whole = load(&parse_ofn(&format!("{INVERSE}{body}"))).kb;
    whole.drop_inverses = false;
    assert_eq!(answers(&mut kb), answers(&mut whole), "{body}");
    assert_eq!(left_out(&kb), out, "the answers need no more: {body}");
    kb
}

#[test]
fn positive_existentials_minima_and_self_do_not_observe() {
    check(
        "SubClassOf(:A ObjectSomeValuesFrom(:p :B)) SubClassOf(:B ObjectSomeValuesFrom(:q :A)) \
         SubClassOf(:C ObjectMinCardinality(2 :p :B)) SubClassOf(:D ObjectHasSelf(:q)) \
         SubClassOf(:E ObjectUnionOf(ObjectSomeValuesFrom(:p :D) :A)) \
         SubClassOf(ObjectComplementOf(ObjectAllValuesFrom(:r :A)) \
                    ObjectSomeValuesFrom(:p ObjectComplementOf(:B))) \
         ClassAssertion(ObjectSomeValuesFrom(:q :A) :i) ObjectPropertyAssertion(:p :i :j) \
         ReflexiveObjectProperty(:s) SubObjectPropertyOf(:s :p) SubObjectPropertyOf(:p :t)",
        true,
    );
}

#[test]
fn a_negative_reading_observes() {
    for body in [
        // The existential on the left, in a definition, in a disjointness and negated.
        "SubClassOf(ObjectSomeValuesFrom(:p :A) :B)",
        "SubClassOf(ObjectSomeValuesFrom(:q :A) :B)",
        "EquivalentClasses(:B ObjectSomeValuesFrom(:p :A))",
        "DisjointClasses(:B ObjectSomeValuesFrom(:p :A))",
        "SubClassOf(:B ObjectComplementOf(ObjectSomeValuesFrom(:p :A)))",
        "SubClassOf(ObjectMinCardinality(2 :p :A) :B)",
        "SubClassOf(ObjectHasSelf(:p) :B)",
        // A universal anywhere but as a conjunct of the right of a subclass axiom.
        "SubClassOf(:B ObjectUnionOf(:C ObjectAllValuesFrom(:p :A)))",
        "SubClassOf(:B ObjectSomeValuesFrom(:r ObjectAllValuesFrom(:p :A)))",
        "EquivalentClasses(:B ObjectAllValuesFrom(:p :A))",
        "SubClassOf(:B ObjectAllValuesFrom(:r ObjectAllValuesFrom(:p :A)))",
        "SubClassOf(:B ObjectAllValuesFrom(:p ObjectAllValuesFrom(:q :A)))",
        "ObjectPropertyDomain(:r ObjectAllValuesFrom(:p :A)) SubClassOf(:A :B)",
        "ObjectPropertyRange(:r ObjectAllValuesFrom(:p :A)) SubClassOf(:A :B)",
        "ClassAssertion(ObjectAllValuesFrom(:p :A) :i)",
        // A maximum, and what is in the filler of one.
        "SubClassOf(:B ObjectMaxCardinality(1 :p :A))",
        "SubClassOf(:B ObjectExactCardinality(1 :q :A))",
        "SubClassOf(:B ObjectMaxCardinality(1 :r ObjectSomeValuesFrom(:p :A)))",
        // `p(i, j)` refused.
        "NegativeObjectPropertyAssertion(:p :i :j) ClassAssertion(:A :i)",
        // Role axioms that cannot be said of each side.
        "FunctionalObjectProperty(:p) SubClassOf(:A :B)",
        "InverseFunctionalObjectProperty(:q) SubClassOf(:A :B)",
        "IrreflexiveObjectProperty(:p) SubClassOf(:A :B)",
        "AsymmetricObjectProperty(:q) SubClassOf(:A :B)",
        "TransitiveObjectProperty(:p) SubClassOf(:A :B)",
        "SubObjectPropertyOf(ObjectPropertyChain(:p :r) :s) SubClassOf(:A :B)",
        "SubObjectPropertyOf(ObjectPropertyChain(:r :s) :q) SubClassOf(:A :B)",
        // The same on a role above.
        "SubObjectPropertyOf(:p :t) SubClassOf(ObjectSomeValuesFrom(:t :A) :B)",
        "SubObjectPropertyOf(:q :t) FunctionalObjectProperty(:t) SubClassOf(:A :B)",
        "SubObjectPropertyOf(:p ObjectInverseOf(:t)) SubClassOf(ObjectSomeValuesFrom(:t :A) :B)",
        // Rules and keys.
        "HasKey(:A (:p) ()) ClassAssertion(:A :i)",
    ] {
        check(body, false);
    }
}

#[test]
fn a_role_below_does_not_grow() {
    check(
        "SubObjectPropertyOf(:s :p) FunctionalObjectProperty(:s) \
         SubClassOf(ObjectSomeValuesFrom(:s :A) :B) SubClassOf(:A ObjectSomeValuesFrom(:p :B))",
        true,
    );
}

#[test]
fn domains_and_ranges_are_kept_on_both_sides() {
    let mut kb = check(
        "SubObjectPropertyOf(:q :t) ObjectPropertyDomain(:p :D) ObjectPropertyRange(:t :R) \
         SubClassOf(:X ObjectSomeValuesFrom(:q :E)) DisjointClasses(:D :E) \
         SubClassOf(:Y ObjectSomeValuesFrom(:p :A)) SubObjectPropertyOf(:s :q) \
         SubClassOf(:Z ObjectSomeValuesFrom(:s :E)) SubClassOf(:W ObjectSomeValuesFrom(:t :E))",
        true,
    );
    let [w, x, y, z, d, r] = ["W", "X", "Y", "Z", "D", "R"].map(|n| class(&mut kb, n));
    // `(x, e)` in `q` is `(e, x)` in `p`, so `e` is in the domain of `p`, and `x`, a `p`-successor
    // of `e`, in the ranges `p` has from `q-`.
    assert!(!kb.is_satisfiable(x).unwrap());
    assert!(!kb.is_satisfiable(z).unwrap());
    assert!(kb.is_satisfiable(w).unwrap());
    assert!(kb.is_subclass_of(y, d).unwrap());
    // `(a, y)` is in `q`, so `y` is in the range of `t`.
    assert!(kb.is_subclass_of(y, r).unwrap());
    assert!(left_out(&kb));
}

#[test]
fn disjointness_is_kept_on_both_sides() {
    // `i q j` is `j p i`, and `p` is disjoint with `r-` just as `q` is with `r`.
    let mut kb = check(
        "DisjointObjectProperties(:q :r) ObjectPropertyAssertion(:r :i :j) \
         ObjectPropertyAssertion(:p :j :i) SubClassOf(:A :B)",
        true,
    );
    assert!(!kb.is_consistent().unwrap());
    check(
        "DisjointObjectProperties(:p :q) ReflexiveObjectProperty(:r) SubObjectPropertyOf(:r :p) \
         SubClassOf(:A :B)",
        true,
    );
}

#[test]
fn a_universal_is_restated_over_the_other_side() {
    let body = "SubClassOf(:A ObjectIntersectionOf(:C ObjectAllValuesFrom(:q :S))) \
                SubClassOf(:B ObjectSomeValuesFrom(:p ObjectIntersectionOf(:A :B2))) \
                SubClassOf(owl:Thing ObjectAllValuesFrom(:t :T)) SubObjectPropertyOf(:p :t) \
                SubClassOf(:S :S2)";
    let mut kb = check(body, true);
    let [b, s, t] = ["B", "S", "T"].map(|n| class(&mut kb, n));
    // The `p`-successor in `A` has the node as a `q`-successor.
    assert!(kb.is_subclass_of(b, s).unwrap());
    let top = kb.terms.top();
    assert!(!kb.is_subclass_of(top, t).unwrap());
}

#[test]
fn a_query_that_observes_gets_the_axiom_back() {
    let body = "SubClassOf(:A ObjectSomeValuesFrom(:p :B)) ObjectPropertyAssertion(:q :j :i) \
                ClassAssertion(:A :j) ClassAssertion(:B :i)";
    let kb = check(body, true);
    let (p, q) = (role(&kb, "p"), role(&kb, "q"));
    let (i, j) = (individual(&kb, "i"), individual(&kb, "j"));

    // `p(i, j)`, entailed only by the inverse axiom.
    let mut kb = prepared(body);
    assert!(kb.has_property_value(p, i, j).unwrap());
    assert!(!left_out(&kb));
    assert!(!kb.has_property_value(p, j, i).unwrap());
    let mut kb = prepared(body);
    assert_eq!(kb.property_values(p, i).unwrap(), [j]);
    let mut kb = prepared(body);
    assert_eq!(kb.property_values(q, j).unwrap(), [i]);

    // A universal in an asked class, an existential in a denied one.
    let mut kb = prepared(body);
    let a = class(&mut kb, "A");
    let some_q_a = kb.terms.some(q, a);
    let all_p = kb.terms.all(p, some_q_a);
    // A class held of a node, with its existentials, observes nothing.
    assert!(kb.is_satisfiable(some_q_a).unwrap());
    assert!(left_out(&kb));
    // `x : A` has no `p`-successor without `x` as its `q`-successor.
    assert!(kb.is_subclass_of(a, all_p).unwrap());
    assert!(!left_out(&kb));

    let mut kb = prepared(body);
    let a = class(&mut kb, "A");
    let no_q_a = {
        let some = kb.terms.some(q, a);
        kb.terms.not(some)
    };
    let some_p = kb.terms.some(p, no_q_a);
    let both = kb.terms.and([a, some_p]);
    assert!(!kb.is_satisfiable(both).unwrap());

    let mut kb = prepared(body);
    let a = class(&mut kb, "A");
    let some_p_a = kb.terms.some(p, a);
    assert_eq!(kb.instances(some_p_a).unwrap(), [i]);
}

#[test]
fn assertions_added_later_are_looked_at() {
    let mut kb = prepared("ObjectPropertyAssertion(:q :j :i)");
    assert!(left_out(&kb));
    assert!(kb.is_consistent().unwrap());
    let (p, i) = (role(&kb, "p"), individual(&kb, "i"));
    let bottom = kb.terms.bottom();
    let no_p = kb.terms.all(p, bottom);
    kb.abox.add(Assertion::Class {
        individual: i,
        class: no_p,
    });
    assert!(!kb.is_consistent().unwrap());
    assert!(!left_out(&kb));
}

#[test]
fn a_tracing_run_keeps_every_axiom() {
    let mut kb = load(&parse_ofn(&format!("{INVERSE}SubClassOf(:A :B)"))).kb;
    let options = Options {
        tracing: true,
        ..Options::default()
    };
    kb.set_options(options);
    kb.ensure_prepared();
    assert!(!left_out(&kb));
}

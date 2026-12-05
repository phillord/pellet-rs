use super::*;
use crate::kb::load::load;
use crate::kb::rbox::{RoleAxiom, RoleAxioms, RoleBox};
use crate::kb::KnowledgeBase;
use crate::tableau::depset::DepSet;
use crate::taxonomy::Bool;
use crate::tbox::unfolder::Unfolder;
use crate::terms::{ClassId, RoleId};
use horned_owl::model::RcStr;

const R: RoleExpr = RoleExpr::Named(RoleId(0));
const S: RoleExpr = RoleExpr::Named(RoleId(1));

fn model(types: &[(TermId, DepSet)], out: &[RoleExpr]) -> CachedNode {
    CachedNode::Model(Model {
        types: TypeSet::new(
            types
                .iter()
                .map(|(c, ds)| (*c, ds.is_independent()))
                .collect(),
        ),
        out_edges: out
            .iter()
            .enumerate()
            .map(|(i, &role)| CachedEdge {
                role,
                neighbor: NodeId(i as u32 + 1),
                ds: DepSet::independent(),
            })
            .collect(),
        in_edges: Vec::new(),
        independent: true,
    })
}

struct Fx {
    terms: Terms,
    unfolder: Unfolder,
    roles: RoleBox,
}

impl Fx {
    fn new(roles: RoleAxioms) -> Fx {
        let mut terms = Terms::new();
        let (unfolder, _) = Unfolder::from_axioms(&mut terms, &Default::default(), None);
        Fx {
            terms,
            unfolder,
            roles: RoleBox::prepare(&roles, 2),
        }
    }

    fn env(&self) -> Env<'_> {
        Env {
            terms: &self.terms,
            roles: &self.roles,
            unfolder: &self.unfolder,
        }
    }

    fn mergable(&self, a: &CachedNode, b: &CachedNode) -> Bool {
        is_mergable(self.env(), a, b)
    }
}

fn ind() -> DepSet {
    DepSet::independent()
}

#[test]
fn an_unsatisfiable_concept_makes_its_negation_top() {
    let mut terms = Terms::new();
    let a = terms.class(ClassId(0));
    let not_a = terms.not(a);
    let mut cache = ConceptCache::default();
    assert!(cache.put_sat(&terms, &[a], false));
    assert!(!cache.put_sat(&terms, &[a], false), "known already");
    assert_eq!(cache.get_sat(&[a]), Some(false));
    assert!(cache.get(&[not_a]).unwrap().is_top());
    assert_eq!(cache.get_sat(&[not_a]), Some(true));
    assert!(cache.get(&[terms.class(ClassId(1))]).is_none());
}

#[test]
fn a_satisfiable_concept_without_a_model_is_incomplete() {
    let mut terms = Terms::new();
    let a = terms.class(ClassId(0));
    let mut cache = ConceptCache::default();
    assert!(cache.put_sat(&terms, &[a], true));
    let node = cache.get(&[a]).unwrap();
    assert!(!node.is_complete() && !node.is_bottom());
    cache.put(&terms, [a].into(), model(&[(a, ind())], &[]));
    assert!(cache.get(&[a]).unwrap().is_complete());
}

#[test]
fn concepts_that_are_not_names_are_evicted_least_recently_used_first() {
    let mut terms = Terms::new();
    let a = terms.class(ClassId(0));
    let ands: Vec<TermId> = (1..=30)
        .map(|i| {
            let c = terms.class(ClassId(i));
            terms.and([a, c])
        })
        .collect();
    let mut cache = ConceptCache::new(10);
    for &c in &ands {
        let key = key_of(&terms, c);
        cache.put(&terms, key, CachedNode::Satisfiable);
        // the first one is used all the time
        cache.get(&key_of(&terms, ands[0]));
    }
    assert!(cache.len() <= 11);
    assert!(cache.get(&key_of(&terms, ands[0])).is_some());
    assert!(cache.get(&key_of(&terms, ands[1])).is_none());
    // named classes are not evicted
    for i in 0..30 {
        let c = terms.class(ClassId(100 + i));
        cache.put(&terms, [c].into(), CachedNode::Satisfiable);
    }
    assert!(cache.len() >= 30);
}

#[test]
fn conjunctions_are_keyed_by_their_set_of_conjuncts() {
    let mut terms = Terms::new();
    let (a, b) = (terms.class(ClassId(0)), terms.class(ClassId(1)));
    let and = terms.and([a, b]);
    let mut sorted = [a, b];
    sorted.sort_unstable();
    assert_eq!(&*key_of(&terms, and), &sorted[..]);
    assert_eq!(&*key_of_set(vec![b, a, b]), &sorted[..]);
    assert_eq!(&*key_of(&terms, a), &[a]);
}

#[test]
fn constant_nodes_decide_mergability_at_once() {
    let mut f = Fx::new(RoleAxioms::default());
    let a = f.terms.class(ClassId(0));
    let m = model(&[(a, ind())], &[]);
    let incomplete = CachedNode::Satisfiable;
    assert_eq!(f.mergable(&CachedNode::Bottom, &m), Bool::False);
    assert_eq!(f.mergable(&m, &CachedNode::Bottom), Bool::False);
    assert_eq!(f.mergable(&CachedNode::Top, &m), Bool::True);
    assert_eq!(f.mergable(&m, &incomplete), Bool::Unknown);
}

#[test]
fn a_name_and_its_negation_clash_unless_a_choice_is_behind_one() {
    let mut f = Fx::new(RoleAxioms::default());
    let a = f.terms.class(ClassId(0));
    let not_a = f.terms.not(a);
    let with_a = model(&[(a, ind())], &[]);
    let with_not_a = model(&[(not_a, ind())], &[]);
    assert_eq!(f.mergable(&with_a, &with_not_a), Bool::False);
    let chosen = model(&[(not_a, DepSet::singleton(3))], &[]);
    assert_eq!(f.mergable(&with_a, &chosen), Bool::Unknown);
    let other = model(&[(f.terms.class(ClassId(1)), ind())], &[]);
    assert_eq!(f.mergable(&with_a, &other), Bool::True);
}

#[test]
fn an_edge_meets_a_universal_restriction_and_neighbours_meet_a_maximum() {
    let mut f = Fx::new(RoleAxioms::default());
    let c = f.terms.class(ClassId(0));
    let all = f.terms.all(R, c);
    let max1 = f.terms.max(1, R, Terms::TOP);
    let with_all = model(&[(all, ind())], &[]);
    let with_edge = model(&[], &[R]);
    let with_other_edge = model(&[], &[S]);
    assert_eq!(f.mergable(&with_all, &with_edge), Bool::Unknown);
    assert_eq!(f.mergable(&with_all, &with_other_edge), Bool::True);
    let with_max = model(&[(max1, ind())], &[R]);
    assert_eq!(f.mergable(&with_max, &with_edge), Bool::Unknown);
    assert_eq!(f.mergable(&with_max, &with_other_edge), Bool::True);
}

#[test]
fn a_sub_role_edge_counts_for_the_super_role() {
    let mut axioms = RoleAxioms::default();
    axioms.add(RoleAxiom::SubRole { sub: S, sup: R });
    let mut f = Fx::new(axioms);
    let c = f.terms.class(ClassId(0));
    let all = f.terms.all(R, c);
    let with_all = model(&[(all, ind())], &[]);
    assert_eq!(f.mergable(&with_all, &model(&[], &[S])), Bool::Unknown);
}

#[test]
fn a_universal_restriction_over_a_chain_meets_the_first_role_of_the_chain() {
    let (t, u) = (RoleExpr::Named(RoleId(2)), RoleExpr::Named(RoleId(3)));
    let mut axioms = RoleAxioms::default();
    axioms.add(RoleAxiom::SubRoleChain {
        chain: vec![S, t],
        sup: R,
    });
    let mut f = Fx::new(axioms.clone());
    f.roles = RoleBox::prepare(&axioms, 4);
    let c = f.terms.class(ClassId(0));
    let all = f.terms.all(R, c);
    let with_all = model(&[(all, ind())], &[]);
    assert_eq!(f.mergable(&with_all, &model(&[], &[S])), Bool::Unknown);
    assert_eq!(f.mergable(&with_all, &model(&[], &[u])), Bool::True);
}

#[test]
fn a_functional_role_with_a_neighbour_on_both_sides_may_clash() {
    let mut axioms = RoleAxioms::default();
    axioms.add(RoleAxiom::Functional(R));
    let f = Fx::new(axioms);
    let one = model(&[], &[R]);
    assert_eq!(f.mergable(&one, &model(&[], &[R])), Bool::Unknown);
    assert_eq!(f.mergable(&one, &model(&[], &[S])), Bool::True);
}

#[test]
fn a_cached_model_without_a_primitive_name_is_not_of_that_type() {
    let mut f = Fx::new(RoleAxioms::default());
    let (a, b) = (f.terms.class(ClassId(0)), f.terms.class(ClassId(1)));
    let (not_a, not_b) = (f.terms.not(a), f.terms.not(b));
    let mut cache = ConceptCache::default();
    cache.put(&f.terms, [a].into(), model(&[(a, ind())], &[]));
    let known = |cache: &mut ConceptCache, f: &Fx, sup, not_sup| {
        is_known_subclass_of(cache, f.env(), a, sup, not_sup)
    };
    assert_eq!(known(&mut cache, &f, b, Some(not_b)), Bool::False);
    assert_eq!(known(&mut cache, &f, a, Some(not_a)), Bool::True);
    // nothing cached for the first class: nothing known
    let c = f.terms.class(ClassId(2));
    assert_eq!(
        is_known_subclass_of(&cache, f.env(), c, a, None),
        Bool::Unknown
    );
}

/// Answers of every class of `ofn` and of every pair, with caches on and off.
fn answers(ofn: &str, caching: bool) -> (Vec<bool>, Vec<bool>) {
    let loaded = load(&crate::test_support::parse_ofn(ofn));
    let mut kb: KnowledgeBase<RcStr> = loaded.kb;
    kb.set_options(crate::Options {
        caching,
        ..Default::default()
    });
    let classes: Vec<TermId> = {
        let ids: Vec<_> = kb.classes().map(|(c, _)| c).collect();
        ids.into_iter().map(|c| kb.terms.class(c)).collect()
    };
    let sat = classes
        .iter()
        .map(|&c| kb.is_satisfiable(c).unwrap())
        .collect();
    let mut subs = Vec::new();
    for &a in &classes {
        for &b in &classes {
            subs.push(kb.is_subclass_of(a, b).unwrap());
        }
    }
    (sat, subs)
}

// Ontologies of the random sets (`random_alc.py`) where the caches gave an answer that the
// uncached tableau (and HermiT) does not: a concept left from an earlier expansion of a node
// cached as unsatisfiable (card-194), and an unsatisfiable concept of a node that had inverse
// roles around it (shi-174, shiqf-247).
/// `card-194`
const CARD_194: &str = "\
SubClassOf(ObjectUnionOf(ObjectIntersectionOf(:C2 :C1) ObjectMinCardinality(2 :r0 :C2)) ObjectSomeValuesFrom(:r0 ObjectAllValuesFrom(:r1 :C0)))\n\
SubClassOf(ObjectAllValuesFrom(:r1 ObjectSomeValuesFrom(:r1 :C2)) ObjectExactCardinality(0 :r1 ObjectIntersectionOf(:C0 :C1)))\n\
ObjectPropertyDomain(:r1 ObjectIntersectionOf(:C2 :C0))\n\
SubClassOf(ObjectAllValuesFrom(:r0 :C4) ObjectUnionOf(:C1 ObjectSomeValuesFrom(:r1 :C0)))\n\
EquivalentClasses(:C3 ObjectComplementOf(ObjectSomeValuesFrom(:r1 :C0)))\n\
EquivalentClasses(:C2 :C4)\n\
SubClassOf(ObjectUnionOf(ObjectMinCardinality(1 :r1) ObjectSomeValuesFrom(:r0 :C2)) :C3)\n\
ObjectPropertyDomain(:r0 ObjectAllValuesFrom(:r1 :C4))\n\
DisjointClasses(ObjectUnionOf(:C4 :C2) ObjectExactCardinality(3 :r0 :C2))\n\
SubClassOf(:C3 ObjectIntersectionOf(ObjectIntersectionOf(:C4 :C0) ObjectSomeValuesFrom(:r0 :C2)))\n\
SubClassOf(ObjectIntersectionOf(ObjectIntersectionOf(:C2 :C3) ObjectMaxCardinality(3 :r0 :C4)) ObjectSomeValuesFrom(:r1 ObjectExactCardinality(2 :r0 :C4)))\n";

/// `shi-174`
const SHI_174: &str = "\
SubClassOf(ObjectSomeValuesFrom(ObjectInverseOf(:r0) ObjectSomeValuesFrom(ObjectInverseOf(:r1) :C0)) :C4)\n\
SubClassOf(ObjectAllValuesFrom(ObjectInverseOf(:r1) ObjectAllValuesFrom(ObjectInverseOf(:r1) :C0)) ObjectSomeValuesFrom(ObjectInverseOf(:r0) ObjectIntersectionOf(:C1 :C0)))\n\
DisjointClasses(:C3 :C2)\n\
SubObjectPropertyOf(ObjectInverseOf(:r1) :r1)\n\
SubClassOf(ObjectUnionOf(ObjectAllValuesFrom(ObjectInverseOf(:r0) :C4) ObjectSomeValuesFrom(:r0 :C3)) ObjectSomeValuesFrom(:r1 ObjectComplementOf(:C1)))\n\
EquivalentClasses(:C0 ObjectUnionOf(ObjectSomeValuesFrom(ObjectInverseOf(:r0) :C4) ObjectAllValuesFrom(:r0 :C3)))\n\
SymmetricObjectProperty(:r0)\n\
EquivalentClasses(:C0 :C3)\n\
SubClassOf(ObjectIntersectionOf(ObjectUnionOf(:C2 :C1) ObjectSomeValuesFrom(:r1 :C2)) ObjectIntersectionOf(ObjectSomeValuesFrom(ObjectInverseOf(:r1) :C2) ObjectUnionOf(:C0 :C1)))\n\
EquivalentClasses(:C4 ObjectUnionOf(ObjectSomeValuesFrom(:r1 :C3) ObjectUnionOf(:C0 :C1)))\n\
SubClassOf(ObjectIntersectionOf(:C3 ObjectSomeValuesFrom(:r0 :C3)) ObjectComplementOf(ObjectComplementOf(:C0)))\n";

/// `shiqf-247`
const SHIQF_247: &str = "\
SubClassOf(ObjectIntersectionOf(ObjectSomeValuesFrom(:r0 :C1) :C4) ObjectComplementOf(ObjectUnionOf(:C3 :C4)))\n\
SubClassOf(:C4 ObjectSomeValuesFrom(:r1 ObjectExactCardinality(1 ObjectInverseOf(:r1) :C2)))\n\
SubClassOf(ObjectIntersectionOf(ObjectMaxCardinality(1 :r1 :C1) ObjectComplementOf(:C3)) ObjectComplementOf(:C1))\n\
SubClassOf(:C4 ObjectMaxCardinality(1 :r0 ObjectUnionOf(:C3 :C2)))\n\
SubClassOf(ObjectSomeValuesFrom(ObjectInverseOf(:r0) ObjectMaxCardinality(2 :r0 :C4)) ObjectIntersectionOf(ObjectSomeValuesFrom(ObjectInverseOf(:r1) :C4) ObjectIntersectionOf(:C4 :C1)))\n\
DisjointClasses(ObjectMinCardinality(1 :r1 :C1) ObjectMaxCardinality(3 :r1 :C3))\n\
EquivalentClasses(:C3 ObjectIntersectionOf(ObjectIntersectionOf(:C4 :C1) ObjectUnionOf(:C3 :C1)))\n\
InverseObjectProperties(:r0 :r1)\n\
ObjectPropertyDomain(ObjectInverseOf(:r1) ObjectMinCardinality(1 :r0 :C2))\n\
DisjointClasses(ObjectAllValuesFrom(:r0 :C2) ObjectIntersectionOf(:C1 :C3))\n";

#[test]
fn satisfiability_does_not_depend_on_the_caches() {
    for ofn in [
        "SubClassOf(:A ObjectSomeValuesFrom(:r :B)) SubClassOf(:B :C) DisjointClasses(:C :D) \
         SubClassOf(:E ObjectIntersectionOf(:D ObjectSomeValuesFrom(:r :A)))",
        "SubClassOf(:A ObjectSomeValuesFrom(:r :B)) SubClassOf(:B ObjectSomeValuesFrom(:r :B)) \
         SubClassOf(:C ObjectAllValuesFrom(:r ObjectComplementOf(:B))) \
         SubClassOf(:D ObjectIntersectionOf(:A :C))",
        "SubClassOf(:A ObjectUnionOf(:B :C)) SubClassOf(:B ObjectSomeValuesFrom(:r :D)) \
         SubClassOf(:C ObjectSomeValuesFrom(:r :D)) SubClassOf(:D ObjectComplementOf(:D))",
        "SubClassOf(:A ObjectSomeValuesFrom(ObjectInverseOf(:r) :B)) \
         SubClassOf(:B ObjectAllValuesFrom(:r ObjectComplementOf(:A)))",
        "SubClassOf(:A ObjectMinCardinality(2 :r :B)) \
         SubClassOf(:A ObjectMaxCardinality(1 :r))",
        CARD_194,
        SHI_174,
        SHIQF_247,
    ] {
        let on = answers(ofn, true);
        let off = answers(ofn, false);
        assert_eq!(on.0, off.0, "satisfiability of {ofn}");
    }
}

#[test]
fn the_caches_answer_a_subsumption_the_models_decide() {
    let ofn = "SubClassOf(:A ObjectSomeValuesFrom(:r :B)) EquivalentClasses(:C :A) \
               SubClassOf(:D :E)";
    let (_, on) = answers(ofn, true);
    let (_, off) = answers(ofn, false);
    assert_eq!(on, off);
}

#[test]
fn a_type_set_keeps_its_flags_and_sorts_by_term() {
    let mut terms = Terms::new();
    let a = terms.class(ClassId(0));
    let b = terms.class(ClassId(1));
    let c = terms.class(ClassId(2));
    let types = TypeSet::new(vec![(b, false), (a, true)]);
    assert_eq!(types.iter().collect::<Vec<_>>(), [(a, true), (b, false)]);
    assert_eq!(types.keys().collect::<Vec<_>>(), [a, b]);
    assert_eq!(
        [types.get(a), types.get(b), types.get(c)],
        [Some(true), Some(false), None]
    );
}

#[test]
fn a_merged_conjunction_is_checked_through_the_models_of_its_conjuncts() {
    let mut f = Fx::new(RoleAxioms::default());
    let a = f.terms.class(ClassId(0));
    let b = f.terms.class(ClassId(1));
    let all = f.terms.all(R, a);
    let key = key_of_set(vec![a, b]);
    let mut cache = ConceptCache::default();
    let found = |cache: &ConceptCache, f: &Fx| safety::cached_nodes(cache, f.env(), &key).len();
    // The answer for the conjunction has no model.
    cache.put(&f.terms, key.clone(), CachedNode::Satisfiable);
    assert_eq!(found(&cache, &f), 0, "no models of the conjuncts");
    cache.put(&f.terms, [a].into(), model(&[(a, ind())], &[R]));
    cache.put(&f.terms, [b].into(), model(&[(b, ind())], &[]));
    assert_eq!(found(&cache, &f), 2);
    // A model that has replaced one the answer was made from, and does not merge.
    cache.put(&f.terms, [b].into(), model(&[(all, ind())], &[]));
    assert_eq!(found(&cache, &f), 0);
    // A model of the conjunction itself answers for itself.
    cache.put(&f.terms, key.clone(), model(&[(a, ind()), (b, ind())], &[]));
    assert_eq!(found(&cache, &f), 1);
}

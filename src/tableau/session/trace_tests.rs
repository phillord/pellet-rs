//! The role axioms a clash depends on, with a tracing role box (TASK-140).
//!
//! These ontologies have no TBox, so the role axioms named by the final clash are a whole
//! justification of unsatisfiability, and each test checks it two ways: the exact set expected,
//! with decoy axioms in the box that must not appear, and that the set alone is still
//! unsatisfiable while the box without any one of its axioms is satisfiable.

use super::*;
use crate::kb::rbox::RoleAxiom::{
    self, Asymmetric, Disjoint, Domain, EquivalentRoles, Functional, Irreflexive, Range, Reflexive,
    SubRole, SubRoleChain, Transitive,
};
use crate::kb::rbox::RoleAxioms;
use crate::terms::{ClassId, RoleExpr, RoleId};

const R: RoleExpr = RoleExpr::Named(RoleId(0));
const S: RoleExpr = RoleExpr::Named(RoleId(1));
const T: RoleExpr = RoleExpr::Named(RoleId(2));
const U: RoleExpr = RoleExpr::Named(RoleId(3));
const P: RoleExpr = RoleExpr::Named(RoleId(4));

fn expressivity() -> Expressivity {
    Expressivity {
        inverse: true,
        cardinality_q: true,
        ..Default::default()
    }
}

fn role_axioms(list: &[RoleAxiom]) -> RoleAxioms {
    let mut a = RoleAxioms::default();
    list.iter().cloned().for_each(|x| a.add(x));
    a
}

/// The clash set of the test, or `None` if the concept is satisfiable.
fn clash(terms: &mut Terms, list: &[RoleAxiom], tracing: bool, concept: TermId) -> Option<DepSet> {
    let axioms = role_axioms(list);
    let mut roles = RoleBox::prepare(&axioms, 5);
    if tracing {
        roles = roles.with_tracing(&axioms, (0..list.len() as u32).map(DepSet::axiom).collect());
    }
    let (unfolder, absorbed) = Unfolder::from_axioms(terms, &Default::default(), None);
    let concept = terms.nnf(concept);
    let test = Test {
        expressivity: &expressivity(),
        unfolder: &unfolder,
        roles: &roles,
        ranges: &absorbed.ranges,
        datatypes: &DatatypeReasoner::new(),
        concept: Some(concept),
        individuals: None,
    };
    let (satisfiable, ds) =
        run_with_clash(terms, test, &mut Carried::default(), None, None).expect("decided");
    assert_eq!(
        satisfiable,
        ds.is_none(),
        "a clash exactly when unsatisfiable"
    );
    ds
}

/// The ids of the axioms the unsatisfiability of `concept` depends on, checked against the
/// justification tests above.
fn justification(terms: &mut Terms, list: &[RoleAxiom], concept: TermId) -> Vec<u32> {
    let ds = clash(terms, list, true, concept).expect("unsatisfiable");
    assert!(
        !ds.axioms().any(|a| a == DepSet::UNTRACED),
        "no TBox axiom is involved"
    );
    let ids: Vec<u32> = ds.axioms().collect();
    // Without tracing the answer is the same and no axiom is named.
    let plain = clash(terms, list, false, concept).expect("unsatisfiable");
    assert!(!plain.has_axioms());
    let pick = |skip: Option<u32>| -> Vec<RoleAxiom> {
        ids.iter()
            .filter(|&&i| Some(i) != skip)
            .map(|&i| list[i as usize].clone())
            .collect()
    };
    assert!(
        clash(terms, &pick(None), false, concept).is_some(),
        "the named axioms alone are enough"
    );
    for &i in &ids {
        assert!(
            clash(terms, &pick(Some(i)), false, concept).is_none(),
            "axiom {i} is needed"
        );
    }
    ids
}

struct Fx {
    t: Terms,
}

impl Fx {
    fn new() -> Self {
        Fx { t: Terms::new() }
    }
    fn c(&mut self, n: u32) -> TermId {
        self.t.class(ClassId(n))
    }
    /// `some(r1, some(r2, .. filler))`.
    fn path(&mut self, roles: &[RoleExpr], filler: TermId) -> TermId {
        roles.iter().rev().fold(filler, |f, &r| self.t.some(r, f))
    }
}

#[test]
fn a_sub_role_path_is_named_with_nothing_else() {
    let mut f = Fx::new();
    let a = f.c(0);
    let not_a = f.t.not(a);
    // some R. not A, all S. A, with R <= T <= S: two axioms, and the decoys are left out.
    let (some, all) = (f.path(&[R], not_a), f.t.all(S, a));
    let c = f.t.and([some, all]);
    let list = [
        SubRole { sub: U, sup: P },
        SubRole { sub: R, sup: T },
        SubRole { sub: T, sup: S },
        SubRole { sub: S, sup: U },
    ];
    assert_eq!(justification(&mut f.t, &list, c), [1, 2]);
    // From the other end: the restriction on the neighbour's side, over inverses.
    let (up, all_up) = (f.path(&[R.inverse()], not_a), f.t.all(S.inverse(), a));
    let c = f.t.and([up, all_up]);
    assert_eq!(justification(&mut f.t, &list, c), [1, 2]);
}

#[test]
fn a_clash_behind_a_branch_keeps_the_axioms() {
    let mut f = Fx::new();
    let (a, b) = (f.c(0), f.c(1));
    // Every choice of the disjunction fails the same way, so the final clash is independent of
    // the branch but still names the axiom.
    let (not_a, not_b) = (f.t.not(a), f.t.not(b));
    let either = f.t.or([a, b]);
    let (all_a, all_b) = (f.t.all(S, not_a), f.t.all(S, not_b));
    let neighbour = f.path(&[R], either);
    let c = f.t.and([neighbour, all_a, all_b]);
    let list = [SubRole { sub: U, sup: S }, SubRole { sub: R, sup: S }];
    assert_eq!(justification(&mut f.t, &list, c), [1]);
}

#[test]
fn chains_name_the_chain_axiom_and_the_sub_roles_under_it() {
    let mut f = Fx::new();
    let a = f.c(0);
    let not_a = f.t.not(a);
    // R o S <= T, and P <= R: a P-then-S path puts A on a T-neighbour.
    let (path, all_t) = (f.path(&[P, S], not_a), f.t.all(T, a));
    let c = f.t.and([path, all_t]);
    let list = [
        SubRole { sub: U, sup: R },
        SubRoleChain {
            chain: vec![R, S],
            sup: T,
        },
        SubRole { sub: P, sup: R },
        SubRoleChain {
            chain: vec![S, S],
            sup: U,
        },
    ];
    assert_eq!(justification(&mut f.t, &list, c), [1, 2]);
    // Transitivity is the chain `t o t`, and the inverse of the axiom serves the inverse role.
    let (path, all_r) = (f.path(&[R, R], not_a), f.t.all(R, a));
    let c = f.t.and([path, all_r]);
    let list = [SubRole { sub: S, sup: U }, Transitive(R)];
    assert_eq!(justification(&mut f.t, &list, c), [1]);
    let (up, all_up) = (
        f.path(&[R.inverse(), R.inverse()], not_a),
        f.t.all(R.inverse(), a),
    );
    let c = f.t.and([up, all_up]);
    assert_eq!(justification(&mut f.t, &list, c), [1]);
    // A transitive role below the restriction's role: its chain `s o s` is one of the role's.
    let (path, all_u) = (f.path(&[S, S], not_a), f.t.all(U, a));
    let c = f.t.and([path, all_u]);
    let list = [
        SubRole { sub: S, sup: U },
        Transitive(S),
        Transitive(P),
        SubRole { sub: R, sup: S },
    ];
    assert_eq!(justification(&mut f.t, &list, c), [0, 1]);
    // And below that, a sub-role of the transitive one.
    let (path, all_s) = (f.path(&[R, R], not_a), f.t.all(S, a));
    let c = f.t.and([path, all_s]);
    assert_eq!(justification(&mut f.t, &list, c), [1, 3]);
}

#[test]
fn asymmetric_irreflexive_and_reflexive_roles() {
    let mut f = Fx::new();
    let top = f.t.top();
    // An edge over a role that is its own inverse and asymmetric.
    let c = f.path(&[R], top);
    let list = [
        SubRole { sub: U, sup: P },
        EquivalentRoles(R, R.inverse()),
        Asymmetric(R),
    ];
    assert_eq!(justification(&mut f.t, &list, c), [1, 2]);
    // An edge over a sub-role of both an asymmetric role and its inverse (TASK-139).
    let c = f.path(&[S], top);
    let list = [
        Reflexive(P),
        SubRole { sub: S, sup: R },
        SubRole {
            sub: S,
            sup: R.inverse(),
        },
        Asymmetric(R),
    ];
    assert_eq!(justification(&mut f.t, &list, c), [1, 2, 3]);
    // A reflexive role under an irreflexive one.
    let list = [
        Reflexive(P),
        SubRole { sub: S, sup: R },
        Irreflexive(R),
        Reflexive(S),
    ];
    assert_eq!(justification(&mut f.t, &list, top), [1, 2, 3]);
    // A reflexive role under a role that is not `Self`.
    let own = f.t.self_restriction(R);
    let not_own = f.t.not(own);
    let list = [Reflexive(P), SubRole { sub: S, sup: R }, Reflexive(S)];
    assert_eq!(justification(&mut f.t, &list, not_own), [1, 2]);
}

#[test]
fn disjoint_roles_name_the_axiom_and_both_ways_up() {
    let mut f = Fx::new();
    let top = f.t.top();
    let (some_u, some_p) = (f.path(&[U], top), f.path(&[P], top));
    let max1 = f.t.max(1, T, top);
    let c = f.t.and([some_u, some_p, max1]);
    let list = [
        SubRole { sub: U, sup: R },
        SubRole { sub: P, sup: S },
        SubRole { sub: U, sup: T },
        SubRole { sub: P, sup: T },
        Disjoint(R, S),
        Transitive(S),
    ];
    // Every one of the sub-role axioms is needed, for the max restriction or the disjointness.
    assert_eq!(justification(&mut f.t, &list, c), [0, 1, 2, 3, 4]);
}

#[test]
fn domains_and_ranges_name_their_axioms_and_the_way_up() {
    let mut f = Fx::new();
    let (top, a) = (f.t.top(), f.c(0));
    let not_a = f.t.not(a);
    let c = f.path(&[S], top);
    let c = f.t.and([c, not_a]);
    let list = [
        SubRole { sub: R, sup: U },
        SubRole { sub: S, sup: R },
        Domain { role: R, class: a },
    ];
    assert_eq!(justification(&mut f.t, &list, c), [1, 2]);
    // A range is the domain of the inverse.
    let c = f.path(&[S], not_a);
    let list = [
        SubRole { sub: R, sup: U },
        SubRole { sub: S, sup: R },
        Range { role: R, class: a },
    ];
    assert_eq!(justification(&mut f.t, &list, c), [1, 2]);
    let c = f.path(&[S.inverse()], top);
    let c = f.t.and([c, not_a]);
    assert_eq!(justification(&mut f.t, &list, c), [1, 2]);
}

#[test]
fn functional_roles_and_maximum_restrictions() {
    let mut f = Fx::new();
    let a = f.c(0);
    let (not_a, top) = (f.t.not(a), f.t.top());
    // Two different neighbours over a role below a functional one.
    let (with_a, without_a) = (f.path(&[S], a), f.path(&[S], not_a));
    let c = f.t.and([with_a, without_a]);
    let list = [
        SubRole { sub: U, sup: P },
        SubRole { sub: S, sup: R },
        Functional(R),
    ];
    assert_eq!(justification(&mut f.t, &list, c), [1, 2]);
    // Inverse-functional: the predecessors of a node over a role.
    let (with_a, without_a) = (f.path(&[R.inverse()], a), f.path(&[R.inverse()], not_a));
    let c = f.t.and([with_a, without_a]);
    let list = [Functional(R.inverse())];
    assert_eq!(justification(&mut f.t, &list, c), [0]);
    // `max(1, T)` with two roles below T.
    let (with_a, without_a) = (f.path(&[R], a), f.path(&[S], not_a));
    let max1 = f.t.max(1, T, top);
    let c = f.t.and([with_a, without_a, max1]);
    let list = [
        SubRole { sub: R, sup: T },
        SubRole { sub: U, sup: T },
        SubRole { sub: S, sup: T },
    ];
    assert_eq!(justification(&mut f.t, &list, c), [0, 2]);
    // `max(0, T)`.
    let none = f.t.max(0, T, top);
    let c = f.t.and([with_a, none]);
    assert_eq!(justification(&mut f.t, &list, c), [0]);
}

//! The DL TBox: unfoldable definitions plus leftover general axioms (Pellet `TBoxExpImpl`,
//! the default `USE_LEGACY_TBOX` path, with [`TuBox`] and [`TgBox`]).
//!
//! [`Unfolder::add_axiom`] routes each class axiom: disjointness becomes subclass-of-negation,
//! then the axiom goes to the `TuBox` if it is an acyclic definition, else to the `TgBox` as a
//! general concept inclusion. [`Unfolder::prepare`] absorbs the general axioms (mostly into
//! the `TuBox`), builds the universal concept from what is left, and normalises the unfolding
//! map. The tableau then asks [`Unfolder::unfold`] what to add for a term, where `Top` also
//! yields one disjunction `not(C) or D` per axiom that stayed general (Pellet's `UC`).
//!
//! Not here yet: nominal and has-value absorption (they need the ABox, see [`super::tg`]),
//! and told subsumers, which Pellet computes in the classifier (`CDOptimizedTaxonomyBuilder`,
//! TASK-24).

use std::collections::HashSet;

use super::tg::{Domain, DomainRoles, TgBox, Typing};
use super::tu::{DefKind, Range, TuBox};
use super::{Axiom, Axioms};
use crate::tableau::depset::DepSet;
use crate::terms::{TermId, Terms};

/// What preparing the TBox moved into the role box and the ABox.
#[derive(Debug, Default)]
pub struct Absorbed {
    /// Ranges from `Top subClassOf all(r, C)`; [`Unfolder::range_why`] says which axioms.
    pub ranges: Vec<Range>,
    /// Domains from general axioms with a `some` or `min 1` on the left; only when the
    /// caller allowed domain absorption.
    pub domains: Vec<Domain>,
    /// The axioms behind each domain, empty sets unless tracing.
    pub domain_why: Vec<DepSet>,
    /// Classes for individuals, from general axioms with a nominal or `some(r, {a})` on the
    /// left; the caller adds them to the ABox.
    pub individuals: Vec<Typing>,
    /// The axioms behind each of `individuals`.
    pub individual_why: Vec<DepSet>,
}

#[derive(Debug, Default)]
pub struct Unfolder {
    tu: TuBox,
    tg: TgBox,
    /// Axioms already added, after disjointness expansion; Pellet ignores repeats.
    seen: HashSet<Axiom>,
    /// The subclass axioms absorption derived (see [`Absorption::derived`]).
    derived: Vec<Axiom>,
    /// The axioms behind each range [`Unfolder::prepare`] absorbed.
    range_why: Vec<DepSet>,
    /// Whether the unfolder keeps the ontology axioms behind what it unfolds.
    traced: bool,
}

impl Unfolder {
    /// A prepared unfolder for `axioms`, and what was absorbed into the role box. Domain
    /// absorption happens only if `domain_roles` is given (see [`DomainRoles`]), which also
    /// limits the roles whose ranges are absorbed.
    pub fn from_axioms(
        terms: &mut Terms,
        axioms: &Axioms,
        domain_roles: DomainRoles,
    ) -> (Self, Absorbed) {
        Self::build(terms, axioms, None, domain_roles)
    }

    /// [`Unfolder::from_axioms`] for a tracing run: `why[i]` is the set naming the ontology
    /// axioms axiom `i` comes from. Everything the unfolder derives keeps the sets of the axioms
    /// it came from ([`Unfolder::unfold_why`], [`Unfolder::range_why`], the [`Absorbed`] sets).
    pub fn from_traced_axioms(
        terms: &mut Terms,
        axioms: &Axioms,
        why: &[DepSet],
        domain_roles: DomainRoles,
    ) -> (Self, Absorbed) {
        Self::build(terms, axioms, Some(why), domain_roles)
    }

    fn build(
        terms: &mut Terms,
        axioms: &Axioms,
        why: Option<&[DepSet]>,
        domain_roles: DomainRoles,
    ) -> (Self, Absorbed) {
        let traced = why.is_some();
        let mut unfolder = Unfolder {
            traced,
            ..Default::default()
        };
        unfolder.tu.traced = traced;
        for (i, axiom) in axioms.iter().enumerate() {
            let why = why.map(|w| w[i].clone()).unwrap_or_default();
            unfolder.add_axiom(terms, axiom, why);
        }
        let absorbed = unfolder.prepare(terms, domain_roles);
        (unfolder, absorbed)
    }

    /// The subclass axioms that absorption derived from the general axioms, which Pellet's TBox
    /// lists beside the asserted ones.
    pub fn derived_axioms(&self) -> &[Axiom] {
        &self.derived
    }

    /// The definitions.
    pub fn tu(&self) -> &TuBox {
        &self.tu
    }

    /// The general axioms, absorbed or not.
    pub fn tg(&self) -> &TgBox {
        &self.tg
    }

    /// Number of general axioms left after absorption (the size of `UC`), once prepared.
    pub fn general_len(&self) -> usize {
        self.tg.uc().len()
    }

    /// Add a class axiom, which comes from the ontology axioms `why` (the empty set unless
    /// tracing); false if it (or all its expansions) was already present.
    pub fn add_axiom(&mut self, terms: &mut Terms, axiom: &Axiom, why: DepSet) -> bool {
        let mut added = false;
        match axiom {
            Axiom::SubClassOf { .. } | Axiom::EquivalentClasses(..) => {
                added = self.add_one(terms, axiom.clone(), why);
            }
            Axiom::DisjointClasses(classes) => {
                for (i, &c1) in classes.iter().enumerate() {
                    for &c2 in &classes[i + 1..] {
                        added |= self.add_disjoint(terms, c1, c2, &why);
                    }
                }
            }
        }
        added
    }

    /// `c1 subClassOf not(c2)`, and the converse when `c2` is a named class (Pellet
    /// `addDisjointAxiom`): the converse of a complex `c2` is not a definition anyway.
    fn add_disjoint(&mut self, terms: &mut Terms, c1: TermId, c2: TermId, why: &DepSet) -> bool {
        let not_c2 = terms.not(c2);
        let mut added = self.add_one(
            terms,
            Axiom::SubClassOf {
                sub: c1,
                sup: not_c2,
            },
            why.clone(),
        );
        if terms.is_class(c2) {
            let not_c1 = terms.not(c1);
            added |= self.add_one(
                terms,
                Axiom::SubClassOf {
                    sub: c2,
                    sup: not_c1,
                },
                why.clone(),
            );
        }
        added
    }

    fn add_one(&mut self, terms: &mut Terms, axiom: Axiom, why: DepSet) -> bool {
        if !self.seen.insert(axiom.clone()) {
            return false;
        }
        match axiom {
            Axiom::SubClassOf { sub, sup } => {
                if !self
                    .tu
                    .add_if_unfoldable(terms, DefKind::SubClassOf, sub, sup, why.clone())
                {
                    self.tg.add_sub(sub, sup, why);
                }
            }
            Axiom::EquivalentClasses(c1, c2) => {
                // Pellet tries the name on the left, then on the right.
                if !self
                    .tu
                    .add_if_unfoldable(terms, DefKind::Equivalent, c1, c2, why.clone())
                {
                    if self
                        .tu
                        .add_if_unfoldable(terms, DefKind::Equivalent, c2, c1, why.clone())
                    {
                        self.seen.insert(Axiom::EquivalentClasses(c2, c1));
                    } else {
                        self.tg.add_equivalent(c1, c2, why);
                    }
                }
            }
            Axiom::DisjointClasses(_) => unreachable!("expanded by add_axiom"),
        }
        true
    }

    /// Absorb the general axioms, build `UC` and normalise the unfolding map (Pellet
    /// `prepare`). Returns what the caller must add to the role box.
    pub fn prepare(&mut self, terms: &mut Terms, domain_roles: DomainRoles) -> Absorbed {
        let absorbed = self.tg.absorb(terms, &mut self.tu, domain_roles);
        self.derived = absorbed
            .derived
            .iter()
            .map(|&(sub, sup)| Axiom::SubClassOf { sub, sup })
            .collect();
        self.tg.internalize(terms);
        let ranges = self.tu.normalize(terms, domain_roles);
        self.range_why = ranges.why;
        Absorbed {
            ranges: ranges.ranges,
            domains: absorbed.domains,
            domain_why: absorbed.domain_why,
            individuals: absorbed.individuals,
            individual_why: absorbed.individual_why,
        }
    }

    /// What to add to a node that gets `c`: its definitions, and for `Top` the general axioms.
    pub fn unfold(&self, terms: &Terms, c: TermId) -> impl Iterator<Item = TermId> + '_ {
        let general: &[TermId] = if c == terms.top() { self.tg.uc() } else { &[] };
        self.tu.unfold(c).iter().chain(general).copied()
    }

    /// Whether this unfolder keeps the ontology axioms behind what it unfolds (it was made by
    /// [`Unfolder::from_traced_axioms`]).
    pub fn is_traced(&self) -> bool {
        self.traced
    }

    /// [`Unfolder::unfold`] with the ontology axioms behind each term (empty sets unless
    /// [`Unfolder::is_traced`]): the axiom that gave the definition or general axiom, and the
    /// ones its absorption used.
    pub fn unfold_why(&self, terms: &Terms, c: TermId) -> Vec<(TermId, DepSet)> {
        let mut out: Vec<_> = self.tu.unfold_why(c).collect();
        if c == terms.top() {
            out.extend(
                self.tg
                    .uc()
                    .iter()
                    .copied()
                    .zip(self.tg.uc_why().iter().cloned()),
            );
        }
        out
    }

    /// The ontology axioms behind the range `ranges[i]` this unfolder absorbed.
    pub fn range_why(&self, i: usize) -> DepSet {
        self.range_why.get(i).cloned().unwrap_or_default()
    }

    /// A class with no equivalence definition (Pellet `isPrimitive`).
    pub fn is_primitive(&self, terms: &Terms, c: TermId) -> bool {
        terms.is_class(c) && self.tu.is_primitive(c)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::terms::{ClassId, RoleExpr, RoleId};

    const R: RoleExpr = RoleExpr::Named(RoleId(0));

    struct Fx {
        t: Terms,
        u: Unfolder,
        ranges: Vec<Range>,
    }

    impl Fx {
        fn new() -> Self {
            Fx {
                t: Terms::new(),
                u: Unfolder::default(),
                ranges: Vec::new(),
            }
        }
        fn c(&mut self, n: u32) -> TermId {
            self.t.class(ClassId(n))
        }
        fn sub(&mut self, a: TermId, b: TermId) -> bool {
            self.u.add_axiom(
                &mut self.t,
                &Axiom::SubClassOf { sub: a, sup: b },
                DepSet::empty(),
            )
        }
        fn eq(&mut self, a: TermId, b: TermId) -> bool {
            self.u.add_axiom(
                &mut self.t,
                &Axiom::EquivalentClasses(a, b),
                DepSet::empty(),
            )
        }
        fn prepare(&mut self) {
            let absorbed = self.u.prepare(&mut self.t, None);
            self.ranges.extend(absorbed.ranges);
        }
        fn unfold(&self, c: TermId) -> Vec<TermId> {
            self.u.unfold(&self.t, c).collect()
        }
    }

    #[test]
    fn acyclic_definitions_are_unfoldable() {
        let mut f = Fx::new();
        let (a, b, c) = (f.c(0), f.c(1), f.c(2));
        let some = f.t.some(R, c);
        let body = f.t.and([b, some]);
        f.sub(a, body);
        f.sub(b, c);
        f.prepare();
        assert_eq!(f.u.general_len(), 0);
        assert_eq!(f.unfold(a), [body]);
        assert_eq!(f.unfold(b), [c]);
        assert!(f.unfold(c).is_empty());
    }

    #[test]
    fn self_reference_is_absorbed_without_the_cycle_check() {
        let mut f = Fx::new();
        let a = f.c(0);
        let some = f.t.some(R, a);
        f.sub(a, some);
        assert_eq!(f.u.tg().len(), 1);
        f.prepare();
        // Not a definition at first (A depends on itself), but absorption (step II) puts it
        // in the Tu anyway, as Pellet does.
        assert_eq!(f.u.general_len(), 0);
        assert_eq!(f.unfold(a), [some]);
        assert!(f.unfold(f.t.top()).is_empty());
    }

    #[test]
    fn axiom_with_no_name_or_domain_stays_general() {
        let mut f = Fx::new();
        let (a, b) = (f.c(0), f.c(1));
        let (some_a, some_b) = (f.t.some(R, a), f.t.some(R, b));
        f.sub(some_a, some_b);
        f.prepare();
        assert_eq!(f.u.general_len(), 1);
        // not(some(R, A)) or some(R, B), in negation normal form.
        let all_not_a = {
            let na = f.t.not(a);
            f.t.all(R, na)
        };
        let gci = f.t.or([all_not_a, some_b]);
        assert_eq!(f.unfold(f.t.top()), [gci]);
    }

    #[test]
    fn domain_absorption_needs_permission_and_a_simple_role() {
        let (mut t, mut u) = (Terms::new(), Unfolder::default());
        let (a, b) = (t.class(ClassId(0)), t.class(ClassId(1)));
        let (some_a, some_b) = (t.some(R, a), t.some(R, b));
        u.add_axiom(
            &mut t,
            &Axiom::SubClassOf {
                sub: some_a,
                sup: some_b,
            },
            DepSet::empty(),
        );
        let complex = |_: RoleExpr| false;
        let absorbed = u.prepare(&mut t, Some(&complex));
        assert!(absorbed.domains.is_empty());
        assert_eq!(u.general_len(), 1);

        let (mut t, mut u) = (Terms::new(), Unfolder::default());
        let (a, b) = (t.class(ClassId(0)), t.class(ClassId(1)));
        let (some_a, some_b) = (t.some(R, a), t.some(R, b));
        u.add_axiom(
            &mut t,
            &Axiom::SubClassOf {
                sub: some_a,
                sup: some_b,
            },
            DepSet::empty(),
        );
        let simple = |_: RoleExpr| true;
        let absorbed = u.prepare(&mut t, Some(&simple));
        assert_eq!(u.general_len(), 0);
        // Pellet keeps the `some` in the set it negates: domain not(some(R, A) and all(R, not B)).
        let all_not_a = {
            let na = t.not(a);
            t.all(R, na)
        };
        let expected = t.or([all_not_a, some_b]);
        assert_eq!(absorbed.domains, [(R, expected)]);
    }

    #[test]
    fn min_one_on_the_left_is_a_domain() {
        let mut f = Fx::new();
        let (a, b) = (f.c(0), f.c(1));
        let top = f.t.top();
        let min1 = f.t.min(1, R, top);
        let min2 = f.t.min(2, R, top);
        f.sub(min1, a);
        f.sub(min2, b);
        let simple = |_: RoleExpr| true;
        let absorbed = f.u.prepare(&mut f.t, Some(&simple));
        assert_eq!(absorbed.domains, [(R, a)]);
        // min 2 is not a domain; no name either, so it stays general.
        assert_eq!(f.u.general_len(), 1);
    }

    #[test]
    fn defined_name_on_the_left_is_replaced_by_its_definition() {
        // D = and(A, B) is a definition. `D and E subClassOf not(E)`-style axioms absorb
        // into E after D is expanded (step III) and the conjunction split (step V).
        let mut f = Fx::new();
        let (a, b, d, e) = (f.c(0), f.c(1), f.c(2), f.c(3));
        let ab = f.t.and([a, b]);
        f.eq(d, ab);
        let some_e = f.t.some(R, e);
        let lhs = f.t.and([d, some_e]);
        let c = f.c(4);
        f.sub(lhs, c);
        f.prepare();
        assert_eq!(f.u.general_len(), 0);
        // The first name in the set wins, A or B by term id: the axiom is no longer general
        // and D's own unfolding is unchanged.
        assert_eq!(f.unfold(d), [ab]);
        assert!(!f.unfold(a).is_empty() || !f.unfold(b).is_empty());
    }

    #[test]
    fn disjunction_on_the_left_absorbs_each_disjunct() {
        let mut f = Fx::new();
        let (a, b, c) = (f.c(0), f.c(1), f.c(2));
        let or = f.t.or([a, b]);
        f.sub(or, c);
        f.prepare();
        assert_eq!(f.u.general_len(), 0);
        assert_eq!(f.unfold(a), [c]);
        assert_eq!(f.unfold(b), [c]);
    }

    #[test]
    fn top_on_the_left_defines_top() {
        let mut f = Fx::new();
        let (a, b) = (f.c(0), f.c(1));
        let top = f.t.top();
        let some_a = f.t.some(R, a);
        let some_b = f.t.some(R, b);
        // A top definition with a general body: Top subClassOf (some(R, A) or some(R, B)).
        let body = f.t.or([some_a, some_b]);
        f.sub(top, body);
        f.prepare();
        assert_eq!(f.unfold(top), [body]);
        assert_eq!(f.u.general_len(), 0);
    }

    #[test]
    fn indirect_cycle_is_absorbed_into_the_tu() {
        let mut f = Fx::new();
        let (a, b, c) = (f.c(0), f.c(1), f.c(2));
        f.sub(a, b);
        f.sub(b, c);
        f.sub(c, a);
        f.prepare();
        // The checked adds stop at C subClassOf A; absorption then puts it in the Tu anyway.
        assert_eq!(f.u.tu().len(), 3);
        assert_eq!(f.u.general_len(), 0);
        assert_eq!(f.unfold(a), [b]);
        assert_eq!(f.unfold(c), [a]);
    }

    #[test]
    fn cycle_through_a_restriction_counts() {
        let mut f = Fx::new();
        let (a, b) = (f.c(0), f.c(1));
        let some_a = f.t.some(R, a);
        f.sub(b, some_a);
        f.sub(a, b);
        assert_eq!(f.u.tg().len(), 1);
        f.prepare();
        assert_eq!(f.u.general_len(), 0);
        assert!(f.u.tu().contains(b) && f.u.tu().contains(a));
    }

    #[test]
    fn equivalence_unfolds_both_polarities() {
        let mut f = Fx::new();
        let (a, b, c) = (f.c(0), f.c(1), f.c(2));
        let body = f.t.and([b, c]);
        f.eq(a, body);
        f.prepare();
        assert_eq!(f.unfold(a), [body]);
        let not_a = f.t.not(a);
        let (nb, nc) = (f.t.not(b), f.t.not(c));
        let not_body = f.t.or([nb, nc]);
        assert_eq!(f.unfold(not_a), [not_body]);
        assert!(!f.u.is_primitive(&f.t, a));
        assert!(f.u.is_primitive(&f.t, b));
    }

    #[test]
    fn equivalence_with_a_complex_left_side_is_reversed() {
        let mut f = Fx::new();
        let (a, b, c) = (f.c(0), f.c(1), f.c(2));
        let left = f.t.and([b, c]);
        f.eq(left, a);
        f.prepare();
        assert_eq!(f.u.general_len(), 0);
        assert_eq!(f.unfold(a), [left]);
    }

    #[test]
    fn equivalence_after_a_subclass_axiom_moves_to_the_other_name() {
        let mut f = Fx::new();
        let (a, b, c) = (f.c(0), f.c(1), f.c(2));
        f.sub(a, b);
        // A already has a subclass definition, so the equivalence defines C instead.
        f.eq(a, c);
        f.prepare();
        assert!(f.u.tu().contains(c));
        assert_eq!(f.u.general_len(), 0);
        assert_eq!(f.unfold(c), [a]);
    }

    #[test]
    fn second_equivalence_for_a_name_is_general() {
        let mut f = Fx::new();
        let (a, b, c) = (f.c(0), f.c(1), f.c(2));
        f.eq(a, b);
        f.eq(a, c);
        // The second equivalence cannot define A; reversed, C is free.
        f.prepare();
        assert_eq!(f.u.general_len(), 0);
        assert!(f.u.tu().contains(c));
    }

    #[test]
    fn complex_equivalence_that_cannot_define_is_partly_absorbed() {
        let mut f = Fx::new();
        let (a, b, c) = (f.c(0), f.c(1), f.c(2));
        let (l, r) = (f.t.and([a, b]), f.t.some(R, c));
        f.eq(l, r);
        assert_eq!(f.u.tg().len(), 1);
        f.prepare();
        // A and B (the left side) absorb in one direction; in the other, the disjunction
        // not(A) or not(B) is split into two general axioms.
        assert_eq!(f.u.general_len(), 2);
        assert!(f.u.tu().contains(a) || f.u.tu().contains(b));
    }

    #[test]
    fn disjointness_becomes_subclass_of_negation() {
        let mut f = Fx::new();
        let (a, b, c) = (f.c(0), f.c(1), f.c(2));
        assert!(f.u.add_axiom(
            &mut f.t,
            &Axiom::DisjointClasses(vec![a, b, c]),
            DepSet::empty()
        ));
        f.prepare();
        let (nb, nc) = (f.t.not(b), f.t.not(c));
        // A depends on B and C, so B subClassOf not(A) would close a cycle; so would the
        // converses for C. Three of the six expansions go to the Tg, and are absorbed.
        assert_eq!(f.unfold(a), [nb, nc]);
        assert_eq!(f.u.tu().len(), 3);
        assert_eq!(f.u.general_len(), 0);
    }

    #[test]
    fn repeated_axiom_is_ignored() {
        let mut f = Fx::new();
        let (a, b) = (f.c(0), f.c(1));
        assert!(f.sub(a, b));
        assert!(!f.sub(a, b));
        f.prepare();
        assert_eq!(f.unfold(a), [b]);
    }

    #[test]
    fn top_definitions_become_ranges() {
        let mut f = Fx::new();
        let (a, b) = (f.c(0), f.c(1));
        let top = f.t.top();
        let all_a = f.t.all(R, a);
        let all_b = f.t.all(R.inverse(), b);
        let both = f.t.and([all_a, all_b]);
        f.sub(top, both);
        f.prepare();
        assert_eq!(f.ranges.len(), 2);
        assert!(f.ranges.contains(&(R, a)) && f.ranges.contains(&(R.inverse(), b)));
        assert!(f.unfold(top).is_empty());
    }

    #[test]
    fn top_definition_keeps_the_rest() {
        let mut f = Fx::new();
        let (a, b) = (f.c(0), f.c(1));
        let top = f.t.top();
        let all_a = f.t.all(R, a);
        let body = f.t.and([all_a, b]);
        f.sub(top, body);
        f.prepare();
        assert_eq!(f.ranges, [(R, a)]);
        assert_eq!(f.unfold(top), [b]);
    }

    #[test]
    fn normalize_is_incremental() {
        let mut f = Fx::new();
        let (a, b, c) = (f.c(0), f.c(1), f.c(2));
        f.sub(a, b);
        f.prepare();
        f.sub(a, c);
        f.prepare();
        assert_eq!(f.unfold(a), [b, c]);
    }

    #[test]
    fn disjunctive_body_is_in_negation_normal_form() {
        let mut f = Fx::new();
        let (a, b, c) = (f.c(0), f.c(1), f.c(2));
        let (nb, nc) = (f.t.not(b), f.t.not(c));
        let nbc = f.t.and([nb, nc]);
        let body = f.t.not(nbc);
        f.sub(a, body);
        f.prepare();
        let or = f.t.or([b, c]);
        assert_eq!(f.unfold(a), [or]);
    }

    /// Render a term like Pellet's `ATermUtils.toString`, operands sorted, local names only.
    fn render(kb: &crate::kb::KnowledgeBase<horned_owl::model::RcStr>, t: TermId) -> String {
        use crate::terms::Term;
        fn local(iri: &str) -> &str {
            iri.rsplit('#').next().unwrap()
        }
        let role = |r: RoleExpr| {
            let (_, iri) = kb.roles().find(|&(id, _)| id == r.role()).unwrap();
            local(iri.as_ref()).to_string()
        };
        let list = |ops: &[TermId]| {
            let mut v: Vec<_> = ops.iter().map(|&o| render(kb, o)).collect();
            v.sort();
            v.join(", ")
        };
        match kb.terms.get(t) {
            Term::Top => "owl:Thing".into(),
            Term::Bottom => "owl:Nothing".into(),
            Term::Class(c) => local(kb.class_iri(*c).as_ref()).into(),
            Term::Not(c) => format!("not({})", render(kb, *c)),
            Term::And(ops) => format!("and([{}])", list(ops)),
            Term::Or(ops) => format!("or([{}])", list(ops)),
            Term::Some(r, c) => format!("some({}, {})", role(*r), render(kb, *c)),
            Term::All(r, c) => format!("all({}, {})", role(*r), render(kb, *c)),
            Term::Max(n, r, c) => format!("max({}, {}, {})", role(*r), n, render(kb, *c)),
            other => format!("{other:?}"),
        }
    }

    /// Pellet's `Tu` for `gold-standard/tbox-repros/acyclic.ofn` (`gold-standard/tbox_dump.sh`), where no
    /// axiom is a cycle or a general axiom, so absorption changes nothing. The ontology has
    /// no order-dependent choices; `Top subClassOf all(s, Q)` is absorbed into a range.
    /// Our prepared Tu (sorted lines like Pellet's dump, operands sorted), the number of
    /// general axioms left, and the absorbed ranges, for an `.ofn` ontology.
    fn prepared(src: &str) -> (Vec<String>, usize, Vec<String>) {
        let cfg = horned_owl::io::ParserConfiguration::<horned_owl::model::RcStr>::default();
        let (ont, _): (crate::reasoner::Ontology, _) =
            horned_owl::io::ofn::reader::read(&mut src.as_bytes(), cfg).unwrap();
        let mut kb = crate::kb::load::load(&ont).kb;
        let axioms = kb.tbox.clone();
        let (u, absorbed) = Unfolder::from_axioms(&mut kb.terms, &axioms, None);
        let ids: Vec<_> = kb.classes().map(|(c, _)| c).collect();
        let mut names: Vec<TermId> = ids.into_iter().map(|c| kb.terms.class(c)).collect();
        let nots: Vec<TermId> = names.iter().map(|&c| kb.terms.not(c)).collect();
        names.extend(nots);
        let mut tu = Vec::new();
        for n in names {
            let mut bodies: Vec<_> = u.unfold(&kb.terms, n).map(|b| render(&kb, b)).collect();
            if !bodies.is_empty() {
                bodies.sort();
                tu.push(format!("{} -> {}", render(&kb, n), bodies.join("; ")));
            }
        }
        tu.sort();
        let ranges = absorbed.ranges.iter().map(|r| render(&kb, r.1)).collect();
        (tu, u.general_len(), ranges)
    }

    /// Pellet's `Tu` for `gold-standard/tbox-repros/acyclic.ofn` (`gold-standard/tbox_dump.sh`), where no
    /// axiom is a cycle or a general axiom, so absorption changes nothing. The ontology has
    /// no order-dependent choices; `Top subClassOf all(s, Q)` is absorbed into a range.
    #[test]
    fn matches_pellet_on_an_acyclic_tbox() {
        let (tu, general, ranges) =
            prepared(include_str!("../../gold-standard/tbox-repros/acyclic.ofn"));
        assert_eq!(general, 0);
        assert_eq!(
            tu,
            [
                "A -> B; max(r, 2, C); or([D, E])",
                "B -> some(r, C)",
                "F -> and([A, D])",
                "G -> and([B, C])",
                "H -> all(r, not(C))",
                "S -> owl:Nothing",
                "not(F) -> or([not(A), not(D)])",
                "not(G) -> or([not(B), not(C)])",
            ]
        );
        assert_eq!(ranges, ["Q"]);
    }

    /// Pellet's prepared `Tu` for `gold-standard/tbox-repros/mixed.ofn`, which has cyclic definitions
    /// (`C -> A`, `D -> some(r, D)`) that only absorption puts in the Tu, equivalences that
    /// cannot be definitions, and disjointness. Pellet picks the name to absorb into by hash
    /// order; the first name in the set is used here, so the lines for `B`, `F`, `G`, `H`,
    /// `K`, `L` and `M` differ in where a conjunct lands (the absorbed axioms are equivalent;
    /// [`absorption_preserves_the_models`] checks that). Pellet's lines, for comparison:
    ///
    /// ```text
    /// B -> C                  F -> G; E; or([not(B), G, H])
    /// G -> and([B, F])        H -> and([B, F])
    /// K -> not(L); not(M)     L -> not(K); not(M)     M -> not(L)
    /// ```
    ///
    /// All the other lines, an empty `Tg` and the range list are identical.
    #[test]
    fn mixed_tbox_matches_pellet_up_to_the_choice_of_name() {
        let (tu, general, ranges) =
            prepared(include_str!("../../gold-standard/tbox-repros/mixed.ofn"));
        assert_eq!(general, 0);
        assert_eq!(ranges, ["Q"]);
        let identical = [
            "A -> B",
            "C -> A",
            "D -> some(r, D)",
            "E -> or([G, H])",
            "J -> and([H, I])",
            "S -> owl:Nothing",
            "not(E) -> and([not(G), not(H)])",
            "not(J) -> or([not(H), not(I)])",
        ];
        // Pellet's operand order is by hash code, ours is not: compare lines with the operands of
        // each `and` and `or` sorted.
        let canonical = |line: &str| match line.split_once("([") {
            Some((head, rest)) => {
                let (ops, tail) = rest.split_once("])").expect("closing bracket");
                let mut ops: Vec<&str> = ops.split(", ").collect();
                ops.sort_unstable();
                format!("{head}([{}]){tail}", ops.join(", "))
            }
            None => line.to_string(),
        };
        let ours: Vec<String> = tu.iter().map(|l| canonical(l)).collect();
        for line in identical {
            assert!(ours.contains(&canonical(line)), "missing {line}");
        }
        assert_eq!(tu.len(), 16);
    }

    fn eval(terms: &Terms, v: u32, t: TermId) -> bool {
        use crate::terms::Term;
        match terms.get(t) {
            Term::Top => true,
            Term::Bottom => false,
            Term::Class(c) => v >> c.0 & 1 == 1,
            Term::Not(c) => !eval(terms, v, *c),
            Term::And(ops) => ops.iter().all(|&o| eval(terms, v, o)),
            Term::Or(ops) => ops.iter().any(|&o| eval(terms, v, o)),
            other => unreachable!("propositional terms only: {other:?}"),
        }
    }

    /// A random propositional formula over classes `C0..C4`, `Top`, and/or/not.
    fn build(f: &mut Fx, next: &mut dyn FnMut(u64) -> u64, depth: u32) -> TermId {
        match if depth == 0 { 0 } else { next(5) } {
            0 | 1 => {
                let c = f.c(next(5) as u32);
                if next(3) == 0 {
                    f.t.not(c)
                } else {
                    c
                }
            }
            2 => f.t.top(),
            3 => {
                let (a, b) = (build(f, next, depth - 1), build(f, next, depth - 1));
                f.t.and([a, b])
            }
            _ => {
                let (a, b) = (build(f, next, depth - 1), build(f, next, depth - 1));
                f.t.or([a, b])
            }
        }
    }

    /// Absorption must not change the models. With no roles, a model is a truth assignment
    /// to the class names; the Tu holds in it if every true name has its unfoldings true,
    /// and every false name has the unfoldings of its negation true (equivalences), and `Top`'s
    /// unfoldings are true. Compared with the axioms themselves on random propositional
    /// TBoxes with cycles, equivalences, disjointness and axioms on the left that are
    /// conjunctions and disjunctions.
    #[test]
    fn absorption_preserves_the_models() {
        const N: u32 = 5;
        let mut seed = 99u64;
        let mut next = move |n: u64| {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (seed >> 33) % n
        };
        let mut general_seen = 0;
        for _ in 0..3000 {
            let mut f = Fx::new();
            let mut axioms = Vec::new();
            for _ in 0..1 + next(5) {
                let (l, r) = (build(&mut f, &mut next, 2), build(&mut f, &mut next, 2));
                axioms.push(match next(4) {
                    0 | 1 => Axiom::SubClassOf { sub: l, sup: r },
                    2 => Axiom::EquivalentClasses(l, r),
                    _ => Axiom::DisjointClasses(vec![l, r]),
                });
            }
            for a in &axioms {
                f.u.add_axiom(&mut f.t, a, DepSet::empty());
            }
            f.prepare();
            general_seen += f.u.general_len();
            let literals: Vec<(TermId, TermId)> = (0..N)
                .map(|n| {
                    let c = f.c(n);
                    (c, f.t.not(c))
                })
                .collect();
            for v in 0..1 << N {
                let ev = |t| eval(&f.t, v, t);
                let original = axioms.iter().all(|a| match a {
                    Axiom::SubClassOf { sub, sup } => !ev(*sub) || ev(*sup),
                    Axiom::EquivalentClasses(l, r) => ev(*l) == ev(*r),
                    Axiom::DisjointClasses(cs) => cs.iter().filter(|&&c| ev(c)).count() <= 1,
                });
                let mut ok = f.unfold(f.t.top()).into_iter().all(ev);
                for (n, &(c, not_c)) in literals.iter().enumerate() {
                    let lit = if v >> n & 1 == 1 { c } else { not_c };
                    ok &= f.unfold(lit).into_iter().all(ev);
                }
                assert_eq!(ok, original, "assignment {v:b} for {axioms:?}");
            }
        }
        assert!(general_seen > 0);
    }
}

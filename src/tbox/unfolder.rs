//! The DL TBox: unfoldable definitions plus leftover general axioms (Pellet `TBoxExpImpl`,
//! the default `USE_LEGACY_TBOX` path, with `TuBox` and a minimal `TgBox`).
//!
//! [`Unfolder::add_axiom`] routes each class axiom: disjointness becomes subclass-of-negation,
//! then the axiom goes to the [`TuBox`] if it is an acyclic definition, else it is kept as a
//! general concept inclusion. [`Unfolder::prepare`] normalises the unfolding map. The tableau
//! then asks [`Unfolder::unfold`] what to add for a term, where `Top` also yields one
//! disjunction `not(C) or D` per general axiom (Pellet's `UC`).
//!
//! Not here yet: GCI absorption (`TgBox.absorb`, TASK-67) and nominal absorption, so every
//! non-definition stays in `UC`; and told subsumers, which Pellet computes in the classifier
//! (`CDOptimizedTaxonomyBuilder`, TASK-24).

use std::collections::HashSet;

use super::tu::{DefKind, Range, TuBox};
use super::{Axiom, Axioms};
use crate::terms::{TermId, Terms};

#[derive(Debug, Default)]
pub struct Unfolder {
    tu: TuBox,
    /// `not(C) or D` for each general axiom `C subClassOf D`, in negation normal form.
    uc: Vec<TermId>,
    /// Axioms already added, after disjointness expansion; Pellet ignores repeats.
    seen: HashSet<Axiom>,
}

impl Unfolder {
    /// A prepared unfolder for `axioms`, and the ranges absorbed from them.
    pub fn from_axioms(terms: &mut Terms, axioms: &Axioms) -> (Self, Vec<Range>) {
        let mut unfolder = Unfolder::default();
        for axiom in axioms.iter() {
            unfolder.add_axiom(terms, axiom);
        }
        let ranges = unfolder.prepare(terms);
        (unfolder, ranges)
    }

    /// The definitions.
    pub fn tu(&self) -> &TuBox {
        &self.tu
    }

    /// Number of general axioms left over.
    pub fn general_len(&self) -> usize {
        self.uc.len()
    }

    /// Add a class axiom; false if it (or all its expansions) was already present.
    pub fn add_axiom(&mut self, terms: &mut Terms, axiom: &Axiom) -> bool {
        let mut added = false;
        match axiom {
            Axiom::SubClassOf { .. } | Axiom::EquivalentClasses(..) => {
                added = self.add_one(terms, axiom.clone());
            }
            Axiom::DisjointClasses(classes) => {
                for (i, &c1) in classes.iter().enumerate() {
                    for &c2 in &classes[i + 1..] {
                        added |= self.add_disjoint(terms, c1, c2);
                    }
                }
            }
        }
        added
    }

    /// `c1 subClassOf not(c2)`, and the converse when `c2` is a named class (Pellet
    /// `addDisjointAxiom`): the converse of a complex `c2` is not a definition anyway.
    fn add_disjoint(&mut self, terms: &mut Terms, c1: TermId, c2: TermId) -> bool {
        let not_c2 = terms.not(c2);
        let mut added = self.add_one(
            terms,
            Axiom::SubClassOf {
                sub: c1,
                sup: not_c2,
            },
        );
        if terms.is_class(c2) {
            let not_c1 = terms.not(c1);
            added |= self.add_one(
                terms,
                Axiom::SubClassOf {
                    sub: c2,
                    sup: not_c1,
                },
            );
        }
        added
    }

    fn add_one(&mut self, terms: &mut Terms, axiom: Axiom) -> bool {
        if !self.seen.insert(axiom.clone()) {
            return false;
        }
        match axiom {
            Axiom::SubClassOf { sub, sup } => {
                if !self
                    .tu
                    .add_if_unfoldable(terms, DefKind::SubClassOf, sub, sup)
                {
                    self.add_general(terms, sub, sup);
                }
            }
            Axiom::EquivalentClasses(c1, c2) => {
                // Pellet tries the name on the left, then on the right.
                if !self
                    .tu
                    .add_if_unfoldable(terms, DefKind::Equivalent, c1, c2)
                {
                    if self
                        .tu
                        .add_if_unfoldable(terms, DefKind::Equivalent, c2, c1)
                    {
                        self.seen.insert(Axiom::EquivalentClasses(c2, c1));
                    } else {
                        self.add_general(terms, c1, c2);
                        self.add_general(terms, c2, c1);
                    }
                }
            }
            Axiom::DisjointClasses(_) => unreachable!("expanded by add_axiom"),
        }
        true
    }

    fn add_general(&mut self, terms: &mut Terms, sub: TermId, sup: TermId) {
        let not_sub = terms.not(sub);
        let gci = terms.or([not_sub, sup]);
        let gci = terms.nnf(gci);
        self.uc.push(gci);
    }

    /// Normalise the unfolding map (Pellet `prepare`); returns the ranges absorbed from
    /// `Top subClassOf all(r, C)`, which the caller adds to the role box.
    pub fn prepare(&mut self, terms: &mut Terms) -> Vec<Range> {
        self.tu.normalize(terms)
    }

    /// What to add to a node that gets `c`: its definitions, and for `Top` the general axioms.
    pub fn unfold(&self, terms: &Terms, c: TermId) -> impl Iterator<Item = TermId> + '_ {
        let general: &[TermId] = if c == terms.top() { &self.uc } else { &[] };
        self.tu.unfold(c).iter().chain(general).copied()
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
            self.u
                .add_axiom(&mut self.t, &Axiom::SubClassOf { sub: a, sup: b })
        }
        fn eq(&mut self, a: TermId, b: TermId) -> bool {
            self.u
                .add_axiom(&mut self.t, &Axiom::EquivalentClasses(a, b))
        }
        fn prepare(&mut self) {
            let r = self.u.prepare(&mut self.t);
            self.ranges.extend(r);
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
    fn self_reference_is_general() {
        let mut f = Fx::new();
        let a = f.c(0);
        let some = f.t.some(R, a);
        f.sub(a, some);
        f.prepare();
        assert!(f.u.tu().is_empty());
        assert_eq!(f.u.general_len(), 1);
        // not(A) or some(R, A) unfolds from Top.
        let not_a = f.t.not(a);
        let gci = f.t.or([not_a, some]);
        assert_eq!(f.unfold(f.t.top()), [gci]);
    }

    #[test]
    fn indirect_cycle_is_cut_at_the_closing_axiom() {
        let mut f = Fx::new();
        let (a, b, c) = (f.c(0), f.c(1), f.c(2));
        f.sub(a, b);
        f.sub(b, c);
        f.sub(c, a);
        f.prepare();
        assert_eq!(f.u.tu().len(), 2);
        assert!(!f.u.tu().contains(c));
        assert_eq!(f.u.general_len(), 1);
        // Order matters: the first two win.
        assert_eq!(f.unfold(a), [b]);
    }

    #[test]
    fn cycle_through_a_restriction_counts() {
        let mut f = Fx::new();
        let (a, b) = (f.c(0), f.c(1));
        let some_a = f.t.some(R, a);
        f.sub(b, some_a);
        f.sub(a, b);
        assert_eq!(f.u.general_len(), 1);
        assert!(f.u.tu().contains(b) && !f.u.tu().contains(a));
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
    fn complex_equivalence_that_cannot_define_is_two_gcis() {
        let mut f = Fx::new();
        let (a, b, c) = (f.c(0), f.c(1), f.c(2));
        let (l, r) = (f.t.and([a, b]), f.t.some(R, c));
        f.eq(l, r);
        assert_eq!(f.u.general_len(), 2);
    }

    #[test]
    fn disjointness_becomes_subclass_of_negation() {
        let mut f = Fx::new();
        let (a, b, c) = (f.c(0), f.c(1), f.c(2));
        assert!(f
            .u
            .add_axiom(&mut f.t, &Axiom::DisjointClasses(vec![a, b, c])));
        f.prepare();
        let (nb, nc) = (f.t.not(b), f.t.not(c));
        // A depends on B and C, so B subClassOf not(A) would close a cycle; so would the
        // converses for C. Three of the six expansions stay general.
        assert_eq!(f.unfold(a), [nb, nc]);
        assert_eq!(f.u.tu().len(), 2);
        assert_eq!(f.u.general_len(), 3);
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

    /// Pellet's `Tu` for `oracle/tbox-repros/acyclic.ofn` (`oracle/tbox_dump.sh`), where no
    /// axiom is a cycle or a general axiom, so absorption changes nothing. The ontology has
    /// no order-dependent choices; `Top subClassOf all(s, Q)` is absorbed into a range.
    #[test]
    fn matches_pellet_on_an_acyclic_tbox() {
        let src = include_str!("../../oracle/tbox-repros/acyclic.ofn");
        let cfg = horned_owl::io::ParserConfiguration::<horned_owl::model::RcStr>::default();
        let (ont, _): (crate::reasoner::Ontology, _) =
            horned_owl::io::ofn::reader::read(&mut src.as_bytes(), cfg).unwrap();
        let mut kb = crate::kb::load::load(&ont).kb;
        let axioms = kb.tbox.clone();
        let (u, ranges) = Unfolder::from_axioms(&mut kb.terms, &axioms);
        assert_eq!(u.general_len(), 0);
        let mut got: Vec<String> = Vec::new();
        let names: Vec<TermId> = {
            let ids: Vec<_> = kb.classes().map(|(c, _)| c).collect();
            let mut v: Vec<TermId> = ids.into_iter().map(|c| kb.terms.class(c)).collect();
            let nots: Vec<TermId> = v.iter().map(|&c| kb.terms.not(c)).collect();
            v.extend(nots);
            v
        };
        for n in names {
            let mut bodies: Vec<_> = u.unfold(&kb.terms, n).map(|b| render(&kb, b)).collect();
            if !bodies.is_empty() {
                bodies.sort();
                got.push(format!("{} -> {}", render(&kb, n), bodies.join("; ")));
            }
        }
        got.sort();
        let expected = [
            "A -> B; max(r, 2, C); or([D, E])",
            "B -> some(r, C)",
            "F -> and([A, D])",
            "G -> and([B, C])",
            "H -> all(r, not(C))",
            "S -> owl:Nothing",
            "not(F) -> or([not(A), not(D)])",
            "not(G) -> or([not(B), not(C)])",
        ];
        assert_eq!(got, expected);
        assert_eq!(ranges.len(), 1);
        assert_eq!(render(&kb, ranges[0].1), "Q");
    }
}

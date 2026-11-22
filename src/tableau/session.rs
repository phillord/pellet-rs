//! One satisfiability test (Pellet `ABox.isSatisfiable`, with the strategy choice of
//! `KnowledgeBase.chooseStrategy` reduced to the only strategy so far).

use crate::reasoner::Unsupported;
use crate::tableau::completion::strategy::Completion;
use crate::tableau::depset::DepSet;
use crate::tableau::graph::Graph;
use crate::tableau::label::Bucket;
use crate::tbox::unfolder::Unfolder;
use crate::terms::{TermId, Terms};

/// Is `concept`, in negation normal form, satisfiable with respect to the TBox?
///
/// Only the unfolding rule exists, so a clash-free graph is a model only if no node holds a
/// concept some other rule should expand; then the answer is `Unsupported` (an unavoidable
/// clash is conclusive regardless). The error goes away with the ALC rules (TASK-68).
pub fn is_satisfiable(
    terms: &Terms,
    unfolder: &Unfolder,
    concept: TermId,
) -> Result<bool, Unsupported> {
    let mut graph = Graph::new();
    let root = graph.add_fresh_individual(terms, None, DepSet::independent());
    graph.set_concept_root(root, true);
    let mut completion = Completion::new(graph, terms, unfolder);
    completion.add_type(root, concept, DepSet::independent());
    if !completion.complete() {
        return Ok(false);
    }
    let graph = completion.into_graph();
    let unexpanded = graph.node_ids().any(|n| {
        let node = graph.node(n);
        Bucket::ALL
            .iter()
            .any(|&b| b != Bucket::Atom && !node.label().bucket(b).is_empty())
    });
    if unexpanded {
        Err(Unsupported(
            "satisfiability of restrictions and disjunctions".into(),
        ))
    } else {
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tbox::Axiom;
    use crate::terms::ClassId;

    struct Fx {
        t: Terms,
        axioms: crate::tbox::Axioms,
    }

    impl Fx {
        fn new() -> Self {
            Fx {
                t: Terms::new(),
                axioms: Default::default(),
            }
        }
        fn c(&mut self, n: u32) -> TermId {
            self.t.class(ClassId(n))
        }
        fn sub(&mut self, a: TermId, b: TermId) {
            self.axioms.add(Axiom::SubClassOf { sub: a, sup: b });
        }
        fn sat(&mut self, c: TermId) -> Result<bool, Unsupported> {
            let (u, _) = Unfolder::from_axioms(&mut self.t, &self.axioms, None);
            let c = self.t.nnf(c);
            is_satisfiable(&self.t, &u, c)
        }
    }

    #[test]
    fn atoms_and_conjunctions_without_axioms() {
        let mut f = Fx::new();
        let (a, b) = (f.c(0), f.c(1));
        let not_a = f.t.not(a);
        let ab = f.t.and([a, b]);
        let a_not_a = f.t.and([a, not_a]);
        let (top, bottom) = (f.t.top(), f.t.bottom());
        assert_eq!(f.sat(a), Ok(true));
        assert_eq!(f.sat(ab), Ok(true));
        assert_eq!(f.sat(a_not_a), Ok(false));
        assert_eq!(f.sat(top), Ok(true));
        assert_eq!(f.sat(bottom), Ok(false));
        let not_ab = f.t.not(ab);
        assert!(f.sat(not_ab).is_err(), "not(A and B) is a disjunction");
    }

    #[test]
    fn unfolds_chains_and_depends_on_the_trigger() {
        let mut f = Fx::new();
        let (a, b, c, d) = (f.c(0), f.c(1), f.c(2), f.c(3));
        let not_c = f.t.not(c);
        f.sub(a, b);
        f.sub(b, not_c);
        let ac = f.t.and([a, c]);
        let ad = f.t.and([a, d]);
        assert_eq!(f.sat(a), Ok(true));
        assert_eq!(f.sat(ac), Ok(false));
        assert_eq!(f.sat(ad), Ok(true));
    }

    #[test]
    fn disjoint_classes_clash() {
        let mut f = Fx::new();
        let (a, b, c) = (f.c(0), f.c(1), f.c(2));
        f.axioms.add(Axiom::DisjointClasses(vec![a, b]));
        f.sub(c, a);
        let cb = f.t.and([c, b]);
        assert_eq!(f.sat(cb), Ok(false));
        // Disjointness of two names is cyclic (A in not B, B in not A), so the second
        // direction is a general axiom; absorption makes it a definition `B in not A`.
        assert_eq!(f.sat(c), Ok(true));
    }

    #[test]
    fn equivalence_unfolds_in_both_directions() {
        let mut f = Fx::new();
        let (a, b, c) = (f.c(0), f.c(1), f.c(2));
        let bc = f.t.and([b, c]);
        f.axioms.add(Axiom::EquivalentClasses(a, bc));
        let not_b = f.t.not(b);
        let a_not_b = f.t.and([a, not_b]);
        assert_eq!(f.sat(a_not_b), Ok(false));
        // not(A) unfolds to not(B) or not(C): a disjunction, which needs the next task.
        let not_a = f.t.not(a);
        let bc_not_a = f.t.and([b, c, not_a]);
        assert!(f.sat(bc_not_a).is_err());
    }

    #[test]
    fn general_axioms_reach_every_node() {
        // Top subClassOf not(A) makes A unsatisfiable.
        let mut f = Fx::new();
        let a = f.c(0);
        let not_a = f.t.not(a);
        let top = f.t.top();
        f.sub(top, not_a);
        assert_eq!(f.sat(a), Ok(false));
    }

    /// Cross-check against the EL classifier on EL ontologies, where it is the reference for
    /// which classes are unsatisfiable (it is itself checked against the gold standard by the
    /// conformance suite). The tableau may decline (`Err`) only when the TBox has a general axiom
    /// or an unfolding that is a disjunction (equivalences that absorb into one); otherwise it
    /// must decide, and agree.
    #[test]
    fn agrees_with_the_el_classifier() {
        use crate::api::classify;
        use crate::kb::load::load;
        use crate::test_support::parse_ofn;

        let mut seed = 12345u64;
        let mut next = move |n: u64| {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (seed >> 33) % n
        };
        let (mut decided, mut unsat) = (0, 0);
        for round in 0..600 {
            let disjoint = round % 2 == 1;
            let mut body = String::new();
            for _ in 0..8 {
                // Definitions refer to lower numbers only, so none is cyclic (and unfoldable).
                let a = 1 + next(7);
                let (b, c) = (next(a), next(a));
                match next(3) {
                    0 => body += &format!("SubClassOf(:C{a} :C{b})\n"),
                    1 => body += &format!("SubClassOf(:C{a} ObjectIntersectionOf(:C{b} :C{c}))\n"),
                    _ if disjoint => body += &format!("DisjointClasses(:C{a} :C{b})\n"),
                    _ => {
                        body +=
                            &format!("EquivalentClasses(:C{a} ObjectIntersectionOf(:C{b} :C{c}))\n")
                    }
                }
            }
            let ontology = parse_ofn(&body);
            let hierarchy = classify(&ontology).unwrap();
            let mut kb = load(&ontology).kb;
            let (unfolder, _) = Unfolder::from_axioms(&mut kb.terms, &kb.tbox, None);
            let classes: Vec<_> = kb.classes().map(|(id, iri)| (id, iri.clone())).collect();
            let disjunctive = unfolder.general_len() > 0
                || classes.iter().any(|&(id, _)| {
                    let name = kb.terms.class(id);
                    let not_name = kb.terms.not(name);
                    [name, not_name].into_iter().any(|t| {
                        unfolder
                            .unfold(&kb.terms, t)
                            .any(|b| matches!(kb.terms.get(b), crate::terms::Term::Or(_)))
                    })
                });
            for (id, iri) in classes {
                let term = kb.terms.class(id);
                let expected = !hierarchy.is_unsatisfiable(&iri);
                match kb.is_satisfiable(term) {
                    Ok(got) => {
                        assert_eq!(got, expected, "{iri:?} in\n{body}");
                        decided += 1;
                        unsat += usize::from(!got);
                    }
                    Err(_) => assert!(disjunctive, "{iri:?} undecided in\n{body}"),
                }
            }
        }
        assert!(
            decided > 500 && unsat > 20,
            "{decided} decided, {unsat} unsatisfiable"
        );
    }
}

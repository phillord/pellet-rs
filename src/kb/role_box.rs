//! The role box the tableau works with: the role axioms, with the domains the unfolding TBox
//! absorbed, the lazy ones (TASK-188) apart.

use crate::kb::rbox::{LazyDomain, RoleAxiom, RoleBox};
use crate::kb::{stats, KnowledgeBase, Origins, TOP_OBJECT_PROPERTY};
use crate::tableau::depset::DepSet;
use crate::tbox::unfolder::{Absorbed, Unfolder};
use horned_owl::model::ForIRI;

impl<A: ForIRI> KnowledgeBase<A> {
    /// The role box for the role axioms and what `unfolder`'s preparation `absorbed` into it.
    pub(super) fn role_box(&self, unfolder: &Unfolder, absorbed: &Absorbed) -> RoleBox {
        let mut role_axioms = self.built_in_role_axioms();
        // What names each role axiom: its ontology axiom, nothing for a built-in one, the
        // TBox axioms of an absorbed domain.
        let mut why = Origins::whys(&self.origins.rbox, self.rbox.len());
        why.resize(role_axioms.len(), DepSet::empty());
        // A domain `or(all(r, not X), Y)` (from `some(r, X) SubClassOf Y`) with a named `X`
        // is applied when `X` arrives at a neighbour (TASK-188), not to every node with an
        // `r` edge: GO has thousands of them. Not with inverse roles and number
        // restrictions together (double blocking): a node that gets the filler late can then
        // keep a branch from ending (random `gci` ontology 067 of seed 11).
        let (inverse, numbers) = self.blocking_flags();
        let inverse = inverse || role_axioms.iter().any(crate::expressivity::has_inverse);
        let numbers = numbers
            || role_axioms
                .iter()
                .any(|a| matches!(a, RoleAxiom::Functional(_)));
        let mut candidates = Vec::new();
        let mut candidates_why = Vec::new();
        for (&(role, class), domain_why) in absorbed.domains.iter().zip(&absorbed.domain_why) {
            // The filler must be a class whose membership is whatever its label says: not
            // one with an equivalence definition, which the unfolder reads off the
            // definition when the label has neither the class nor its negation.
            let lazy_domain = LazyDomain::of(&self.terms, role, class)
                .filter(|d| !(inverse && numbers) && unfolder.is_primitive(&self.terms, d.filler));
            if let Some(d) = lazy_domain {
                candidates.push(d);
                candidates_why.push(domain_why.clone());
            } else {
                role_axioms.add(RoleAxiom::Domain { role, class });
                why.push(domain_why.clone());
            }
        }
        // Too few: keep them as the disjunctions.
        let candidates_are_lazy = candidates.len() >= self.lazy_domains_min;
        let without_candidates =
            (candidates_are_lazy && !candidates.is_empty()).then(|| role_axioms.clone());
        for (d, domain_why) in candidates.iter().zip(candidates_why) {
            role_axioms.add(RoleAxiom::Domain {
                role: d.role,
                class: d.domain,
            });
            why.push(domain_why);
        }
        let mut roles = RoleBox::prepare(&role_axioms, self.role_count())
            .with_top(self.role_named(TOP_OBJECT_PROPERTY))
            .with_data_roles(&self.all_data_roles());
        if let Some(mut eager_axioms) = without_candidates {
            // A neighbour over a transitive role is no edge (nor one over a chain, or the
            // top role), so the filler does not arrive at an edge's end.
            let (lazy, eager): (Vec<_>, Vec<_>) = candidates
                .into_iter()
                .partition(|d| roles.neighbours_are_edges(d.role));
            for d in eager {
                eager_axioms.add(RoleAxiom::Domain {
                    role: d.role,
                    class: d.domain,
                });
            }
            if !lazy.is_empty() {
                let eager = RoleBox::prepare(&eager_axioms, self.role_count());
                roles = roles.with_lazy_domains(&eager, &lazy);
            }
        }
        if self.tracing() {
            roles = roles.with_tracing(&role_axioms, why);
        }
        if crate::prof::is_on() {
            let report = stats::Absorption {
                terms: &self.terms,
                unfolder,
                roles: &roles,
                domains: &absorbed.domains,
                blocks_lazy: inverse && numbers,
            }
            .report(
                |c| self.class_iri(c).as_ref().to_string(),
                |r| self.roles.keys[r.0 as usize].as_ref().to_string(),
            );
            eprint!("{report}");
        }
        roles
    }
}

//! The role box the tableau works with: the role axioms, with the domains the unfolding TBox
//! absorbed, and the lazy rules (TASK-188, TASK-276).

use crate::kb::lazy::{LazyAxiom, LazyRules};
use crate::kb::rbox::{RoleAxiom, RoleAxioms, RoleBox};
use crate::kb::{stats, KnowledgeBase, Origins, TOP_OBJECT_PROPERTY};
use crate::tableau::depset::DepSet;
use crate::tbox::unfolder::{Absorbed, Unfolder};
use crate::terms::{TermId, Terms};
use horned_owl::model::ForIRI;
use std::collections::HashSet;

impl<A: ForIRI> KnowledgeBase<A> {
    /// The role box for `role_axioms` and what `unfolder`'s preparation `absorbed` into it.
    /// `inverses_left_out`: the ontology has inverse axioms that `role_axioms` do not.
    pub(super) fn role_box(
        &mut self,
        mut role_axioms: RoleAxioms,
        inverses_left_out: bool,
        unfolder: &Unfolder,
        absorbed: &Absorbed,
    ) -> RoleBox {
        // What names each role axiom: its ontology axiom, nothing for a built-in one, the
        // TBox axioms of an absorbed domain.
        let mut why = Origins::whys(&self.origins.rbox, self.rbox.len());
        why.resize(role_axioms.len(), DepSet::empty());
        for (&(role, class), domain_why) in absorbed.domains.iter().zip(&absorbed.domain_why) {
            role_axioms.add(RoleAxiom::Domain { role, class });
            why.push(domain_why.clone());
        }
        // No lazy rules with inverse roles and number restrictions together (double
        // blocking): a node that gets the filler late can then keep a branch from ending
        // (random `gci` ontology 067 of seed 11). Nor when tracing, which then need not
        // name the axioms behind a marker.
        let (inverse, numbers) = self.blocking_flags();
        let inverse = inverse
            || inverses_left_out
            || role_axioms.iter().any(crate::expressivity::has_inverse);
        let numbers = numbers
            || role_axioms
                .iter()
                .any(|a| matches!(a, RoleAxiom::Functional(_)));
        let blocks_lazy = inverse && numbers;
        let mut roles = self.prepare_role_box(&role_axioms);
        if !blocks_lazy && !self.tracing() {
            roles = self.with_lazy_rules(roles, &role_axioms, unfolder, absorbed);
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
                blocks_lazy,
            }
            .report(
                |c| self.class_iri(c).as_ref().to_string(),
                |r| self.roles.keys[r.0 as usize].as_ref().to_string(),
            );
            eprint!("{report}");
        }
        roles
    }

    /// The role box of `role_axioms`, which know the top and data roles.
    pub(super) fn prepare_role_box(&self, role_axioms: &RoleAxioms) -> RoleBox {
        RoleBox::prepare(role_axioms, self.role_count())
            .with_top(self.role_named(TOP_OBJECT_PROPERTY))
            .with_data_roles(&self.all_data_roles())
    }

    /// `roles` (made from `role_axioms`) with the absorbed domains and the unfolded
    /// disjunctions that can wait for a class at a neighbour made lazy rules, if there are
    /// [`Self::lazy_domains_min`] of them: fewer are cheap, and the disjunction prunes a search
    /// earlier.
    fn with_lazy_rules(
        &mut self,
        roles: RoleBox,
        role_axioms: &RoleAxioms,
        unfolder: &Unfolder,
        absorbed: &Absorbed,
    ) -> RoleBox {
        // The classes waited for and waiting must be ones whose membership is whatever the
        // label says: not one with an equivalence definition, which the unfolder reads off
        // the definition when the label has neither the class nor its negation.
        let eligible = |terms: &Terms, r, x| {
            unfolder.is_primitive(terms, x) && roles.neighbours_follow_edges(r)
        };
        let mut axioms = Vec::new();
        let mut lazy_domains: HashSet<(_, TermId)> = HashSet::new();
        for &(role, class) in &absorbed.domains {
            // The guard must be over the domain's own role, whose neighbour makes it apply.
            let lazy = LazyAxiom::of(&mut self.terms, None, class, |terms, r, x| {
                r == role && eligible(terms, r, x)
            });
            if let Some(axiom) = lazy {
                lazy_domains.insert((role, class));
                axioms.push(axiom);
            }
        }
        let mut unfoldings: Vec<_> = unfolder.tu().unfoldings().collect();
        // Hash-map order would decide which terms get which ids.
        unfoldings.sort_unstable_by_key(|&(name, _)| name);
        for (name, unfolded) in unfoldings {
            if !unfolder.is_primitive(&self.terms, name) {
                continue;
            }
            for &t in unfolded {
                axioms.extend(LazyAxiom::of(&mut self.terms, Some(name), t, eligible));
            }
        }
        if axioms.is_empty() || axioms.len() < self.lazy_domains_min {
            return roles;
        }
        let mut eager_axioms = RoleAxioms::default();
        for axiom in role_axioms.iter() {
            match axiom {
                RoleAxiom::Domain { role, class } if lazy_domains.contains(&(*role, *class)) => {}
                _ => eager_axioms.add(axiom.clone()),
            }
        }
        let eager = RoleBox::prepare(&eager_axioms, self.role_count());
        let rules = LazyRules::new(&mut self.terms, &roles, &axioms);
        roles.with_lazy_rules(&eager, rules)
    }
}

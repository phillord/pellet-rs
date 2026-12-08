//! Inverse axioms that no constraint observes (TASK-301). The tableau then works on an ontology
//! without them, whose models do not unroll back and forth over the two roles. Not in Pellet.
//!
//! Only the role hierarchy and the models change: blocking, caching and the order of
//! classification are chosen as for an ontology with inverse roles.
//!
//! An axiom `p = q-` (`InverseObjectProperties(p q)`) adds pairs to `p` from `q`, and to `q` from
//! `p`. The roles it can add pairs to are the *grown* ones: `p`, `q` and everything above them.
//! More pairs cannot undo an existential, a minimum or a `Self` that is used positively; they can
//! break what reads a role *negatively*. So the axiom is left out when no grown role is
//!
//! - in an `ObjectAllValuesFrom` or maximum cardinality used positively, or an existential,
//!   minimum or `Self` used negatively (the left of a `SubClassOf`, a definition, a disjointness,
//!   a negation, a negative property assertion), in the TBox, a class assertion, a domain or a
//!   range;
//! - functional, inverse functional, irreflexive, asymmetric, transitive or part of a chain,
//!
//! and the ontology has no rules or keys. Three kinds of constraint on the grown roles are kept,
//! by saying them of `p`, `p-`, `q` and `q-` themselves: domains and ranges, disjointness, and a
//! universal that is all of (a conjunct of) the right of a `SubClassOf` (`A <= all(s, C)` becomes
//! also `A <= all(m, C)` for each of the four `m` that was below `s` only through the axiom).
//!
//! Why the answers are the same. Call the original ontology `O` and the one without the axioms
//! `O'`. Everything in `O'` follows from `O`, so what `O'` entails `O` does. Conversely take a
//! model `I` of `O'`, and give each role `t` the pairs `I` has for every role below `t` in `O`.
//! The result satisfies the role hierarchy of `O`, the inverse axioms included. A pair new to
//! `t` comes from a role below `p`, `p-`, `q` or `q-` in `O'`, which carries the domains, ranges,
//! disjointness and universals of `t`, so those hold of it. Individuals, classes and the other
//! roles are as in `I`, and no other axiom reads a grown role negatively. So it is a model of
//! `O`, in which whatever `I` satisfied that reads the grown roles only positively still holds.
//!
//! Satisfiability and subsumption of classes, consistency, instance tests and realisation are
//! therefore unchanged. A query that reads a grown role negatively (a class expression with a
//! universal over it, or `p(a, b)`, whose refutation is `a : all(p, not {b})`) is not covered:
//! [`KnowledgeBase::keep_inverses_for`] prepares the knowledge base again with every axiom
//! before it is answered. Property hierarchies come from the asserted axioms, and a tracing run
//! (which must name the axioms behind what it finds) leaves none out.

use std::collections::{BTreeSet, HashSet};

use horned_owl::model::ForIRI;

use super::rbox::{RoleAxiom, RoleAxioms, RoleBox};
use super::{KnowledgeBase, BOTTOM_OBJECT_PROPERTY};
use crate::kb::abox::Assertion;
use crate::tbox::Axiom;
use crate::terms::{RoleExpr, RoleId, Term, TermId, Terms};

/// The ontology without its unobserved inverse axioms.
pub(super) struct Rewrite {
    /// The role axioms, the inverse axioms left out and their constraints restated.
    pub(super) role_axioms: RoleAxioms,
    /// The subclass axioms `(sub, sup)` that restate universals.
    pub(super) universals: Vec<(TermId, TermId)>,
    /// The roles the left out axioms would add pairs to.
    pub(super) grown: BTreeSet<RoleId>,
}

/// The roles that class expressions read negatively.
#[derive(Default)]
struct Observed {
    roles: BTreeSet<RoleId>,
    seen: HashSet<(TermId, bool)>,
}

impl Observed {
    /// Add the roles `t` reads negatively where it stands positively (as the right of a
    /// `SubClassOf` or the type of an individual) or, with `positive` false, negatively.
    fn class(&mut self, terms: &Terms, t: TermId, positive: bool) {
        if !self.seen.insert((t, positive)) {
            return;
        }
        match terms.get(t) {
            Term::Not(c) => self.class(terms, *c, !positive),
            Term::And(members) | Term::Or(members) => {
                for &c in members.iter() {
                    self.class(terms, c, positive);
                }
            }
            Term::Some(r, c) => self.restriction(terms, *r, !positive, *c, positive),
            Term::Min(_, r, c) => self.restriction(terms, *r, !positive, *c, positive),
            Term::All(r, c) => self.restriction(terms, *r, positive, *c, positive),
            // A maximum shrinks as its filler grows.
            Term::Max(_, r, c) => self.restriction(terms, *r, positive, *c, !positive),
            Term::SelfRestriction(r) => {
                if !positive {
                    self.roles.insert(r.role());
                }
            }
            // Only derived by the tableau, never in an axiom or a query.
            Term::AllChain(chain, c) => {
                self.roles.extend(chain.iter().map(|r| r.role()));
                self.class(terms, *c, positive);
            }
            Term::NeighbourIn(r, _) => {
                self.roles.insert(r.role());
            }
            Term::Top
            | Term::Bottom
            | Term::Class(_)
            | Term::Nominal(_)
            | Term::Datatype(_)
            | Term::DataValue(_)
            | Term::RestrictedDatatype(..) => {}
        }
    }

    fn restriction(
        &mut self,
        terms: &Terms,
        r: RoleExpr,
        observes: bool,
        filler: TermId,
        filler_positive: bool,
    ) {
        if observes {
            self.roles.insert(r.role());
        }
        self.class(terms, filler, filler_positive);
    }
}

/// A universal `sub <= all(role, class)` that can be restated.
struct Universal {
    sub: TermId,
    role: RoleExpr,
    class: TermId,
}

impl<A: ForIRI> KnowledgeBase<A> {
    /// The ontology with its unobserved inverse axioms left out of `axioms` (the role axioms of
    /// [`Self::built_in_role_axioms`]), or `None` if there is none to leave out.
    pub(super) fn without_unobserved_inverses(&mut self, axioms: &RoleAxioms) -> Option<Rewrite> {
        if !self.rules.usable().is_empty() || !self.rules.data_keys().is_empty() {
            return None;
        }
        let candidates: Vec<(usize, RoleExpr, RoleExpr)> = axioms
            .iter()
            .enumerate()
            .filter_map(|(i, a)| match *a {
                RoleAxiom::EquivalentRoles(a, b)
                    if a.is_inverse() != b.is_inverse() && a.role() != b.role() =>
                {
                    Some((i, a, b))
                }
                _ => None,
            })
            .collect();
        if candidates.is_empty() {
            return None;
        }
        let full = self.prepare_role_box(axioms);
        let (observed, universals) = self.observed_roles(axioms);
        let bottom = self.role_named(BOTTOM_OBJECT_PROPERTY);

        let mut grown = BTreeSet::new();
        let mut left_out = BTreeSet::new();
        // `p`, `p-`, `q` and `q-` for each left out axiom.
        let mut members = BTreeSet::new();
        for (i, a, b) in candidates {
            let fixed = |r: RoleExpr| full.is_top(r) || full.is_data(r) || Some(r.role()) == bottom;
            if fixed(a) || fixed(b) {
                continue;
            }
            let family = [a, a.inverse(), b, b.inverse()];
            let above: Vec<RoleId> = family
                .iter()
                .flat_map(|&m| full.super_roles(m))
                .filter(|&&s| !full.is_top(s))
                .map(|s| s.role())
                .collect();
            if above.iter().any(|r| observed.contains(r)) {
                continue;
            }
            grown.extend(above);
            left_out.insert(i);
            members.extend(family);
        }
        if left_out.is_empty() {
            return None;
        }

        let mut role_axioms = RoleAxioms::default();
        for (i, a) in axioms.iter().enumerate() {
            role_axioms.add(if left_out.contains(&i) {
                RoleAxiom::Ignored
            } else {
                a.clone()
            });
        }
        let rest = self.prepare_role_box(&role_axioms);
        restate(&mut role_axioms, &full, &members);
        let mut restated = Vec::new();
        for u in universals.iter().filter(|u| grown.contains(&u.role.role())) {
            for &m in &members {
                if full.is_sub_role_of(m, u.role) && !rest.is_sub_role_of(m, u.role) {
                    restated.push((u.sub, self.terms.all(m, u.class)));
                }
            }
        }
        Some(Rewrite {
            role_axioms,
            universals: restated,
            grown,
        })
    }

    /// The roles some axiom reads negatively or constrains in a way that cannot be restated, and
    /// the universals that can be.
    fn observed_roles(&self, axioms: &RoleAxioms) -> (BTreeSet<RoleId>, Vec<Universal>) {
        let terms = &self.terms;
        let mut observed = Observed::default();
        let mut universals = Vec::new();
        for axiom in self.tbox.iter() {
            match axiom {
                Axiom::SubClassOf { sub, sup } => {
                    observed.class(terms, *sub, false);
                    let conjuncts = match terms.get(*sup) {
                        Term::And(members) => &members[..],
                        _ => std::slice::from_ref(sup),
                    };
                    for &c in conjuncts {
                        match *terms.get(c) {
                            Term::All(role, class) => {
                                observed.class(terms, class, true);
                                universals.push(Universal {
                                    sub: *sub,
                                    role,
                                    class,
                                });
                            }
                            _ => observed.class(terms, c, true),
                        }
                    }
                }
                Axiom::EquivalentClasses(a, b) => {
                    for c in [*a, *b] {
                        observed.class(terms, c, true);
                        observed.class(terms, c, false);
                    }
                }
                Axiom::DisjointClasses(classes) => {
                    for &c in classes {
                        observed.class(terms, c, false);
                    }
                }
            }
        }
        for assertion in self.abox.iter() {
            if let Assertion::Class { class, .. } = assertion {
                observed.class(terms, *class, true);
            }
        }
        for axiom in axioms.iter() {
            match axiom {
                RoleAxiom::Domain { class, .. } | RoleAxiom::Range { class, .. } => {
                    observed.class(terms, *class, true);
                }
                RoleAxiom::Functional(r)
                | RoleAxiom::Irreflexive(r)
                | RoleAxiom::Asymmetric(r)
                | RoleAxiom::Transitive(r) => {
                    observed.roles.insert(r.role());
                }
                RoleAxiom::SubRoleChain { chain, sup } => {
                    observed.roles.extend(chain.iter().map(|r| r.role()));
                    observed.roles.insert(sup.role());
                }
                RoleAxiom::SubRole { .. }
                | RoleAxiom::EquivalentRoles(..)
                | RoleAxiom::Reflexive(_)
                | RoleAxiom::Disjoint(..)
                | RoleAxiom::Ignored => {}
            }
        }
        (observed.roles, universals)
    }

    /// Before a query that holds each of `classes` of some node (`positive`) or denies it: if one
    /// reads negatively a role that an axiom left out would add pairs to, prepare the knowledge
    /// base again with every inverse axiom. The knowledge base must be prepared.
    pub(super) fn keep_inverses_for(&mut self, classes: &[(TermId, bool)]) {
        let Some(prepared) = self.prepared.as_ref() else {
            return;
        };
        if prepared.grown.is_empty() {
            return;
        }
        let mut observed = Observed::default();
        for &(c, positive) in classes {
            observed.class(&self.terms, c, positive);
        }
        if !observed.roles.is_disjoint(&prepared.grown) {
            self.drop_inverses = false;
            self.prepared = None;
            self.ensure_prepared();
        }
    }
}

/// Say of each of `members` itself the domains and disjointness `full` gives it.
fn restate(role_axioms: &mut RoleAxioms, full: &RoleBox, members: &BTreeSet<RoleExpr>) {
    for &m in members {
        for &class in full.domains(m) {
            // A domain of an inverse is a range.
            role_axioms.add(if m.is_inverse() {
                RoleAxiom::Range {
                    role: m.inverse(),
                    class,
                }
            } else {
                RoleAxiom::Domain { role: m, class }
            });
        }
        for &s in full.disjoint_roles(m) {
            // The inverses of a disjoint pair are disjoint too.
            role_axioms.add(if m.is_inverse() {
                RoleAxiom::Disjoint(m.inverse(), s.inverse())
            } else {
                RoleAxiom::Disjoint(m, s)
            });
        }
    }
}

#[cfg(test)]
mod tests;

//! Why the role box says what it says: the role axioms behind each derived fact (the role
//! half of Pellet's `USE_TRACING`; `RoleImpl.getExplainSubRoles`, `getExplainSuper`,
//! `getExplainFunctional`, `getExplainTransitive` and the like).
//!
//! Every `why_*` query returns a [`DepSet`] holding the ids of the axioms that derive the fact,
//! where an id is the position of the axiom in the [`RoleAxioms`] the box was prepared from.
//! The sets are found on demand from those axioms, by a search that does not look at the
//! closure tables, so nothing is stored per fact and a box that is not tracing
//! ([`RoleBox::with_tracing`] was not called) pays one `Option` test per query and returns the
//! empty set. A fact that holds without any axiom (a role below itself) has the empty set; so
//! does one that holds by a built-in axiom (`owl:topObjectProperty`), which is no part of the
//! ontology. A derivation that uses a domain the tableau absorbed from the TBox carries
//! [`DepSet::UNTRACED`], since the TBox has no ids yet.
//!
//! The set is one justification, not all of them: the first the search finds, with the shortest
//! sub-role path. The queries mirror [`RoleBox::prepare`] case for case, and the tests re-prepare
//! a box from the returned axioms alone and check the fact still holds.

use std::collections::VecDeque;

use super::{index, inverse_chain, RoleAxiom, RoleAxioms, RoleBox};
use crate::tableau::depset::DepSet;
use crate::terms::{RoleExpr, TermId};

/// The axioms a box was prepared from, with the search tables over them.
#[derive(Clone, Debug)]
pub(super) struct Trace {
    axioms: Vec<RoleAxiom>,
    /// Ids below this are the ontology's own axioms.
    asserted: usize,
    /// Ids from here on come from the TBox; those between are built in.
    built_in_end: usize,
    /// For each role expression, the expressions it is directly below, with the axiom saying so.
    up: Vec<Vec<(RoleExpr, u32)>>,
}

impl Trace {
    pub(super) fn new(
        axioms: &RoleAxioms,
        role_count: usize,
        asserted: usize,
        built_in_end: usize,
    ) -> Self {
        let mut up = vec![Vec::new(); 2 * role_count];
        let mut add = |sub: RoleExpr, sup: RoleExpr, id: u32| {
            if let Some(ups) = up.get_mut(index(sub)) {
                ups.push((sup, id));
            }
        };
        for (id, axiom) in axioms.iter().enumerate() {
            let id = id as u32;
            match axiom {
                RoleAxiom::SubRole { sub, sup } => {
                    add(*sub, *sup, id);
                    add(sub.inverse(), sup.inverse(), id);
                }
                RoleAxiom::EquivalentRoles(a, b) => {
                    for (s, p) in [(*a, *b), (*b, *a)] {
                        add(s, p, id);
                        add(s.inverse(), p.inverse(), id);
                    }
                }
                _ => {}
            }
        }
        Trace {
            axioms: axioms.iter().cloned().collect(),
            asserted,
            built_in_end,
            up,
        }
    }

    /// The set of axiom `id`: itself, nothing for a built-in one, the marker for the TBox's.
    fn axiom(&self, id: u32) -> DepSet {
        match id as usize {
            i if i < self.asserted => DepSet::axiom(id),
            i if i < self.built_in_end => DepSet::empty(),
            _ => DepSet::axiom(DepSet::UNTRACED),
        }
    }

    /// The axioms of a shortest chain of sub-role axioms from `sub` up to `sup`; `None` when
    /// `sub` is not below `sup`.
    fn sub_path(&self, sub: RoleExpr, sup: RoleExpr) -> Option<DepSet> {
        if sub == sup {
            return Some(DepSet::empty());
        }
        let n = self.up.len();
        // For each expression reached, where it was reached from and by which axiom.
        let mut from: Vec<Option<(usize, u32)>> = vec![None; n];
        let mut queue = VecDeque::from([index(sub)]);
        let mut seen = vec![false; n];
        seen[index(sub)] = true;
        while let Some(at) = queue.pop_front() {
            for &(next, id) in &self.up[at] {
                let to = index(next);
                if to >= n || std::mem::replace(&mut seen[to], true) {
                    continue;
                }
                from[to] = Some((at, id));
                if next == sup {
                    let mut ds = DepSet::empty();
                    let mut at = to;
                    while let Some((prev, id)) = from[at] {
                        ds = ds.union(&self.axiom(id));
                        at = prev;
                    }
                    return Some(ds);
                }
                queue.push_back(to);
            }
        }
        None
    }

    /// The first of `candidates` (a role expression and the axiom that asserts something of it)
    /// that `r` is below: that axiom and the way up to it.
    fn above(
        &self,
        r: RoleExpr,
        candidates: impl Iterator<Item = (RoleExpr, u32)>,
    ) -> Option<DepSet> {
        candidates
            .into_iter()
            .find_map(|(over, id)| Some(self.sub_path(r, over)?.union(&self.axiom(id))))
    }

    fn with_ids(&self) -> impl Iterator<Item = (u32, &RoleAxiom)> {
        self.axioms.iter().enumerate().map(|(id, a)| (id as u32, a))
    }
}

impl RoleBox {
    /// Make the box answer the `why_*` queries: `axioms` are those it was prepared from, the
    /// first `asserted` the ontology's own and those before `built_in_end` the built-in ones
    /// (see [`crate::kb::KnowledgeBase`]); later ones were absorbed from the TBox.
    pub fn with_tracing(
        mut self,
        axioms: &RoleAxioms,
        asserted: usize,
        built_in_end: usize,
    ) -> Self {
        self.trace = Some(Box::new(Trace::new(
            axioms,
            self.role_count(),
            asserted,
            built_in_end,
        )));
        self
    }

    /// Whether the `why_*` queries answer.
    pub fn is_tracing(&self) -> bool {
        self.trace.is_some()
    }

    /// Run `find` on the trace, or give the empty set when not tracing or `find` has nothing.
    fn why(&self, find: impl FnOnce(&Trace) -> Option<DepSet>) -> DepSet {
        self.trace.as_deref().and_then(find).unwrap_or_default()
    }

    /// The axioms that make `sub` a sub-role of `sup` ([`RoleBox::is_sub_role_of`]).
    pub fn why_sub(&self, sub: RoleExpr, sup: RoleExpr) -> DepSet {
        self.why(|t| t.sub_path(sub, sup))
    }

    /// The axioms that make `chain` one of [`RoleBox::sub_role_chains`] of `r`: the chain axiom
    /// (or the transitivity of the role it is `t o t` for) of a sub-role of `r`, and the way up.
    pub fn why_chain(&self, r: RoleExpr, chain: &[RoleExpr]) -> DepSet {
        self.why(|t| {
            let candidates = t.with_ids().flat_map(|(id, a)| {
                let mut found: Vec<(Vec<RoleExpr>, RoleExpr, u32)> = Vec::new();
                match a {
                    RoleAxiom::SubRoleChain { chain, sup } => {
                        found.push((chain.clone(), *sup, id));
                        found.push((inverse_chain(chain), sup.inverse(), id));
                    }
                    RoleAxiom::Transitive(s) => {
                        found.push((vec![*s, *s], *s, id));
                        found.push((vec![s.inverse(), s.inverse()], s.inverse(), id));
                    }
                    _ => {}
                }
                found
            });
            let mut candidates = candidates.filter(|(c, _, _)| c == chain);
            candidates.find_map(|(_, sup, id)| Some(t.sub_path(sup, r)?.union(&t.axiom(id))))
        })
    }

    /// The axioms that make `r` functional ([`RoleBox::is_functional`]).
    pub fn why_functional(&self, r: RoleExpr) -> DepSet {
        self.why(|t| {
            t.above(
                r,
                t.with_ids().filter_map(|(id, a)| match a {
                    RoleAxiom::Functional(f) => Some((*f, id)),
                    _ => None,
                }),
            )
        })
    }

    /// The axioms that make `r` irreflexive ([`RoleBox::is_irreflexive`]).
    pub fn why_irreflexive(&self, r: RoleExpr) -> DepSet {
        self.why(|t| {
            t.above(
                r,
                t.with_ids().filter_map(|(id, a)| match a {
                    RoleAxiom::Irreflexive(s) => Some((*s, id)),
                    _ => None,
                }),
            )
        })
    }

    /// The axioms that make `r` asymmetric ([`RoleBox::is_asymmetric`]); asymmetry of a role is
    /// that of its inverse.
    pub fn why_asymmetric(&self, r: RoleExpr) -> DepSet {
        self.why(|t| {
            t.above(
                r,
                t.with_ids().flat_map(|(id, a)| match a {
                    RoleAxiom::Asymmetric(s) => vec![(*s, id), (s.inverse(), id)],
                    _ => Vec::new(),
                }),
            )
        })
    }

    /// The axioms that make `r` reflexive ([`RoleBox::is_reflexive`] and
    /// [`RoleBox::entailed_reflexive_roles`]): asserted, for the role or its inverse; or a
    /// reflexive sub-role or a chain of reflexive roles below it, with the way up. Nothing for the
    /// top role, which is reflexive by the built-in axiom.
    pub fn why_reflexive(&self, r: RoleExpr) -> DepSet {
        self.why(|t| self.reflexive_justification(t, r, &mut Vec::new()))
    }

    /// One justification of `r` being entailed reflexive; `visiting` guards against cycles.
    fn reflexive_justification(
        &self,
        t: &Trace,
        r: RoleExpr,
        visiting: &mut Vec<RoleExpr>,
    ) -> Option<DepSet> {
        let asserted = t.with_ids().find_map(|(id, a)| match a {
            RoleAxiom::Reflexive(s) if *s == r || s.inverse() == r => Some(t.axiom(id)),
            _ => None,
        });
        if asserted.is_some() || visiting.contains(&r) || r.is_inverse() {
            return asserted;
        }
        visiting.push(r);
        let below_role = self
            .sub_roles(r)
            .iter()
            .copied()
            .filter(|&s| s != r)
            .find_map(|s| {
                Some(
                    self.reflexive_justification(t, s, visiting)?
                        .union(&t.sub_path(s, r)?),
                )
            });
        let found = below_role.or_else(|| {
            self.sub_role_chains(r).iter().find_map(|chain| {
                chain.iter().try_fold(self.why_chain(r, chain), |ds, &s| {
                    Some(ds.union(&self.reflexive_justification(t, s, visiting)?))
                })
            })
        });
        visiting.pop();
        found
    }

    /// The axioms that make `r` and `s` disjoint ([`RoleBox::disjoint_roles`]): a disjointness
    /// axiom, or its mirror on the inverses, whose two sides are above `r` and `s` either way
    /// round.
    pub fn why_disjoint(&self, r: RoleExpr, s: RoleExpr) -> DepSet {
        self.why(|t| {
            t.with_ids().find_map(|(id, a)| {
                let RoleAxiom::Disjoint(x, y) = a else {
                    return None;
                };
                [(*x, *y), (x.inverse(), y.inverse())]
                    .into_iter()
                    .flat_map(|(x, y)| [(x, y), (y, x)])
                    .find_map(|(x, y)| {
                        Some(
                            t.sub_path(r, x)?
                                .union(&t.sub_path(s, y)?)
                                .union(&t.axiom(id)),
                        )
                    })
            })
        })
    }

    /// The axioms that put `class` in [`RoleBox::domains`] of `r`: a domain axiom of a super-role
    /// (a range axiom of the inverse's) and the way up. For a range of `r` ask for the domain of
    /// its inverse.
    pub fn why_domain(&self, r: RoleExpr, class: TermId) -> DepSet {
        self.why(|t| {
            t.above(
                r,
                t.with_ids().filter_map(|(id, a)| match a {
                    RoleAxiom::Domain { role, class: c } if *c == class => Some((*role, id)),
                    RoleAxiom::Range { role, class: c } if *c == class => {
                        Some((role.inverse(), id))
                    }
                    _ => None,
                }),
            )
        })
    }
}

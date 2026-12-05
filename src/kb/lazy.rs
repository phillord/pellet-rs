//! Lazy rules (TASK-188, TASK-276): an axiom with `some(r, X)` on the left, for a named class
//! `X`, waits for an `r`-neighbour in `X` instead of being a disjunction `or(all(r, not X), rest)`
//! on every node it concerns.
//!
//! A rule says "a node in `B` with an `r`-neighbour in `X` is in `rest`". It comes from an
//! unfolding `B -> or(all(r, not X), rest)` of a primitive name `B`, or, with no `B`, from an
//! absorbed domain `or(all(r, not X), rest)` of `r`. "Has an `r`-neighbour in `X`" is a marker in
//! the node's label ([`Term::NeighbourIn`]), made as the EL completion rule for `some(r, X)` does:
//!
//! - a neighbour over a sub-role of `r` with `X` gives the marker for `r`;
//! - for a transitive `t` equal to or below `r`, a neighbour over a sub-role of `t` with the
//!   marker for `t` gives the marker for `r` (`t` itself has a marker for this).
//!
//! Only named classes with no equivalence definition are waited for (`X`) or waiting (`B`): they
//! hold at a node of a model exactly when they are in its label. So a complete clash-free graph in
//! which each marker has arrived and each rule with its condition has fired gives a model of the
//! disjunctions: an `r`-neighbour in the model is the end of an edge below `r` or of a path of
//! edges below a transitive sub-role (roles with other chains are left out, as are data roles and
//! ontologies with the top role). Blocking and the caches have to preserve that:
//! `Blocking::has_markers_of`, `rule::lazy::may_cross` and `lazy_clash`.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::kb::rbox::{guard, RoleBox};
use crate::terms::{RoleExpr, Term, TermId, Terms};

/// One axiom to be applied lazily: `when and some(role, filler) subClassOf then`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LazyAxiom {
    /// The primitive name the disjunction is unfolded from; `None` for a domain of `role`.
    pub when: Option<TermId>,
    pub role: RoleExpr,
    pub filler: TermId,
    pub then: TermId,
    /// The whole disjunction, which the rule replaces.
    pub disjunction: TermId,
}

impl LazyAxiom {
    /// `disjunction` as a lazy axiom: its first guard `all(r, not X)` for which `eligible(r, X)`
    /// holds, and the disjunction of the other operands. `None` if there is no such guard, or if
    /// what is left would act as it arrives ([`acts_on_arrival`]).
    pub fn of(
        terms: &mut Terms,
        when: Option<TermId>,
        disjunction: TermId,
        eligible: impl Fn(&Terms, RoleExpr, TermId) -> bool,
    ) -> Option<Self> {
        let Term::Or(operands) = terms.get(disjunction) else {
            return None;
        };
        let mut rest = operands.to_vec();
        let (at, (role, filler)) = rest.iter().enumerate().find_map(|(i, &o)| {
            guard(terms, o)
                .filter(|&(r, x)| eligible(terms, r, x))
                .map(|g| (i, g))
        })?;
        rest.remove(at);
        let then = terms.or(rest);
        if acts_on_arrival(terms, then) {
            return None;
        }
        Some(LazyAxiom {
            when,
            role,
            filler,
            then,
            disjunction,
        })
    }
}

/// Whether `t` changes the graph as soon as a node gets it, rather than when the node is
/// expanded: a universal or self restriction, which can merge nodes at once. A lazy rule fires
/// in the middle of other rules, which do not expect that from a class or marker they add.
fn acts_on_arrival(terms: &Terms, t: TermId) -> bool {
    match terms.get(t) {
        Term::All(..) | Term::AllChain(..) | Term::SelfRestriction(_) => true,
        Term::And(operands) => operands.iter().any(|&o| acts_on_arrival(terms, o)),
        _ => false,
    }
}

/// What a node in `when` gets once it has the marker.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Waiting {
    pub when: Option<TermId>,
    pub then: TermId,
    /// The disjunction replaced, which names the axioms of a domain ([`RoleBox::why_domain`]).
    pub disjunction: TermId,
}

/// The lazy rules of a prepared KB; none by default.
#[derive(Clone, Debug, Default)]
pub struct LazyRules {
    /// Per role expression: for a class or marker at a neighbour over that role, the markers the
    /// node gets.
    gives: HashMap<RoleExpr, HashMap<TermId, Vec<TermId>>>,
    /// Per marker, the rules waiting for it.
    waiting: HashMap<TermId, Vec<Waiting>>,
    /// The names some rule has as its condition.
    conditions: HashSet<TermId>,
    /// Per name, the disjunctions its unfolding leaves to the rules.
    replaced: HashMap<TermId, HashSet<TermId>>,
}

impl LazyRules {
    /// The rules for `axioms`, whose roles `roles` says can be waited on
    /// ([`RoleBox::neighbours_follow_edges`]). Interns the markers.
    pub fn new(terms: &mut Terms, roles: &RoleBox, axioms: &[LazyAxiom]) -> Self {
        let mut rules = LazyRules::default();
        // Per filler, the roles that need a marker, in the order met (it decides term ids).
        let mut fillers: Vec<(TermId, Vec<RoleExpr>)> = Vec::new();
        let mut filler_index: HashMap<TermId, usize> = HashMap::default();
        for axiom in axioms {
            let i = *filler_index.entry(axiom.filler).or_insert_with(|| {
                fillers.push((axiom.filler, Vec::new()));
                fillers.len() - 1
            });
            let marked = &mut fillers[i].1;
            for r in std::iter::once(axiom.role).chain(roles.transitive_sub_roles(axiom.role)) {
                if !marked.contains(&r) {
                    marked.push(r);
                }
            }
            let marker = terms.neighbour_in(axiom.role, axiom.filler);
            let entry = Waiting {
                when: axiom.when,
                then: axiom.then,
                disjunction: axiom.disjunction,
            };
            let waiting = rules.waiting.entry(marker).or_default();
            if !waiting.contains(&entry) {
                waiting.push(entry);
            }
            if let Some(when) = axiom.when {
                rules.conditions.insert(when);
                rules
                    .replaced
                    .entry(when)
                    .or_default()
                    .insert(axiom.disjunction);
            }
        }
        for (filler, marked) in fillers {
            for &r in &marked {
                let marker = terms.neighbour_in(r, filler);
                for &sub in roles.sub_roles(r) {
                    rules.give(sub, filler, marker);
                }
                for t in roles.transitive_sub_roles(r) {
                    let carried = terms.neighbour_in(t, filler);
                    for &sub in roles.sub_roles(t) {
                        rules.give(sub, carried, marker);
                    }
                }
            }
        }
        rules
    }

    fn give(&mut self, role: RoleExpr, from: TermId, marker: TermId) {
        let markers = self.gives.entry(role).or_default().entry(from).or_default();
        if !markers.contains(&marker) {
            markers.push(marker);
        }
    }

    /// Whether there are no rules.
    pub fn is_empty(&self) -> bool {
        self.waiting.is_empty()
    }

    /// Whether a node can get a marker from a neighbour it sees over `role`.
    pub fn watches(&self, role: RoleExpr) -> bool {
        self.gives.contains_key(&role)
    }

    /// The markers a node gets from `class` (a class or marker) at a neighbour over `role`.
    pub fn gives(&self, role: RoleExpr, class: TermId) -> &[TermId] {
        self.gives
            .get(&role)
            .and_then(|m| m.get(&class))
            .map_or(&[], Vec::as_slice)
    }

    /// The rules waiting for `marker`.
    pub fn waiting(&self, marker: TermId) -> &[Waiting] {
        self.waiting.get(&marker).map_or(&[], Vec::as_slice)
    }

    /// Whether some rule has `class` as its condition.
    pub fn is_condition(&self, class: TermId) -> bool {
        self.conditions.contains(&class)
    }

    /// The disjunctions in the unfolding of `name` that rules stand for.
    pub fn replaced(&self, name: TermId) -> Option<&HashSet<TermId>> {
        self.replaced.get(&name)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kb::rbox::{RoleAxiom, RoleAxioms};
    use crate::terms::{ClassId, RoleId};

    /// `A and some(r, X) subClassOf C` with `s <= t <= r` and `t` transitive: the markers for `r`
    /// and `t`, and how they travel.
    #[test]
    fn markers_travel_along_the_transitive_sub_roles() {
        let mut terms = Terms::new();
        let [a, c, x] = [0, 1, 2].map(|n| terms.class(ClassId(n)));
        let [r, t, s] = [0, 1, 2].map(|n| RoleExpr::Named(RoleId(n)));
        let mut axioms = RoleAxioms::default();
        axioms.add(RoleAxiom::SubRole { sub: t, sup: r });
        axioms.add(RoleAxiom::SubRole { sub: s, sup: t });
        axioms.add(RoleAxiom::Transitive(t));
        let roles = RoleBox::prepare(&axioms, 3);
        assert!(roles.neighbours_follow_edges(r));
        let not_x = terms.not(x);
        let all = terms.all(r, not_x);
        let or = terms.or([all, c]);
        let axiom = LazyAxiom::of(&mut terms, Some(a), or, |_, _, _| true).expect("guarded");
        assert_eq!((axiom.role, axiom.filler, axiom.then), (r, x, c));
        let rules = LazyRules::new(&mut terms, &roles, &[axiom]);
        let (in_r, in_t) = (terms.neighbour_in(r, x), terms.neighbour_in(t, x));
        // Over `s`, below both: `X` gives both markers, and the marker for `t` is carried.
        assert_eq!(rules.gives(s, x), [in_r, in_t]);
        assert_eq!(rules.gives(s, in_t), [in_r, in_t]);
        // Over `r` alone `X` gives the marker for `r`, which goes no further.
        assert_eq!(rules.gives(r, x), [in_r]);
        assert!(rules.gives(r, in_t).is_empty() && rules.gives(s, in_r).is_empty());
        assert!(!rules.watches(r.inverse()));
        assert_eq!(rules.waiting(in_r).len(), 1);
        assert!(rules.waiting(in_t).is_empty());
        assert!(rules.is_condition(a));
        assert!(rules.replaced(a).is_some_and(|d| d.contains(&or)));
    }

    /// A rule fires in the middle of other rules, so it may only give what waits to be looked at.
    #[test]
    fn what_acts_on_arrival_stays_a_disjunction() {
        let mut terms = Terms::new();
        let [c, x] = [0, 1].map(|n| terms.class(ClassId(n)));
        let r = RoleExpr::Named(RoleId(0));
        let not_x = terms.not(x);
        let guard = terms.all(r, not_x);
        let loops = terms.self_restriction(r);
        let all = terms.all(r, c);
        let both = terms.and([c, all]);
        for then in [loops, all, both] {
            let or = terms.or([guard, then]);
            assert_eq!(LazyAxiom::of(&mut terms, None, or, |_, _, _| true), None);
        }
        // Among further disjuncts it waits for the disjunction rule.
        let or = terms.or([guard, loops, c]);
        assert!(LazyAxiom::of(&mut terms, None, or, |_, _, _| true).is_some());
    }

    #[test]
    fn a_role_with_another_chain_cannot_be_waited_on() {
        let [r, s] = [0, 1].map(|n| RoleExpr::Named(RoleId(n)));
        let mut axioms = RoleAxioms::default();
        axioms.add(RoleAxiom::SubRoleChain {
            chain: vec![r, s],
            sup: r,
        });
        let roles = RoleBox::prepare(&axioms, 2);
        assert!(!roles.neighbours_follow_edges(r));
        assert!(roles.neighbours_follow_edges(s));
        // `s o s <= r` without `s` transitive is no transitivity either.
        let mut axioms = RoleAxioms::default();
        axioms.add(RoleAxiom::SubRole { sub: s, sup: r });
        axioms.add(RoleAxiom::SubRoleChain {
            chain: vec![s, s],
            sup: r,
        });
        assert!(!RoleBox::prepare(&axioms, 2).neighbours_follow_edges(r));
    }
}

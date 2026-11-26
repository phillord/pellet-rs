//! One domain and one range concept per role (Pellet `RoleRestrictionCache`).
//!
//! The asserted domains of a role are conjoined into a single term in
//! negation normal form and simplified (nested `and` flattened, `Top`
//! dropped, `Bottom` absorbing), so the classifier can treat a domain as one
//! super class of the edge source. Pellet reads the asserted domains of the
//! role itself; [`RoleBox::domains`] already includes those of its
//! super-roles. That is entailed, but Pellet's classifier misses it, so pellet-rs finds
//! subsumptions Pellet's EL classifier does not (TASK-156; Pellet's tableau and HermiT agree
//! with us).

use rustc_hash::FxHashMap as HashMap;

use crate::kb::rbox::RoleBox;
use crate::terms::{RoleExpr, RoleId, TermId, Terms};

#[derive(Clone, Debug, Default)]
pub struct RoleRestrictionCache {
    domains: HashMap<RoleExpr, TermId>,
    ranges: HashMap<RoleExpr, TermId>,
}

impl RoleRestrictionCache {
    /// Collect domains and ranges of the named roles of `roles`. Roles with
    /// none have no entry.
    pub fn new(terms: &mut Terms, roles: &RoleBox) -> Self {
        let mut cache = Self::default();
        for id in 0..roles.role_count() as u32 {
            let r = RoleExpr::Named(RoleId(id));
            if let Some(d) = Self::conjoin(terms, roles.domains(r)) {
                cache.domains.insert(r, d);
            }
            // The range of a data property is a data range, which has no members to classify.
            if let Some(d) = Self::conjoin(terms, roles.ranges(r)).filter(|_| !roles.is_data(r)) {
                cache.ranges.insert(r, d);
            }
        }
        cache
    }

    fn conjoin(terms: &mut Terms, asserted: &[TermId]) -> Option<TermId> {
        if asserted.is_empty() {
            return None;
        }
        let all = terms.and(asserted.iter().copied());
        Some(terms.nnf(all))
    }

    pub fn domain(&self, r: RoleExpr) -> Option<TermId> {
        self.domains.get(&r).copied()
    }

    pub fn range(&self, r: RoleExpr) -> Option<TermId> {
        self.ranges.get(&r).copied()
    }

    /// Roles with a domain, with that domain, in no particular order.
    pub fn domains(&self) -> impl Iterator<Item = (RoleExpr, TermId)> + '_ {
        self.domains.iter().map(|(&r, &t)| (r, t))
    }

    /// Roles with a range, with that range, in no particular order.
    pub fn ranges(&self) -> impl Iterator<Item = (RoleExpr, TermId)> + '_ {
        self.ranges.iter().map(|(&r, &t)| (r, t))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kb::rbox::{RoleAxiom, RoleAxioms};
    use crate::terms::ClassId;

    fn n(i: u32) -> RoleExpr {
        RoleExpr::Named(RoleId(i))
    }

    fn build(terms: &mut Terms, count: usize, axs: Vec<RoleAxiom>) -> RoleRestrictionCache {
        let mut a = RoleAxioms::default();
        for x in axs {
            a.add(x);
        }
        RoleRestrictionCache::new(terms, &RoleBox::prepare(&a, count))
    }

    fn domain(role: RoleExpr, class: TermId) -> RoleAxiom {
        RoleAxiom::Domain { role, class }
    }

    fn range(role: RoleExpr, class: TermId) -> RoleAxiom {
        RoleAxiom::Range { role, class }
    }

    #[test]
    fn single_restriction_is_kept_as_is() {
        let mut t = Terms::new();
        let (a, b) = (t.class(ClassId(0)), t.class(ClassId(1)));
        let c = build(&mut t, 2, vec![domain(n(0), a), range(n(0), b)]);
        assert_eq!(c.domain(n(0)), Some(a));
        assert_eq!(c.range(n(0)), Some(b));
        assert_eq!(c.domain(n(1)), None);
        assert_eq!(c.range(n(1)), None);
        assert_eq!(c.domains().collect::<Vec<_>>(), [(n(0), a)]);
        assert_eq!(c.ranges().collect::<Vec<_>>(), [(n(0), b)]);
    }

    #[test]
    fn several_restrictions_become_one_flat_conjunction() {
        let mut t = Terms::new();
        let (a, b, d) = (
            t.class(ClassId(0)),
            t.class(ClassId(1)),
            t.class(ClassId(2)),
        );
        let bd = t.and([b, d]);
        let c = build(&mut t, 1, vec![domain(n(0), a), domain(n(0), bd)]);
        let expect = t.and([a, b, d]);
        assert_eq!(c.domain(n(0)), Some(expect));
    }

    #[test]
    fn restrictions_are_simplified() {
        let mut t = Terms::new();
        let a = t.class(ClassId(0));
        let (top, bot) = (t.top(), t.bottom());
        let c = build(
            &mut t,
            3,
            vec![
                domain(n(0), top),
                domain(n(0), a),
                range(n(1), a),
                range(n(1), bot),
                domain(n(2), top),
            ],
        );
        assert_eq!(c.domain(n(0)), Some(a));
        assert_eq!(c.range(n(1)), Some(bot));
        assert_eq!(c.domain(n(2)), Some(top));
    }

    #[test]
    fn restrictions_are_in_negation_normal_form() {
        let mut t = Terms::new();
        let a = t.class(ClassId(0));
        let na = t.not(a);
        let nna = t.not(na);
        let nn = t.some(n(0), nna);
        let c = build(&mut t, 1, vec![domain(n(0), nn)]);
        let expect = t.some(n(0), a);
        assert_eq!(c.domain(n(0)), Some(expect));
    }

    #[test]
    fn domains_flow_to_sub_roles_and_ranges_are_separate() {
        let mut t = Terms::new();
        let (a, b) = (t.class(ClassId(0)), t.class(ClassId(1)));
        let sub = RoleAxiom::SubRole {
            sub: n(0),
            sup: n(1),
        };
        let c = build(&mut t, 2, vec![sub, domain(n(1), a), range(n(1), b)]);
        assert_eq!(c.domain(n(0)), Some(a));
        assert_eq!(c.range(n(0)), Some(b));
        assert_eq!(c.domains().count(), 2);
    }
}

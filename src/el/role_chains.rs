//! Role chains reduced to binary inclusions (Pellet `RoleChainCache`).
//!
//! A chain `r1 o r2 o ... o rn <= s` is split into steps `r1 o r2 <= x1`,
//! `x1 o r3 <= x2`, ..., `x(n-2) o rn <= s`, where the `x` are fresh
//! anonymous roles. Each step is stored for every pair of sub-roles of its
//! two sides, so a lookup by the roles actually found on edges gives all the
//! roles that their composition entails.
//!
//! Pellet names anonymous roles `anonRoleN` and detects them by prefix; here
//! they are [`RoleId`]s numbered from the box's role count upwards.

use rustc_hash::FxHashMap as HashMap;
use std::collections::BTreeSet;

use crate::kb::rbox::RoleBox;
use crate::terms::{RoleExpr, RoleId};

#[derive(Clone, Debug)]
pub struct RoleChainCache {
    /// First id handed out to anonymous roles.
    first_anon: u32,
    anon_count: u32,
    /// The anonymous role standing for each chain prefix `r1 o r2`, so chains with the same
    /// prefix share it.
    prefixes: HashMap<(RoleExpr, RoleExpr), RoleExpr>,
    inclusions: HashMap<(RoleExpr, RoleExpr), BTreeSet<RoleExpr>>,
}

impl RoleChainCache {
    pub fn new(roles: &RoleBox) -> Self {
        let first_anon = u32::try_from(roles.role_count()).expect("more than u32::MAX roles");
        let mut cache = RoleChainCache {
            first_anon,
            anon_count: 0,
            prefixes: HashMap::default(),
            inclusions: HashMap::default(),
        };
        for id in 0..first_anon {
            for sup in [RoleExpr::Named(RoleId(id)), RoleExpr::Inverse(RoleId(id))] {
                for chain in roles.sub_role_chains(sup) {
                    cache.add_chain(roles, chain, sup);
                }
            }
        }
        cache
    }

    /// Whether `r` was invented by this cache rather than named in the box.
    pub fn is_anon(&self, r: RoleExpr) -> bool {
        r.role().0 >= self.first_anon
    }

    /// Number of anonymous roles invented.
    pub fn anon_count(&self) -> usize {
        self.anon_count as usize
    }

    /// Every role entailed by `r1 o r2`, sorted. Includes anonymous roles.
    pub fn super_roles(&self, r1: RoleExpr, r2: RoleExpr) -> impl Iterator<Item = RoleExpr> + '_ {
        self.inclusions
            .get(&(r1, r2))
            .into_iter()
            .flatten()
            .copied()
    }

    fn add_chain(&mut self, roles: &RoleBox, chain: &[RoleExpr], sup: RoleExpr) {
        let Some((&last, init)) = chain.split_last() else {
            return;
        };
        let Some((&first, middle)) = init.split_first() else {
            return;
        };
        // Fold the chain left to right: `acc` stands for the prefix so far.
        let mut acc = first;
        for &next in middle {
            let step = self.super_role_for(acc, next);
            self.add(roles, acc, next, step);
            acc = step;
        }
        self.add(roles, acc, last, sup);
    }

    /// A role standing for exactly `r1 o r2`: an anonymous one, shared by every chain with this
    /// prefix.
    ///
    /// Pellet (`createSuperRoleFor`) reuses any role already entailed by `r1 o r2` instead. That
    /// is unsound: with `a o b <= c` and `a o b o d <= e` any `c` edge composed with `d` gives
    /// `e`, although only an `a o b` path does (TASK-257).
    fn super_role_for(&mut self, r1: RoleExpr, r2: RoleExpr) -> RoleExpr {
        if let Some(&r) = self.prefixes.get(&(r1, r2)) {
            return r;
        }
        let id = self.first_anon + self.anon_count;
        self.anon_count += 1;
        let r = RoleExpr::Named(RoleId(id));
        self.prefixes.insert((r1, r2), r);
        r
    }

    /// Record `sub1 o sub2 <= sup` for all sub-roles of `r1` and `r2`.
    /// Anonymous roles have no hierarchy of their own.
    fn add(&mut self, roles: &RoleBox, r1: RoleExpr, r2: RoleExpr, sup: RoleExpr) {
        let subs1 = self.sub_roles(roles, r1);
        let subs2 = self.sub_roles(roles, r2);
        for &s1 in &subs1 {
            for &s2 in &subs2 {
                self.inclusions.entry((s1, s2)).or_default().insert(sup);
            }
        }
    }

    fn sub_roles(&self, roles: &RoleBox, r: RoleExpr) -> Vec<RoleExpr> {
        if self.is_anon(r) {
            vec![r]
        } else {
            roles.sub_roles(r).to_vec()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kb::rbox::{RoleAxiom, RoleAxioms};

    fn n(i: u32) -> RoleExpr {
        RoleExpr::Named(RoleId(i))
    }

    fn cache(count: usize, axs: Vec<RoleAxiom>) -> RoleChainCache {
        let mut a = RoleAxioms::default();
        for x in axs {
            a.add(x);
        }
        RoleChainCache::new(&RoleBox::prepare(&a, count))
    }

    fn chain(chain: Vec<RoleExpr>, sup: RoleExpr) -> RoleAxiom {
        RoleAxiom::SubRoleChain { chain, sup }
    }

    fn supers(c: &RoleChainCache, a: RoleExpr, b: RoleExpr) -> Vec<RoleExpr> {
        c.super_roles(a, b).collect()
    }

    #[test]
    fn binary_chain_is_stored_directly() {
        let c = cache(3, vec![chain(vec![n(0), n(1)], n(2))]);
        assert_eq!(supers(&c, n(0), n(1)), [n(2)]);
        assert!(supers(&c, n(1), n(0)).is_empty());
        assert_eq!(c.anon_count(), 0);
    }

    #[test]
    fn longer_chain_goes_through_anonymous_roles() {
        let c = cache(5, vec![chain(vec![n(0), n(1), n(2), n(3)], n(4))]);
        // Two steps for the chain and two more for its inverse chain.
        assert_eq!(c.anon_count(), 4);
        let (x0, x1) = (n(5), n(6));
        assert!(c.is_anon(x0) && c.is_anon(x1) && !c.is_anon(n(4)));
        assert_eq!(supers(&c, n(0), n(1)), [x0]);
        assert_eq!(supers(&c, x0, n(2)), [x1]);
        assert_eq!(supers(&c, x1, n(3)), [n(4)]);
    }

    #[test]
    fn sub_roles_of_both_sides_are_covered() {
        // a o b <= c, with a2 <= a and b2 <= b.
        let sub = |sub, sup| RoleAxiom::SubRole { sub, sup };
        let c = cache(
            5,
            vec![
                chain(vec![n(0), n(1)], n(4)),
                sub(n(2), n(0)),
                sub(n(3), n(1)),
            ],
        );
        for (x, y) in [(0, 1), (2, 1), (0, 3), (2, 3)] {
            assert_eq!(supers(&c, n(x), n(y)), [n(4)], "({x}, {y})");
        }
    }

    #[test]
    fn transitive_role_composes_with_itself() {
        let c = cache(
            2,
            vec![RoleAxiom::Transitive(n(0)), RoleAxiom::Transitive(n(1))],
        );
        assert_eq!(supers(&c, n(0), n(0)), [n(0)]);
        assert_eq!(supers(&c, n(1), n(1)), [n(1)]);
        assert!(supers(&c, n(0), n(1)).is_empty());
        assert_eq!(c.anon_count(), 0);
    }

    #[test]
    fn shared_prefix_shares_an_anonymous_role() {
        // a o b <= c and a o b o d <= e: the second chain gets its own stand-in for a o b.
        let c = cache(
            5,
            vec![
                chain(vec![n(0), n(1)], n(2)),
                chain(vec![n(0), n(1), n(3)], n(4)),
            ],
        );
        // One for a o b, one for the inverse chain d- o b- o a-.
        assert_eq!(c.anon_count(), 2);
        let x = n(5);
        assert_eq!(supers(&c, n(0), n(1)), [n(2), x]);
        assert_eq!(supers(&c, x, n(3)), [n(4)]);
        assert!(supers(&c, n(2), n(3)).is_empty());
    }

    #[test]
    fn prefix_stand_in_does_not_overgeneralise() {
        // a o b <= c, a o b o d <= e, c2 <= c: c2 o d <= e is not entailed (Pellet derives it).
        let c = cache(
            6,
            vec![
                chain(vec![n(0), n(1)], n(2)),
                chain(vec![n(0), n(1), n(3)], n(4)),
                RoleAxiom::SubRole {
                    sub: n(5),
                    sup: n(2),
                },
            ],
        );
        assert!(supers(&c, n(5), n(3)).is_empty());
        assert!(supers(&c, n(2), n(3)).is_empty());
    }

    #[test]
    fn chains_with_different_tails_keep_their_own_prefix_roles() {
        // a o b o d <= e and a o b o f <= g share the stand-in for a o b.
        let c = cache(
            7,
            vec![
                chain(vec![n(0), n(1), n(2)], n(3)),
                chain(vec![n(0), n(1), n(4)], n(5)),
            ],
        );
        let x = supers(&c, n(0), n(1))[0];
        assert!(c.is_anon(x));
        assert_eq!(supers(&c, x, n(2)), [n(3)]);
        assert_eq!(supers(&c, x, n(4)), [n(5)]);
    }

    #[test]
    fn inverse_chains_are_mirrored() {
        let c = cache(3, vec![chain(vec![n(0), n(1)], n(2))]);
        assert_eq!(supers(&c, n(1).inverse(), n(0).inverse()), [n(2).inverse()]);
    }

    #[test]
    fn no_chains_no_entries() {
        let c = cache(2, vec![]);
        assert!(supers(&c, n(0), n(1)).is_empty());
        assert!(!c.is_anon(n(1)));
    }
}

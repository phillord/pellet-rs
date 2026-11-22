//! Dependency sets (Pellet `DependencySet`).
//!
//! A [`DepSet`] is the set of branch numbers a fact depends on. It is an immutable value: every
//! operation returns a new set, and cloning is cheap (a reference count). Pellet's version is
//! mutable and aliased, which made `ds.remove(branch)` on a shared set a hazard; here
//! [`DepSet::without`] builds a new set.
//!
//! Branch numbers are 1-based. Branch 0 is the marker of a fact that depends on no branch (an
//! asserted fact), so `{0}` ([`DepSet::independent`]) and `{}` ([`DepSet::empty`]) both mean
//! "independent", and [`DepSet::max`] returns 0 for both. A clash whose `max` is 0 cannot be
//! escaped by backtracking.
//!
//! Pellet also stamps each set with the branch counter at the time the fact was added and
//! explains facts with axioms. Neither is kept: the undo trail replaces the stamp (see
//! `docs/architecture.md`, section 12) and explanations belong to a later phase.

use std::sync::Arc;

/// An immutable set of branch numbers, stored as a sorted slice.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct DepSet(Option<Arc<[u32]>>);

impl DepSet {
    /// The empty set (Pellet `DependencySet.EMPTY`).
    pub fn empty() -> Self {
        DepSet(None)
    }

    /// The set `{0}` (Pellet `DependencySet.INDEPENDENT`).
    pub fn independent() -> Self {
        Self::singleton(0)
    }

    /// The set `{branch}`.
    pub fn singleton(branch: u32) -> Self {
        DepSet(Some(Arc::from([branch])))
    }

    /// The branch numbers in increasing order.
    pub fn as_slice(&self) -> &[u32] {
        self.0.as_deref().unwrap_or(&[])
    }

    /// Number of branch numbers.
    pub fn len(&self) -> usize {
        self.as_slice().len()
    }

    /// True for the set with no members at all (not even 0).
    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    /// Whether `branch` is a member.
    pub fn contains(&self, branch: u32) -> bool {
        self.as_slice().binary_search(&branch).is_ok()
    }

    /// The latest branch depended on; 0 when there is none.
    pub fn max(&self) -> u32 {
        self.as_slice().last().copied().unwrap_or(0)
    }

    /// True when the fact depends on no branch (Pellet `isIndependent`: `max() <= 0`).
    pub fn is_independent(&self) -> bool {
        self.max() == 0
    }

    /// The union of two sets.
    pub fn union(&self, other: &DepSet) -> DepSet {
        if other.is_empty()
            || self
                .0
                .as_ref()
                .zip(other.0.as_ref())
                .is_some_and(|(a, b)| Arc::ptr_eq(a, b))
        {
            return self.clone();
        }
        if self.is_empty() {
            return other.clone();
        }
        let (a, b) = (self.as_slice(), other.as_slice());
        let mut out = Vec::with_capacity(a.len() + b.len());
        let (mut i, mut j) = (0, 0);
        while i < a.len() && j < b.len() {
            match a[i].cmp(&b[j]) {
                std::cmp::Ordering::Less => {
                    out.push(a[i]);
                    i += 1;
                }
                std::cmp::Ordering::Greater => {
                    out.push(b[j]);
                    j += 1;
                }
                std::cmp::Ordering::Equal => {
                    out.push(a[i]);
                    i += 1;
                    j += 1;
                }
            }
        }
        out.extend_from_slice(&a[i..]);
        out.extend_from_slice(&b[j..]);
        if out.len() == a.len() {
            return self.clone();
        }
        DepSet(Some(out.into()))
    }

    /// This set with `branch` added.
    pub fn with(&self, branch: u32) -> DepSet {
        if self.contains(branch) {
            return self.clone();
        }
        self.union(&Self::singleton(branch))
    }

    /// This set with `branch` removed (an empty result is the empty set).
    pub fn without(&self, branch: u32) -> DepSet {
        if !self.contains(branch) {
            return self.clone();
        }
        let rest: Vec<u32> = self
            .as_slice()
            .iter()
            .copied()
            .filter(|&b| b != branch)
            .collect();
        if rest.is_empty() {
            DepSet::empty()
        } else {
            DepSet(Some(rest.into()))
        }
    }
}

impl FromIterator<u32> for DepSet {
    fn from_iter<I: IntoIterator<Item = u32>>(iter: I) -> Self {
        let mut v: Vec<u32> = iter.into_iter().collect();
        v.sort_unstable();
        v.dedup();
        if v.is_empty() {
            DepSet::empty()
        } else {
            DepSet(Some(v.into()))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ds(v: &[u32]) -> DepSet {
        v.iter().copied().collect()
    }

    #[test]
    fn empty_and_independent_both_have_max_zero() {
        assert!(DepSet::empty().is_independent());
        assert!(DepSet::independent().is_independent());
        assert_eq!(DepSet::empty().max(), 0);
        assert_ne!(DepSet::empty(), DepSet::independent());
        assert!(DepSet::independent().contains(0));
        assert!(!DepSet::empty().contains(0));
        assert!(!ds(&[3]).is_independent());
    }

    #[test]
    fn union_merges_sorted_and_deduplicates() {
        let u = ds(&[1, 4, 9]).union(&ds(&[2, 4, 10]));
        assert_eq!(u.as_slice(), &[1, 2, 4, 9, 10]);
        assert_eq!(u.max(), 10);
        assert_eq!(ds(&[1]).union(&DepSet::empty()), ds(&[1]));
        assert_eq!(DepSet::empty().union(&ds(&[1])), ds(&[1]));
        assert_eq!(ds(&[1, 2]).union(&ds(&[2])), ds(&[1, 2]));
    }

    #[test]
    fn union_is_commutative_and_idempotent() {
        let (a, b) = (ds(&[1, 5]), ds(&[0, 5, 7]));
        assert_eq!(a.union(&b), b.union(&a));
        assert_eq!(a.union(&a), a);
    }

    #[test]
    fn with_and_without_do_not_change_the_original() {
        let a = ds(&[2, 5]);
        let b = a.with(3);
        assert_eq!(a.as_slice(), &[2, 5]);
        assert_eq!(b.as_slice(), &[2, 3, 5]);
        let c = b.without(5);
        assert_eq!(c.max(), 3);
        assert_eq!(b.max(), 5);
        assert!(ds(&[4]).without(4).is_empty());
        assert_eq!(a.without(9), a);
    }

    #[test]
    fn more_than_64_branches_are_supported() {
        let big: DepSet = (1..=200).collect();
        assert_eq!(big.len(), 200);
        assert_eq!(big.max(), 200);
        assert!(big.contains(150));
        assert_eq!(big.without(200).max(), 199);
    }
}

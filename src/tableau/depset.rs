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
//! A set may also carry axiom ids, which is Pellet's explanation set (`USE_TRACING`): the axioms
//! the fact depends on. They are stored in the same sorted slice as the branch numbers, with the
//! top bit set (see [`DepSet::axiom`]), so a set with none costs what it always did and every
//! branch query ([`DepSet::max`], [`DepSet::as_slice`], [`DepSet::len`]) ignores them. Backtracking
//! never removes an axiom ([`DepSet::without`] takes a branch number). An id is the position of an
//! ontology component in [`crate::kb::load::source_order`] (see `Options::tracing` and
//! `docs/architecture.md`, section 18); [`DepSet::UNTRACED`] stands for an axiom with no origin.
//!
//! Pellet also stamps each set with the branch counter at the time the fact was added. That is
//! not kept: the undo trail replaces the stamp (see `docs/architecture.md`, section 12).

use rustc_hash::FxHashMap;
use std::collections::hash_map::Entry;
use std::sync::Arc;

/// Marks an axiom id in the slice; branch numbers stay below it.
const AXIOM: u32 = 1 << 31;

/// An immutable set of branch numbers and axiom ids, stored as a sorted slice.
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

    /// The set of one axiom: the id `id` of an ontology axiom (at most [`DepSet::UNTRACED`]).
    pub fn axiom(id: u32) -> Self {
        debug_assert!(id <= Self::UNTRACED, "axiom id out of range");
        Self::singleton(AXIOM | id)
    }

    /// The id for a derivation that depends on an axiom the tracing does not name (one the
    /// tableau absorbed from the TBox): the set is not a complete justification.
    pub const UNTRACED: u32 = AXIOM - 1;

    fn all(&self) -> &[u32] {
        self.0.as_deref().unwrap_or(&[])
    }

    /// Where the axiom ids start in [`DepSet::all`].
    fn axioms_start(&self) -> usize {
        let all = self.all();
        if all.last().is_none_or(|&last| last & AXIOM == 0) {
            all.len()
        } else {
            all.partition_point(|&x| x & AXIOM == 0)
        }
    }

    /// The branch numbers in increasing order.
    pub fn as_slice(&self) -> &[u32] {
        &self.all()[..self.axioms_start()]
    }

    /// The axiom ids in increasing order.
    pub fn axioms(&self) -> impl Iterator<Item = u32> + '_ {
        self.all()[self.axioms_start()..]
            .iter()
            .map(|&x| x & !AXIOM)
    }

    /// Whether the set names an axiom.
    pub fn has_axioms(&self) -> bool {
        self.axioms_start() < self.all().len()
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
        let (a, b) = (self.all(), other.all());
        // Merge into a stack buffer when it fits, so the result is the only allocation (a `Vec`
        // turned into an `Arc<[u32]>` allocates twice; TASK-218).
        const STACK: usize = 32;
        let mut buf = [0u32; STACK];
        let mut heap = Vec::new();
        let out: &mut [u32] = if a.len() + b.len() <= STACK {
            &mut buf
        } else {
            heap.resize(a.len() + b.len(), 0);
            &mut heap
        };
        let (mut i, mut j, mut n) = (0, 0, 0);
        while i < a.len() && j < b.len() {
            match a[i].cmp(&b[j]) {
                std::cmp::Ordering::Less => {
                    out[n] = a[i];
                    i += 1;
                }
                std::cmp::Ordering::Greater => {
                    out[n] = b[j];
                    j += 1;
                }
                std::cmp::Ordering::Equal => {
                    out[n] = a[i];
                    i += 1;
                    j += 1;
                }
            }
            n += 1;
        }
        for &x in a[i..].iter().chain(&b[j..]) {
            out[n] = x;
            n += 1;
        }
        if n == a.len() {
            return self.clone();
        }
        DepSet(Some(Arc::from(&out[..n])))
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
            .all()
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

/// The union of many sets of which most are one another's clones, as those of the differences
/// among the successors of a minimum are: a clone of a set already added costs a look-up.
#[derive(Debug, Default)]
pub struct DepSetUnion {
    union: DepSet,
    /// The sets added, by address; each is held so that its address stays its own.
    added: FxHashMap<*const u32, DepSet>,
    last: Option<*const u32>,
}

impl DepSetUnion {
    pub fn add(&mut self, ds: &DepSet) {
        let Some(shared) = &ds.0 else {
            return;
        };
        let address = shared.as_ptr();
        if self.last.replace(address) == Some(address) {
            return;
        }
        if let Entry::Vacant(entry) = self.added.entry(address) {
            entry.insert(ds.clone());
            self.union = self.union.union(ds);
        }
    }

    pub fn finish(self) -> DepSet {
        self.union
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
    fn a_union_of_many_sets_is_the_union_of_each_in_turn() {
        let (a, b) = (ds(&[1, 3]), ds(&[2, 3]));
        let mut union = DepSetUnion::default();
        assert_eq!(DepSetUnion::default().finish(), DepSet::empty());
        for set in [&a, &a.clone(), &DepSet::empty(), &b, &a, &ds(&[4]), &b] {
            union.add(set);
        }
        // Sets dropped once added: a new one at the same address must still count.
        for branch in 5..9 {
            union.add(&ds(&[branch]));
        }
        assert_eq!(union.finish(), ds(&[1, 2, 3, 4, 5, 6, 7, 8]));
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
    fn union_past_the_stack_buffer_matches_a_sorted_merge() {
        // 2 x 20 members: the merged length goes both below and above the 32-entry stack buffer.
        let evens: Vec<u32> = (0..20).map(|i| i * 2).collect();
        let threes: Vec<u32> = (0..20).map(|i| i * 3).collect();
        let mut want: Vec<u32> = evens.iter().chain(&threes).copied().collect();
        want.sort_unstable();
        want.dedup();
        assert_eq!(ds(&evens).union(&ds(&threes)).as_slice(), &want[..]);
        let small = ds(&[1, 5, 7]).union(&ds(&[2, 5, 40]));
        assert_eq!(small.as_slice(), &[1, 2, 5, 7, 40]);
        let wide_a: Vec<u32> = (0..40).collect();
        let wide_b: Vec<u32> = (20..60).collect();
        let u = ds(&wide_a).union(&ds(&wide_b));
        assert_eq!(u.as_slice(), &(0..60).collect::<Vec<u32>>()[..]);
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
    fn axioms_ride_along_and_do_not_count_as_branches() {
        let traced = ds(&[2, 5])
            .union(&DepSet::axiom(7))
            .union(&DepSet::axiom(3));
        assert_eq!(traced.as_slice(), &[2, 5]);
        assert_eq!(traced.axioms().collect::<Vec<_>>(), [3, 7]);
        assert_eq!(traced.max(), 5);
        assert_eq!(traced.len(), 2);
        assert!(traced.has_axioms() && !ds(&[2]).has_axioms());
        // Only axioms: independent of every branch, but not the empty set.
        let only = DepSet::axiom(4);
        assert!(only.is_independent() && !only.is_empty());
        assert_eq!(only.max(), 0);
        assert_eq!(only.as_slice(), &[] as &[u32]);
        // Backtracking drops a branch and keeps the axioms.
        let back = traced.without(5);
        assert_eq!(back.max(), 2);
        assert_eq!(back.axioms().collect::<Vec<_>>(), [3, 7]);
        assert_eq!(traced.union(&ds(&[9])).max(), 9);
        assert_eq!(traced.with(8).as_slice(), &[2, 5, 8]);
        assert_eq!(traced.union(&traced), traced);
        assert_eq!(
            DepSet::axiom(DepSet::UNTRACED).axioms().collect::<Vec<_>>(),
            [DepSet::UNTRACED]
        );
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

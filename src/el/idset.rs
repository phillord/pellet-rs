//! A set of concepts that becomes a bitset when it is dense.
//!
//! Super classes and edge targets are probed hundreds of millions of times on a large ontology,
//! and most of the probes are for members. A set with a large share of all concepts is kept as
//! a bitset (a probe is one load, and the difference of two bitsets is a word-wise `and not`);
//! the others stay hash sets. A set turns into a bitset only when it has at least one member in
//! 32 concepts, so a bitset never takes much more memory than the hash set would.

use rustc_hash::FxHashSet as HashSet;

use super::concept::ConceptId;

/// Sets smaller than this are never bitsets.
const MIN_DENSE: usize = 64;
/// A set of `n` members whose largest member is `m` turns into a bitset once `n * SPARSITY >= m`.
const SPARSITY: usize = 32;

#[derive(Debug)]
pub enum IdSet {
    Hash(HashSet<ConceptId>),
    Bits { words: Vec<u64>, len: usize },
}

impl Default for IdSet {
    fn default() -> Self {
        IdSet::Hash(HashSet::default())
    }
}

impl IdSet {
    #[inline]
    pub fn len(&self) -> usize {
        match self {
            IdSet::Hash(s) => s.len(),
            IdSet::Bits { len, .. } => *len,
        }
    }

    #[inline]
    pub fn contains(&self, c: ConceptId) -> bool {
        match self {
            IdSet::Hash(s) => s.contains(&c),
            IdSet::Bits { words, .. } => {
                let i = c.index();
                words.get(i / 64).is_some_and(|w| w >> (i % 64) & 1 != 0)
            }
        }
    }

    /// Add `c`; false if it was a member.
    #[inline]
    pub fn insert(&mut self, c: ConceptId) -> bool {
        match self {
            IdSet::Hash(s) => {
                let fresh = s.insert(c);
                if fresh && s.len() >= MIN_DENSE && s.len().is_power_of_two() {
                    self.densify();
                }
                fresh
            }
            IdSet::Bits { words, len } => {
                let i = c.index();
                if i / 64 >= words.len() {
                    words.resize(i / 64 + 1, 0);
                }
                let bit = 1u64 << (i % 64);
                let fresh = words[i / 64] & bit == 0;
                words[i / 64] |= bit;
                *len += usize::from(fresh);
                fresh
            }
        }
    }

    #[cold]
    /// Become a bitset if dense enough (checked as the set doubles, so it costs little).
    fn densify(&mut self) {
        let IdSet::Hash(s) = self else { return };
        let max = s.iter().map(|c| c.index()).max().unwrap_or(0);
        if s.len() * SPARSITY < max {
            return;
        }
        let mut words = vec![0u64; max / 64 + 1];
        for c in s.iter() {
            words[c.index() / 64] |= 1 << (c.index() % 64);
        }
        *self = IdSet::Bits {
            words,
            len: s.len(),
        };
    }

    #[inline]
    pub fn iter(&self) -> Iter<'_> {
        match self {
            IdSet::Hash(s) => Iter::Hash(s.iter()),
            IdSet::Bits { words, .. } => Iter::Bits {
                words,
                next: 0,
                current: 0,
            },
        }
    }

    /// Call `f` on the members that are not in `known`.
    pub fn for_each_difference(&self, known: &IdSet, mut f: impl FnMut(ConceptId)) {
        match (self, known) {
            (IdSet::Bits { words, .. }, IdSet::Bits { words: k, .. }) => {
                for (i, &w) in words.iter().enumerate() {
                    let mut fresh = w & !k.get(i).copied().unwrap_or(0);
                    while fresh != 0 {
                        f(ConceptId::from_index(
                            i * 64 + fresh.trailing_zeros() as usize,
                        ));
                        fresh &= fresh - 1;
                    }
                }
            }
            (IdSet::Hash(s), IdSet::Hash(k)) => {
                s.iter().filter(|c| !k.contains(c)).copied().for_each(f)
            }
            _ => self.iter().filter(|&c| !known.contains(c)).for_each(f),
        }
    }
}

pub enum Iter<'a> {
    Hash(std::collections::hash_set::Iter<'a, ConceptId>),
    Bits {
        words: &'a [u64],
        /// The index of the next word to load.
        next: usize,
        /// The unvisited bits of word `next - 1`.
        current: u64,
    },
}

impl Iterator for Iter<'_> {
    type Item = ConceptId;

    #[inline]
    fn next(&mut self) -> Option<ConceptId> {
        match self {
            Iter::Hash(it) => it.next().copied(),
            Iter::Bits {
                words,
                next,
                current,
            } => {
                while *current == 0 {
                    *current = *words.get(*next)?;
                    *next += 1;
                }
                let bit = current.trailing_zeros() as usize;
                *current &= *current - 1;
                Some(ConceptId::from_index((*next - 1) * 64 + bit))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn id(i: usize) -> ConceptId {
        ConceptId::from_index(i)
    }

    #[test]
    fn dense_sets_become_bitsets_and_keep_their_members() {
        let mut s = IdSet::default();
        let mut sparse = IdSet::default();
        for i in 0..200 {
            assert!(s.insert(id(i * 3)));
            assert!(sparse.insert(id(i * 3000)));
        }
        assert!(!s.insert(id(9)));
        assert!(matches!(s, IdSet::Bits { .. }));
        assert!(matches!(sparse, IdSet::Hash(_)));
        assert_eq!(s.len(), 200);
        assert!(s.contains(id(597)) && !s.contains(id(598)) && !s.contains(id(100_000)));
        let mut members: Vec<_> = s.iter().collect();
        members.sort();
        assert_eq!(members, (0..200).map(|i| id(i * 3)).collect::<Vec<_>>());
        assert!(s.insert(id(10_000)));
        assert!(s.contains(id(10_000)) && s.len() == 201);
    }

    #[test]
    fn difference_agrees_between_representations() {
        let mut a = IdSet::default();
        let mut b = IdSet::default();
        for i in 0..300 {
            a.insert(id(i));
            if i % 2 == 0 {
                b.insert(id(i));
            }
        }
        let mut from_bits = Vec::new();
        a.for_each_difference(&b, |c| from_bits.push(c));
        let mut small = IdSet::default();
        small.insert(id(1));
        let mut from_hash = Vec::new();
        small.for_each_difference(&b, |c| from_hash.push(c));
        assert_eq!(
            from_bits,
            (0..300).filter(|i| i % 2 == 1).map(id).collect::<Vec<_>>()
        );
        assert_eq!(from_hash, [id(1)]);
    }
}

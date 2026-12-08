//! A set of role expressions as bits: the tableau tests membership in the hierarchy for every
//! edge it looks at (15 to 20% of a GALEN test with a binary search, TASK-303).

/// The role expressions with the given indices (see `index` in the parent module). Only the
/// words from the first member to the last are kept, so a role with a few sub-roles of
/// neighbouring ids costs a word or two however many roles there are.
#[derive(Clone, Debug, Default)]
pub(super) struct RoleSet {
    /// The word of the whole bit set that `words` starts at.
    first: usize,
    words: Box<[u64]>,
}

impl RoleSet {
    pub(super) fn new(members: impl Iterator<Item = usize> + Clone) -> Self {
        let (Some(low), Some(high)) = (members.clone().min(), members.clone().max()) else {
            return RoleSet::default();
        };
        let first = low / 64;
        let mut words = vec![0; high / 64 - first + 1];
        for i in members {
            words[i / 64 - first] |= 1 << (i % 64);
        }
        RoleSet {
            first,
            words: words.into(),
        }
    }

    pub(super) fn contains(&self, i: usize) -> bool {
        self.words
            .get((i / 64).wrapping_sub(self.first))
            .is_some_and(|word| word & (1 << (i % 64)) != 0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn holds_its_members_and_nothing_else() {
        for members in [vec![], vec![0], vec![63, 64], vec![130, 700, 701]] {
            let set = RoleSet::new(members.iter().copied());
            for i in 0..800 {
                assert_eq!(set.contains(i), members.contains(&i), "{members:?} {i}");
            }
        }
    }
}

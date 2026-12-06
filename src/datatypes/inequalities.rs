//! Which of some nodes must take different values, held as sets linked to sets rather than as
//! a list of pairs: the successors of a large minimum cardinality all differ from each other
//! (a clique), and the targets of two disjoint properties all differ from each other (a
//! complete bipartite graph), so listing the pairs would be quadratic in space and time.

use std::collections::{BTreeSet, HashSet};

use crate::options::{Interruption, Watch};

/// A set of nodes pairwise different (a clique, in `sides[0]`), or two sets each of whose
/// members differs from each member of the other (`sides[0]` and `sides[1]`).
#[derive(Clone, Debug)]
struct Block {
    sides: [Vec<usize>; 2],
    /// How many of each side are not [removed](Inequalities::remove).
    live: [usize; 2],
    bipartite: bool,
}

impl Block {
    /// The side whose members differ from the members of `side`.
    fn opposite(&self, side: usize) -> usize {
        if self.bipartite {
            1 - side
        } else {
            0
        }
    }
}

/// The inequalities among nodes `0..n`: pairs, cliques and complete bipartite graphs.
#[derive(Clone, Debug)]
pub(crate) struct Inequalities {
    pairs: Vec<BTreeSet<usize>>,
    blocks: Vec<Block>,
    /// For each node, the blocks it is in and on which side.
    member_of: Vec<Vec<(usize, usize)>>,
    removed: Vec<bool>,
    /// Some node must differ from itself.
    clash: bool,
}

impl Inequalities {
    pub(crate) fn new(n: usize) -> Self {
        Inequalities {
            pairs: vec![BTreeSet::new(); n],
            blocks: Vec::new(),
            member_of: vec![Vec::new(); n],
            removed: vec![false; n],
            clash: false,
        }
    }

    /// The nodes of each pair of `pairs` (the same node twice is a clash).
    pub(crate) fn from_pairs(
        n: usize,
        pairs: &[(usize, usize)],
        watch: &mut Watch,
    ) -> Result<Self, Interruption> {
        let mut ne = Self::new(n);
        for &(a, b) in pairs {
            watch.step()?;
            ne.add_pair(a, b);
        }
        Ok(ne)
    }

    pub(crate) fn add_pair(&mut self, a: usize, b: usize) {
        if a == b {
            self.clash = true;
        } else {
            self.pairs[a].insert(b);
            self.pairs[b].insert(a);
        }
    }

    /// The `members` are pairwise different.
    pub(crate) fn add_clique(&mut self, mut members: Vec<usize>) {
        members.sort_unstable();
        members.dedup();
        if members.len() > 1 {
            self.add_block([members, Vec::new()], false);
        }
    }

    /// Each of `left` differs from each of `right` (a node in both is a clash).
    pub(crate) fn add_bipartite(&mut self, left: Vec<usize>, right: Vec<usize>) {
        if left.is_empty() || right.is_empty() {
            return;
        }
        let in_left: HashSet<usize> = left.iter().copied().collect();
        self.clash |= right.iter().any(|n| in_left.contains(n));
        self.add_block([left, right], true);
    }

    fn add_block(&mut self, sides: [Vec<usize>; 2], bipartite: bool) {
        let id = self.blocks.len();
        for (side, members) in sides.iter().enumerate() {
            for &m in members {
                self.member_of[m].push((id, side));
            }
        }
        let live = [sides[0].len(), sides[1].len()];
        self.blocks.push(Block {
            sides,
            live,
            bipartite,
        });
    }

    /// Whether some node must differ from itself.
    pub(crate) fn has_clash(&self) -> bool {
        self.clash
    }

    /// At least as many as the nodes `v` must differ from (more if it must differ from some
    /// by more than one of the pairs and blocks), not counting those [removed](Self::remove).
    pub(crate) fn degree(&self, v: usize) -> usize {
        let blocked: usize = self.member_of[v]
            .iter()
            .map(|&(b, side)| {
                let block = &self.blocks[b];
                let opposite = block.opposite(side);
                // A clique does not count `v` itself.
                block.live[opposite] - usize::from(!block.bipartite && !self.removed[v])
            })
            .sum();
        self.pairs[v].len() + blocked
    }

    /// The nodes `v` must differ from, those [removed](Self::remove) left out; one may come more
    /// than once.
    pub(crate) fn neighbours(&self, v: usize) -> impl Iterator<Item = usize> + '_ {
        let blocked = self.member_of[v].iter().flat_map(move |&(b, side)| {
            let block = &self.blocks[b];
            block.sides[block.opposite(side)].iter().copied()
        });
        self.pairs[v]
            .iter()
            .copied()
            .chain(blocked)
            .filter(move |&m| m != v && !self.removed[m])
    }

    /// Whether `a` and `b` must differ.
    pub(crate) fn adjacent(&self, a: usize, b: usize) -> bool {
        self.pairs[a].contains(&b)
            || self.member_of[a].iter().any(|&(block, side)| {
                let opposite = self.blocks[block].opposite(side);
                self.member_of[b]
                    .iter()
                    .any(|&(other, theirs)| other == block && theirs == opposite)
            })
    }

    /// Take `v` out of the inequalities of the others.
    pub(crate) fn remove(&mut self, v: usize) {
        for m in std::mem::take(&mut self.pairs[v]) {
            self.pairs[m].remove(&v);
        }
        if !std::mem::replace(&mut self.removed[v], true) {
            for &(b, side) in &self.member_of[v] {
                self.blocks[b].live[side] -= 1;
            }
        }
    }

    /// The nodes of `remaining` connected to `first` by inequalities, `first` among them, taken
    /// out of `remaining`.
    pub(crate) fn component(
        &self,
        first: usize,
        remaining: &mut BTreeSet<usize>,
        watch: &mut Watch,
    ) -> Result<Vec<usize>, Interruption> {
        let mut group = vec![first];
        remaining.remove(&first);
        // Each block is gone through once for each of its sides.
        let mut expanded = HashSet::new();
        let mut next = 0;
        while next < group.len() {
            let v = group[next];
            let mut reach = |m: usize, group: &mut Vec<usize>| {
                if remaining.remove(&m) {
                    group.push(m);
                }
            };
            for &m in &self.pairs[v] {
                watch.step()?;
                reach(m, &mut group);
            }
            for &(b, side) in &self.member_of[v] {
                let opposite = self.blocks[b].opposite(side);
                if expanded.insert((b, opposite)) {
                    for &m in &self.blocks[b].sides[opposite] {
                        watch.step()?;
                        reach(m, &mut group);
                    }
                }
            }
            next += 1;
        }
        Ok(group)
    }

    /// For each block and side, its nodes that satisfy `is_constant`.
    pub(crate) fn constants_of_blocks(
        &self,
        is_constant: impl Fn(usize) -> bool,
    ) -> Vec<[Vec<usize>; 2]> {
        let constants = |side: &[usize]| side.iter().copied().filter(|&m| is_constant(m)).collect();
        self.blocks
            .iter()
            .map(|b| [constants(&b.sides[0]), constants(&b.sides[1])])
            .collect()
    }

    /// The nodes `v` must differ from that satisfy `is_constant`, given
    /// [`Self::constants_of_blocks`] for the same predicate.
    pub(crate) fn constant_neighbours<'a>(
        &'a self,
        v: usize,
        is_constant: impl Fn(usize) -> bool + 'a,
        of_blocks: &'a [[Vec<usize>; 2]],
    ) -> impl Iterator<Item = usize> + 'a {
        let blocked = self.member_of[v].iter().flat_map(move |&(b, side)| {
            of_blocks[b][self.blocks[b].opposite(side)].iter().copied()
        });
        self.pairs[v]
            .iter()
            .copied()
            .filter(move |&m| is_constant(m))
            .chain(blocked)
            .filter(move |&m| m != v)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn blocks_stand_for_their_pairs() {
        let mut ne = Inequalities::new(6);
        ne.add_clique(vec![0, 1, 2]);
        ne.add_bipartite(vec![0, 1], vec![3, 4]);
        ne.add_pair(4, 5);
        assert!(ne.adjacent(0, 2) && ne.adjacent(2, 0));
        assert!(ne.adjacent(1, 4) && ne.adjacent(3, 0));
        assert!(!ne.adjacent(3, 4) && !ne.adjacent(2, 3) && !ne.adjacent(0, 5));
        assert!(ne.adjacent(5, 4));
        assert_eq!(ne.degree(0), 4);
        assert_eq!(ne.degree(4), 3);
        ne.remove(1);
        assert_eq!(ne.degree(0), 3);
        let mut seen: Vec<usize> = ne.neighbours(0).collect();
        seen.sort_unstable();
        assert_eq!(seen, [2, 3, 4]);
        assert!(!ne.has_clash());
        ne.add_bipartite(vec![2], vec![2]);
        assert!(ne.has_clash());
    }

    #[test]
    fn a_component_follows_blocks_and_pairs() {
        let mut ne = Inequalities::new(7);
        ne.add_clique(vec![0, 1]);
        ne.add_bipartite(vec![1], vec![2, 3]);
        ne.add_pair(3, 4);
        let mut remaining: BTreeSet<usize> = (0..7).collect();
        let mut watch = Watch::default();
        let mut group = ne.component(0, &mut remaining, &mut watch).unwrap();
        group.sort_unstable();
        assert_eq!(group, [0, 1, 2, 3, 4]);
        assert_eq!(remaining, BTreeSet::from([5, 6]));
    }
}

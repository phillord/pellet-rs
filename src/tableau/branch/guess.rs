//! The guess branch (Pellet `GuessBranch`): the nominal `node` has some number `n` of nominal
//! `role`-neighbours with the filler, `min <= n <= max`. Each alternative states `n` as a
//! minimum and a maximum of the node and makes `n` pairwise different fresh nominals its
//! neighbours, so the merges of the max rule then decide which existing neighbours they are.

use super::Kind;
use crate::tableau::clash::Clash;
use crate::tableau::completion::strategy::Completion;
use crate::tableau::graph::NodeId;

impl Completion<'_> {
    /// Try the numbers of the guess branch `index` from the current one, the larger first: a
    /// clash that depends on this branch undoes the alternative and moves on, one that does not
    /// ends the attempt as it is. When all failed the clash is the combined one.
    pub(super) fn try_guesses(&mut self, index: usize) {
        let branch = &self.branches()[index];
        let Kind::Guess {
            node,
            role,
            filler,
            min,
            max,
        } = branch.kind
        else {
            unreachable!("not a guess branch")
        };
        let number = branch.number;
        // Like Pellet the set grows over the alternatives.
        let mut ds = branch.term_ds.clone();
        while self.branches()[index].try_next < self.branches()[index].try_count() {
            let n = max - self.branches()[index].try_next as u32;
            debug_assert!(n >= min);
            ds = ds.with(number);
            // The restrictions are only there to find a clash early.
            let (at_least, at_most) = (
                self.terms().find_min(n, role, filler),
                self.terms().find_max(n, role, filler),
            );
            for restriction in [at_least, at_most] {
                let restriction = restriction.expect("guess restrictions are interned up front");
                self.add_type(node, restriction, ds.clone());
            }
            let mut fresh: Vec<NodeId> = Vec::new();
            for _ in 0..n {
                // An edge added below can merge `node` away: carry on with what stands for it.
                let node = self.graph().same(node);
                let mut y = self.add_fresh_nominal(node, ds.clone());
                self.add_edge(node, role, y, ds.clone());
                y = self.graph().same(y);
                self.add_type(y, filler, ds.clone());
                y = self.graph().same(y);
                for &other in &fresh {
                    self.graph_mut().set_different(y, other, ds.clone());
                }
                fresh.push(y);
            }
            let Some(clash) = self.graph().clash() else {
                return;
            };
            let clash_ds = clash.ds.clone();
            if !clash_ds.contains(number) {
                return;
            }
            // This number alone caused the clash.
            self.abandon_alternative(index, &clash_ds);
        }
        let combined = self.branches()[index].combined_clash.without(number);
        self.graph_mut()
            .set_clash(Clash::unexplained(node, combined));
    }
}

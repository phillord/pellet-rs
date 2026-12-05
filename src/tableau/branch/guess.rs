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
                // What is said of a node a merge led to depends on the merge too.
                let (node, merged) = self.merge_representative(node);
                let ds = ds.union(&merged);
                let y = self.add_fresh_nominal(node, ds.clone());
                self.add_edge(node, role, y, ds.clone());
                // A functional role or a maximum of one merges the new nominal at once.
                let (z, merged) = self.merge_representative(y);
                self.add_type(z, filler, ds.union(&merged));
                // So can the filler.
                let (z, merged) = self.merge_representative(y);
                let ds = ds.union(&merged);
                for &other in &fresh {
                    let (other, merged) = self.merge_representative(other);
                    self.graph_mut().set_different(z, other, ds.union(&merged));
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

#[cfg(test)]
mod tests {
    use crate::expressivity::Expressivity;
    use crate::kb::rbox::RoleBox;
    use crate::tableau::branch::Branch;
    use crate::tableau::completion::strategy::Completion;
    use crate::tableau::depset::DepSet;
    use crate::tableau::graph::Graph;
    use crate::tbox::unfolder::Unfolder;
    use crate::terms::{ClassId, IndividualId, RoleExpr, RoleId, Terms};

    const R: RoleExpr = RoleExpr::Named(RoleId(0));

    /// A nominal with a neighbour `w`, not a `C`, and at most one `r`-neighbour because of
    /// branch 5: the nominals of a guess are merged into `w` as they are made, so the clash that
    /// ends the guess depends on branch 5. Returns its dependencies after guessing `n`.
    fn guess_into_a_neighbor(n: u32) -> DepSet {
        let mut terms = Terms::new();
        let (unfolder, _) = Unfolder::from_axioms(&mut terms, &Default::default(), None);
        let roles = RoleBox::prepare(&Default::default(), 1);
        let c_class = terms.class(ClassId(0));
        let not_c = terms.not(c_class);
        let (x_nominal, w_nominal) = (
            terms.nominal(IndividualId(0)),
            terms.nominal(IndividualId(1)),
        );
        let max_one = terms.max(1, R, Terms::TOP);
        terms.min(n, R, c_class);
        terms.max(n, R, c_class);

        let mut c = Completion::new(
            &Expressivity::default(),
            Graph::new(),
            &terms,
            &unfolder,
            &roles,
            &[],
        );
        let x = c.individual_node(IndividualId(0), x_nominal);
        let w = c.individual_node(IndividualId(1), w_nominal);
        c.add_edge(x, R, w, DepSet::independent());
        if n == 1 {
            c.add_type(w, not_c, DepSet::independent());
        }
        c.add_type(x, max_one, [5].into_iter().collect());

        let open = c.open_branch(|number, mark| {
            Branch::guess(number, mark, x, (R, n, n, c_class), DepSet::independent())
        });
        assert!(!open);
        c.graph().clash().expect("clash").ds.clone()
    }

    #[test]
    fn the_filler_of_a_merged_guess_depends_on_the_merge() {
        assert!(guess_into_a_neighbor(1).contains(5));
    }

    #[test]
    fn the_difference_of_merged_guesses_depends_on_the_merges() {
        assert!(guess_into_a_neighbor(2).contains(5));
    }
}

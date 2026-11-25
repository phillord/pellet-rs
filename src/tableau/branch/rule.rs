//! The rule branch (Pellet `RuleBranch`): an instance of a SWRL rule whose body does not all
//! hold and whose head does not hold either. The alternatives are the negation of each body
//! atom that does not hold, then the head atom (see `completion::rule::swrl`).

use super::Kind;
use crate::tableau::clash::Clash;
use crate::tableau::completion::strategy::Completion;
use crate::tableau::depset::DepSet;

impl Completion<'_> {
    /// Try the alternatives of the rule branch `index` from the current one, as the disjunction
    /// branch does: one that clashes depending on this branch is undone and the next tried; the
    /// last, or one that clashes without depending on it, ends the attempt.
    pub(super) fn try_rule_alternatives(&mut self, index: usize) {
        loop {
            let branch = &self.branches()[index];
            let Kind::Rule {
                node,
                rule,
                binding,
                alternatives,
            } = &branch.kind
            else {
                unreachable!("not a rule branch")
            };
            let (number, k) = (branch.number, branch.try_next);
            let (node, rule, binding, alternative) =
                (*node, *rule, binding.clone(), alternatives[k]);
            let last = k == branch.try_count() - 1;
            let ds = if last {
                branch.failed[..k]
                    .iter()
                    .fold(branch.term_ds.clone(), |a, f| a.union(f))
                    .without(number)
            } else {
                DepSet::singleton(number)
            };
            self.assert_alternative(rule, &binding, alternative, &ds);
            let Some(clash) = self.graph().clash() else {
                return;
            };
            let clash_ds = clash.ds.clone();
            if !last && clash_ds.contains(number) {
                // This alternative alone caused the clash.
                self.abandon_alternative(index, &clash_ds);
            } else {
                let clash = Clash::unexplained(node, clash_ds.union(&ds));
                self.graph_mut().replace_clash(clash);
                return;
            }
        }
    }
}

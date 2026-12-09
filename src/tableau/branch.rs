//! Backtracking branches (Pellet `tableau/branch`).
//!
//! A [`Branch`] is a choice point: the strategy keeps them in a stack, and the branch number
//! is its 1-based position, which is also the number the facts of its current alternative
//! depend on. Where Pellet's `restore` scans the graph, a branch remembers a trail [`Mark`]
//! taken before its first alternative and the graph is restored to it. The kinds are the disjunction (also Pellet's `ChooseBranch`, which is a
//! disjunction `not C or C` at a neighbour), the max branch, whose alternatives are the
//! merges of two neighbours, and the guess branch, whose alternatives are how many nominal
//! neighbours a nominal has (Pellet's `IndividualBranch` is only their common base; the nominal
//! rule merges without a choice), and the rule branch, whose alternatives are the atoms of a SWRL
//! rule instance.
//!
//! The kinds differ in how an alternative is tried (modules [`disjunction`] and [`max`]); the
//! bookkeeping of which one is next, why the ones before failed, and how the clash of an
//! exhausted branch is formed is shared and lives here.

use std::collections::VecDeque;
use std::sync::Arc;

use crate::tableau::clash::Clash;
use crate::tableau::completion::rule::max::MergePairs;
use crate::tableau::completion::rule::swrl::Alternative;
use crate::tableau::completion::strategy::Completion;
use crate::tableau::depset::DepSet;
use crate::tableau::graph::{Mark, NodeId, Restore};
use crate::terms::{IndividualId, RoleExpr, TermId};

mod disjunction;
mod guess;
mod max;
mod rule;

pub use disjunction::{DisjunctStats, StatsKey};

/// A choice point with the alternatives tried so far.
#[derive(Clone, Debug)]
pub struct Branch {
    number: u32,
    mark: Mark,
    /// What the choice itself depends on (Pellet `termDepends`).
    term_ds: DepSet,
    try_next: usize,
    /// The union of the clash sets of the alternatives that failed (Pellet `prevDS`).
    combined_clash: DepSet,
    /// The clash set of each failed alternative. Sized for all of them at the start, but for a
    /// max branch, which does not know how many there are, it grows.
    failed: Vec<DepSet>,
    /// The nodes still to expand when the branch was opened, to go back to (Pellet `mnx`).
    pending: Arc<VecDeque<NodeId>>,
    kind: Kind,
}

#[derive(Clone, Debug)]
enum Kind {
    Disjunction {
        node: NodeId,
        /// What the statistics of the alternatives are kept under.
        key: StatsKey,
        /// The alternatives in the order they are tried (reordered by `sort_alternatives`).
        disjuncts: Vec<TermId>,
        /// Where each position's disjunct was at the start (Pellet `order`).
        order: Vec<usize>,
    },
    /// `max(n, role, filler)` at `node` has too many neighbours: each alternative merges one
    /// pair of them.
    Max {
        node: NodeId,
        role: RoleExpr,
        n: u32,
        filler: TermId,
        /// The merges: those listed so far, at least one more than tried if there is one.
        pairs: MergePairs,
    },
    /// The nominal `node` has between `min` and `max` nominal `role`-neighbours with `filler`:
    /// each alternative is a number, the largest first.
    Guess {
        node: NodeId,
        role: RoleExpr,
        filler: TermId,
        min: u32,
        max: u32,
    },
    /// An instance of a SWRL rule that is not satisfied: each alternative negates one of the
    /// body atoms that do not hold, or asserts the head (Pellet `RuleBranch`).
    Rule {
        /// The node a clash of the choice is attached to.
        node: NodeId,
        rule: usize,
        binding: Vec<IndividualId>,
        alternatives: Vec<Alternative>,
    },
}

impl Branch {
    fn new(number: u32, mark: Mark, term_ds: DepSet, tries: usize, kind: Kind) -> Self {
        Branch {
            number,
            mark,
            term_ds,
            try_next: 0,
            combined_clash: DepSet::empty(),
            failed: vec![DepSet::empty(); tries],
            pending: Arc::default(),
            kind,
        }
    }

    /// A branch over the disjuncts of a disjunction at `node`, numbered `number`, whose first
    /// alternative is not yet tried. `mark` is the graph state to return to.
    pub fn disjunction(
        number: u32,
        mark: Mark,
        node: NodeId,
        key: StatsKey,
        disjuncts: Vec<TermId>,
        term_ds: DepSet,
    ) -> Self {
        let tries = disjuncts.len();
        let kind = Kind::Disjunction {
            node,
            key,
            order: (0..tries).collect(),
            disjuncts,
        };
        Self::new(number, mark, term_ds, tries, kind)
    }

    /// A branch over the merges of `pairs` of `role`-neighbours of `node` with `filler`, to
    /// bring them down to `n` (Pellet `MaxBranch`).
    pub fn max(
        number: u32,
        mark: Mark,
        node: NodeId,
        restriction: (RoleExpr, u32, TermId),
        pairs: MergePairs,
        term_ds: DepSet,
    ) -> Self {
        let (role, n, filler) = restriction;
        let kind = Kind::Max {
            node,
            role,
            n,
            filler,
            pairs,
        };
        Self::new(number, mark, term_ds, 0, kind)
    }

    /// A branch over the numbers of nominal `role`-neighbours with `filler` that `node` may have,
    /// from `max` down to `min` (Pellet `GuessBranch`); no alternatives if `min` exceeds `max`.
    pub fn guess(
        number: u32,
        mark: Mark,
        node: NodeId,
        guess: (RoleExpr, u32, u32, TermId),
        term_ds: DepSet,
    ) -> Self {
        let (role, min, max, filler) = guess;
        let tries = if max >= min {
            (max - min + 1) as usize
        } else {
            0
        };
        let kind = Kind::Guess {
            node,
            role,
            filler,
            min,
            max,
        };
        Self::new(number, mark, term_ds, tries, kind)
    }

    /// A branch over the alternatives of the instance of rule number `rule` at `binding`, which
    /// depends on `term_ds`.
    pub fn rule(
        number: u32,
        mark: Mark,
        node: NodeId,
        instance: (usize, Vec<IndividualId>, Vec<Alternative>),
        term_ds: DepSet,
    ) -> Self {
        let (rule, binding, alternatives) = instance;
        let tries = alternatives.len();
        let kind = Kind::Rule {
            node,
            rule,
            binding,
            alternatives,
        };
        Self::new(number, mark, term_ds, tries, kind)
    }

    /// The branch with the queue of nodes to expand at the time it opened.
    pub fn with_pending(mut self, pending: Arc<VecDeque<NodeId>>) -> Self {
        self.pending = pending;
        self
    }

    pub fn pending(&self) -> &Arc<VecDeque<NodeId>> {
        &self.pending
    }

    pub fn number(&self) -> u32 {
        self.number
    }

    /// The number of alternatives; of a max branch, the number listed.
    fn try_count(&self) -> usize {
        match &self.kind {
            Kind::Max { pairs, .. } => pairs.listed().len(),
            _ => self.failed.len(),
        }
    }

    /// The node the choice is about.
    fn node(&self) -> NodeId {
        match &self.kind {
            Kind::Disjunction { node, .. }
            | Kind::Max { node, .. }
            | Kind::Guess { node, .. }
            | Kind::Rule { node, .. } => *node,
        }
    }

    /// Record why the alternative being tried failed (Pellet `setLastClash`) and move on to
    /// the next.
    fn fail_alternative(&mut self, ds: &DepSet) {
        self.combined_clash = self.combined_clash.union(ds);
        match self.failed.get_mut(self.try_next) {
            Some(slot) => *slot = ds.clone(),
            None if matches!(self.kind, Kind::Max { .. }) => self.failed.push(ds.clone()),
            None => {}
        }
        self.try_next += 1;
    }
}

impl Completion<'_> {
    /// Move to the next alternative of branch `index` after the clash that ended the last
    /// (Pellet `SROIQStrategy.backtrack` after the jump): restore the graph to the branch's mark
    /// unless it is out of alternatives, then try. False if the graph is still closed.
    pub(crate) fn retry_branch(&mut self, index: usize) -> bool {
        let clash_ds = self
            .graph()
            .clash()
            .expect("retrying needs a clash")
            .ds
            .clone();
        let branch = self.branch_mut(index);
        branch.fail_alternative(&clash_ds);
        if branch.try_next < branch.try_count() {
            self.undo_alternative(index);
        }
        self.try_branch(index)
    }

    /// Return the graph to the state before branch `index` first tried anything and clear the
    /// clash, so that its next alternative starts afresh.
    fn undo_alternative(&mut self, index: usize) {
        let mark = self.branches()[index].mark;
        let clash_node = self.graph().clash().map(|c| c.node);
        let own_clash = clash_node.is_some_and(|n| self.clash_is_of_own_concept(n));
        self.graph_mut().restore(mark);
        self.graph_mut().clear_clash();
        self.clear_merge_list();
        let kept = self.graph().len();
        self.forget_cached_nodes(clash_node, own_clash, kept);
    }

    /// The alternative being tried by branch `index` alone caused the clash `clash_ds`: undo it
    /// and move on to the next.
    pub(super) fn abandon_alternative(&mut self, index: usize, clash_ds: &DepSet) {
        self.undo_alternative(index);
        self.branch_mut(index).fail_alternative(clash_ds);
    }

    /// Try the current alternative of branch `index` (Pellet `Branch.tryNext`). If none is left
    /// the clash becomes the combined clash of the failed ones. Either way a clash loses the
    /// branch's own number, since backjumping past this branch is exactly what it means. True if
    /// the graph is clash-free afterwards.
    pub(crate) fn try_branch(&mut self, index: usize) -> bool {
        let branch = &self.branches()[index];
        let (number, node) = (branch.number, branch.node());
        if branch.try_next < branch.try_count() {
            match branch.kind {
                Kind::Disjunction { .. } => self.try_disjuncts(index),
                Kind::Max { .. } => self.try_merges(index),
                Kind::Guess { .. } => self.try_guesses(index),
                Kind::Rule { .. } => self.try_rule_alternatives(index),
            }
        } else if self.is_closed() {
            let combined = branch.combined_clash.clone();
            self.graph_mut().set_clash_ds(combined);
        } else {
            let ds = branch.term_ds.clone();
            self.graph_mut().replace_clash(Clash::unexplained(node, ds));
        }
        if let Some(clash) = self.graph().clash() {
            let ds = clash.ds.without(number);
            self.graph_mut().set_clash_ds(ds);
        }
        !self.is_closed()
    }
}

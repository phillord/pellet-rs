//! Backtracking branches (Pellet `tableau/branch`).
//!
//! A [`Branch`] is a choice point: the strategy keeps them in a stack, and the branch number
//! is its 1-based position, which is also the number the facts of its current alternative
//! depend on. Where Pellet's `restore` scans the graph, a branch remembers a trail [`Mark`]
//! taken before its first alternative and the graph is restored to it (architecture,
//! section 12). Only the disjunction branch exists so far; max, choose, guess and nominal
//! branches come with TASK-69 and TASK-18.
//!
//! Not ported: Pellet's disjunct statistics and preferred-disjunct heuristic (`abox.disjBranchStats`)
//! reorder the alternatives to find a model sooner and do not change an answer, so they wait
//! for the performance work (TASK-16). Semantic branching adds `not(d_m)` for the failed
//! disjuncts only where that negation is a literal, since a compound negation would need a new
//! term.

use std::sync::Arc;

use crate::tableau::clash::Clash;
use crate::tableau::completion::strategy::Completion;
use crate::tableau::depset::DepSet;
use crate::tableau::graph::{Mark, NodeId, Restore};
use crate::terms::{Term, TermId, Terms};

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
    kind: Kind,
}

#[derive(Clone, Debug)]
enum Kind {
    Disjunction {
        node: NodeId,
        disjuncts: Arc<[TermId]>,
        /// The clash set of each failed alternative.
        failed: Vec<DepSet>,
    },
}

impl Branch {
    /// A branch over the disjuncts of a disjunction at `node`, numbered `number`, whose first
    /// alternative is not yet tried. `mark` is the graph state to return to.
    pub fn disjunction(
        number: u32,
        mark: Mark,
        node: NodeId,
        disjuncts: Arc<[TermId]>,
        term_ds: DepSet,
    ) -> Self {
        Branch {
            number,
            mark,
            term_ds,
            try_next: 0,
            combined_clash: DepSet::empty(),
            kind: Kind::Disjunction {
                node,
                failed: vec![DepSet::empty(); disjuncts.len()],
                disjuncts,
            },
        }
    }

    pub fn number(&self) -> u32 {
        self.number
    }

    fn try_count(&self) -> usize {
        match &self.kind {
            Kind::Disjunction { disjuncts, .. } => disjuncts.len(),
        }
    }

    fn node(&self) -> NodeId {
        match &self.kind {
            Kind::Disjunction { node, .. } => *node,
        }
    }

    /// Record why the alternative being tried failed (Pellet `setLastClash`).
    fn set_last_clash(&mut self, ds: &DepSet) {
        self.combined_clash = self.combined_clash.union(ds);
        let k = self.try_next;
        let Kind::Disjunction { failed, .. } = &mut self.kind;
        if let Some(slot) = failed.get_mut(k) {
            *slot = ds.clone();
        }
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
        branch.set_last_clash(&clash_ds);
        branch.try_next += 1;
        if branch.try_next < branch.try_count() {
            let mark = branch.mark;
            self.graph_mut().restore(mark);
            self.graph_mut().clear_clash();
        }
        self.try_branch(index)
    }

    /// Try the current alternative of branch `index` (Pellet `Branch.tryNext`). If none is left
    /// the clash becomes the combined clash of the failed ones. Either way a clash loses the
    /// branch's own number, since backjumping past this branch is exactly what it means. True if
    /// the graph is clash-free afterwards.
    pub(crate) fn try_branch(&mut self, index: usize) -> bool {
        let branch = &self.branches()[index];
        let (number, node) = (branch.number, branch.node());
        if branch.try_next < branch.try_count() {
            self.try_alternatives(index);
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

    /// Pellet `DisjunctionBranch.tryBranch`: add alternatives from the current one until one is
    /// clash-free, or until one clashes without depending on this branch (or is the last).
    fn try_alternatives(&mut self, index: usize) {
        loop {
            let branch = &self.branches()[index];
            let Kind::Disjunction {
                node,
                disjuncts,
                failed,
            } = &branch.kind;
            let (number, k, mark) = (branch.number, branch.try_next, branch.mark);
            let (disjuncts, failed) = (disjuncts.clone(), failed.clone());
            let last = k == disjuncts.len() - 1;
            let ds = if last {
                let all = failed[..k]
                    .iter()
                    .fold(branch.term_ds.clone(), |a, f| a.union(f));
                all.without(number)
            } else {
                DepSet::singleton(number)
            };
            let node = self.graph().same(*node);
            let d = disjuncts[k];
            for m in 0..k {
                if let Some(negation) = literal_negation(self.terms(), disjuncts[m]) {
                    self.add_type(node, negation, failed[m].clone());
                }
            }
            let known = literal_negation(self.terms(), d)
                .and_then(|n| self.graph().node(node).depends(n))
                .map(|c| c.union(&ds));
            let clash_ds = known.or_else(|| {
                self.add_type(node, d, ds.clone());
                self.graph().clash().map(|c| c.ds.clone())
            });
            let Some(clash_ds) = clash_ds else { return };
            if !last && clash_ds.contains(number) {
                // This alternative alone caused the clash: undo it and move on.
                self.graph_mut().restore(mark);
                self.graph_mut().clear_clash();
                let branch = self.branch_mut(index);
                branch.set_last_clash(&clash_ds);
                branch.try_next += 1;
            } else {
                let clash = Clash::atomic(node, clash_ds.union(&ds), d);
                self.graph_mut().replace_clash(clash);
                return;
            }
        }
    }
}

/// The complement of a literal disjunct, if it is a term already (every label concept is, so a
/// node cannot have it otherwise). Compound disjuncts have none: their negation is not
/// built here.
fn literal_negation(terms: &Terms, d: TermId) -> Option<TermId> {
    match terms.get(d) {
        Term::Class(_) | Term::Not(_) | Term::Top | Term::Bottom => terms.find_not(d),
        _ => None,
    }
}

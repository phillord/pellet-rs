//! Backtracking branches (Pellet `tableau/branch`).
//!
//! A [`Branch`] is a choice point: the strategy keeps them in a stack, and the branch number
//! is its 1-based position, which is also the number the facts of its current alternative
//! depend on. Where Pellet's `restore` scans the graph, a branch remembers a trail [`Mark`]
//! taken before its first alternative and the graph is restored to it (architecture,
//! section 12). Only the disjunction branch exists so far; max, choose, guess and nominal
//! branches come with TASK-69 and TASK-18.
//!
//! Pellet's disjunct statistics (`abox.disjBranchStats`, here
//! [`Completion::disjunct_stats`](crate::tableau::completion::strategy::Completion)) and its
//! preferred disjunct reorder the alternatives so that the one that failed least is tried
//! first; they never change an answer. Semantic branching adds `not(d_m)` for the failed
//! disjuncts only where that negation is a literal, since a compound negation would need a new
//! term.

use std::collections::HashMap;

use crate::tableau::clash::Clash;
use crate::tableau::completion::strategy::Completion;
use crate::tableau::depset::DepSet;
use crate::tableau::graph::{Mark, NodeId, Restore};
use crate::terms::{Term, TermId, Terms};

/// How often each alternative of a disjunction failed (Pellet `abox.disjBranchStats`).
pub type DisjunctStats = HashMap<TermId, Vec<i32>>;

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
        /// The disjunction term, the key of the statistics.
        disjunction: TermId,
        /// The alternatives in the order they are tried (reordered by [`Branch::sort_alternatives`]).
        disjuncts: Vec<TermId>,
        /// Where each position's disjunct was in the term (Pellet `order`).
        order: Vec<usize>,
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
        disjunction: TermId,
        disjuncts: Vec<TermId>,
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
                disjunction,
                failed: vec![DepSet::empty(); disjuncts.len()],
                order: (0..disjuncts.len()).collect(),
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

    /// Put the alternative with the fewest recorded failures at the current position (Pellet
    /// `DisjunctionBranch.tryBranch` head), after crediting the one that just failed.
    /// Statistics start at zero, or `i32::MIN` for the preferred disjunct. Like Pellet the
    /// statistics are indexed by the original position but compared by the current one, which
    /// only differs once alternatives have been swapped.
    fn sort_alternatives(&mut self, terms: &Terms, all_stats: &mut DisjunctStats) {
        let k = self.try_next;
        let Kind::Disjunction {
            disjunction,
            disjuncts,
            order,
            ..
        } = &mut self.kind;
        let stats = all_stats.entry(*disjunction).or_insert_with(|| {
            let preferred = preferred_disjunct(terms, disjuncts);
            (0..disjuncts.len())
                .map(|i| if Some(i) == preferred { i32::MIN } else { 0 })
                .collect()
        });
        if k > 0 {
            stats[order[k - 1]] += 1;
        }
        let best = (k..stats.len())
            .min_by_key(|&i| stats[i])
            .expect("k in range");
        if best != k {
            disjuncts.swap(best, k);
            order[best] = k;
            order[k] = best;
        }
    }

    /// Count the current alternative as failed.
    fn count_failure(&self, all_stats: &mut DisjunctStats) {
        let Kind::Disjunction {
            disjunction, order, ..
        } = &self.kind;
        if let Some(stats) = all_stats.get_mut(disjunction) {
            stats[order[self.try_next]] += 1;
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
            let terms = self.terms();
            let (branch, stats) = self.branch_with_stats(index);
            branch.sort_alternatives(terms, stats);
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
                ..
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
            let (branch, stats) = self.branch_with_stats(index);
            branch.count_failure(stats);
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

/// Pellet `DisjunctionBranch.preferredDisjunct`: for `or(A, all(r, not C))`, which an absorbed
/// definition `A = B and some(r, C)` leaves behind, the universal restriction, since it clashes
/// at once for instances of `A`.
fn preferred_disjunct(terms: &Terms, disjuncts: &[TermId]) -> Option<usize> {
    let &[a, b] = disjuncts else { return None };
    let primitive = |t| matches!(terms.get(t), Term::Class(_) | Term::Top | Term::Bottom);
    let all_not =
        |t| matches!(terms.get(t), Term::All(_, c) if matches!(terms.get(*c), Term::Not(_)));
    if primitive(a) && all_not(b) {
        Some(1)
    } else if primitive(b) && all_not(a) {
        Some(0)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tableau::graph::Graph;
    use crate::terms::{ClassId, RoleExpr, RoleId};

    #[test]
    fn prefers_the_universal_restriction_of_an_absorbed_definition() {
        let mut t = Terms::new();
        let (a, c) = (t.class(ClassId(0)), t.class(ClassId(1)));
        let not_c = t.not(c);
        let all = t.all(RoleExpr::Named(RoleId(0)), not_c);
        let plain_all = t.all(RoleExpr::Named(RoleId(0)), c);
        assert_eq!(preferred_disjunct(&t, &[a, all]), Some(1));
        assert_eq!(preferred_disjunct(&t, &[all, a]), Some(0));
        assert_eq!(preferred_disjunct(&t, &[a, plain_all]), None);
        assert_eq!(preferred_disjunct(&t, &[a, c]), None);
        assert_eq!(preferred_disjunct(&t, &[a, c, all]), None);
    }

    #[test]
    fn failures_move_a_disjunct_later() {
        let mut t = Terms::new();
        let d: Vec<TermId> = (0..3).map(|i| t.class(ClassId(i))).collect();
        let or = t.or(d.clone());
        let mut stats = DisjunctStats::new();
        let mut branch = Branch::disjunction(
            1,
            Graph::new().mark(),
            NodeId(0),
            or,
            d.clone(),
            DepSet::empty(),
        );
        branch.sort_alternatives(&t, &mut stats);
        branch.count_failure(&mut stats);
        // The first alternative failed once, so the next retry puts a fresh one in second place
        // and a later branch over the same disjunction starts with an unfailed one.
        let mut later = Branch::disjunction(
            2,
            Graph::new().mark(),
            NodeId(0),
            or,
            d.clone(),
            DepSet::empty(),
        );
        later.sort_alternatives(&t, &mut stats);
        let Kind::Disjunction { disjuncts, .. } = &later.kind;
        assert_eq!(disjuncts[0], d[1]);
    }
}

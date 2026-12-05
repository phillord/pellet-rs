//! The disjunction branch (Pellet `DisjunctionBranch`, and `ChooseBranch` as one over `not C`
//! and `C`).
//!
//! Pellet's disjunct statistics (`abox.disjBranchStats`, here
//! [`Completion::disjunct_stats`](crate::tableau::completion::strategy::Completion)) and its
//! preferred disjunct reorder the alternatives so that the one that failed least is tried
//! first; they never change an answer. Semantic branching adds the complement of the failed
//! disjuncts where that complement is a term already: a literal's always is, a compound
//! one's only if it was asked for ([`Terms::complement`]).

use rustc_hash::FxHashMap as HashMap;

use super::{Branch, Kind};
use crate::tableau::clash::Clash;
use crate::tableau::completion::strategy::Completion;
use crate::tableau::depset::DepSet;
use crate::terms::{Term, TermId, Terms};

/// What the failure counts of a branch's alternatives are kept under. Pellet keys both by the
/// term, so a choice over `C` and a disjunction that is `C` would share (and miscount); these
/// do not.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StatsKey {
    Disjunction(TermId),
    Choose(TermId),
}

/// The starting failure count of an alternative to try last (fewer failures go first).
const LATE: i32 = i32::MAX / 2;

/// How often each alternative failed (Pellet `abox.disjBranchStats`).
pub type DisjunctStats = HashMap<StatsKey, Vec<i32>>;

impl Branch {
    /// Put the alternative with the fewest recorded failures at the current position (Pellet
    /// `DisjunctionBranch.tryBranch` head), after crediting the one that just failed.
    /// Statistics start at zero, or `i32::MIN` for the preferred disjunct. Like Pellet the
    /// statistics are indexed by the original position but compared by the current one, which
    /// only differs once alternatives have been swapped.
    pub(super) fn sort_alternatives(&mut self, terms: &Terms, all_stats: &mut DisjunctStats) {
        let k = self.try_next;
        let Kind::Disjunction {
            key,
            disjuncts,
            order,
            ..
        } = &mut self.kind
        else {
            unreachable!("only a disjunction has alternatives to sort")
        };
        let stats = all_stats
            .entry(*key)
            .or_insert_with(|| initial_stats(terms, disjuncts));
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
        let Kind::Disjunction { key, order, .. } = &self.kind else {
            unreachable!("only a disjunction has statistics")
        };
        if let Some(stats) = all_stats.get_mut(key) {
            stats[order[self.try_next]] += 1;
        }
    }
}

impl Completion<'_> {
    /// Sort and try the alternatives of the disjunction branch `index` from the current one
    /// (Pellet `DisjunctionBranch.tryBranch`): add alternatives until one is clash-free, or until
    /// one clashes without depending on this branch (or is the last).
    pub(super) fn try_disjuncts(&mut self, index: usize) {
        let terms = self.terms();
        let (branch, stats) = self.branch_with_stats(index);
        branch.sort_alternatives(terms, stats);
        loop {
            let branch = &self.branches()[index];
            let Kind::Disjunction {
                node, disjuncts, ..
            } = &branch.kind
            else {
                unreachable!("not a disjunction branch")
            };
            crate::prof::count(&crate::prof::OR_TRIED, 1);
            let (number, k) = (branch.number, branch.try_next);
            let (disjuncts, failed) = (disjuncts.clone(), branch.failed.clone());
            let last = k == disjuncts.len() - 1;
            let ds = if last {
                let all = failed[..k]
                    .iter()
                    .fold(branch.term_ds.clone(), |a, f| a.union(f));
                all.without(number)
            } else {
                DepSet::singleton(number)
            };
            let node = *node;
            let d = disjuncts[k];
            for m in 0..k {
                if let Some(negation) = self.terms().find_complement(disjuncts[m]) {
                    // A type added can merge `node` away: carry on with what stands for it.
                    // What is said of a node a merge led to depends on the merge too.
                    let (node, merged) = self.merge_representative(node);
                    self.add_type(node, negation, failed[m].union(&merged));
                }
            }
            let (node, merged) = self.merge_representative(node);
            let ds = ds.union(&merged);
            let known = self
                .terms()
                .find_complement(d)
                .and_then(|n| self.graph().node(node).depends(n))
                .map(|c| c.union(&ds));
            let clash_ds = known.or_else(|| {
                self.add_type(node, d, ds.clone());
                self.graph().clash().map(|c| c.ds.clone())
            });
            let Some(clash_ds) = clash_ds else { return };
            let (branch, stats) = self.branch_with_stats(index);
            crate::prof::count(&crate::prof::OR_FAILED, 1);
            branch.count_failure(stats);
            if !last && clash_ds.contains(number) {
                // This alternative alone caused the clash.
                self.abandon_alternative(index, &clash_ds);
            } else {
                let clash = Clash::atomic(node, clash_ds.union(&ds), d);
                self.graph_mut().replace_clash(clash);
                return;
            }
        }
    }
}

/// The failure counts a disjunction starts with: the preferred disjunct first, and an alternative
/// that needs a huge minimum last (the others may decide it, and the min rule declines to build
/// its nodes; the order never changes an answer).
fn initial_stats(terms: &Terms, disjuncts: &[TermId]) -> Vec<i32> {
    let preferred = preferred_disjunct(terms, disjuncts);
    (0..disjuncts.len())
        .map(|i| match i {
            _ if terms.has_huge_min(disjuncts[i]) => LATE,
            _ if Some(i) == preferred => i32::MIN,
            _ => 0,
        })
        .collect()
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
    use crate::expressivity::Expressivity;
    use crate::kb::rbox::RoleBox;
    use crate::tableau::graph::{Graph, NodeId, Restore};
    use crate::tbox::unfolder::Unfolder;
    use crate::terms::HUGE_MINIMUM;
    use crate::terms::{ClassId, IndividualId, RoleExpr, RoleId};

    /// `x` has at most one `r`-neighbour because of branch 1, and has `w`. The second
    /// alternative of `or(not self(r), C)` also says `self(r)`, which merges the two, and `C` is
    /// then said of the node they became: its clash with `not C` there depends on branch 1,
    /// which has another alternative.
    #[test]
    fn an_alternative_at_a_merged_node_depends_on_the_merge() {
        let mut terms = Terms::new();
        let (unfolder, _) = Unfolder::from_axioms(&mut terms, &Default::default(), None);
        let roles = RoleBox::prepare(&Default::default(), 1);
        let r = RoleExpr::Named(RoleId(0));
        let [c_class, a, b] = [0, 1, 2].map(|n| terms.class(ClassId(n)));
        let not_c = terms.not(c_class);
        let loops = terms.self_restriction(r);
        let no_loops = terms.not(loops);
        let nominals = [0, 1].map(|i| terms.nominal(IndividualId(i)));
        let max_one = terms.max(1, r, Terms::TOP);
        let key = StatsKey::Disjunction(terms.or([no_loops, c_class]));
        // Whichever of the two the merge keeps, `not C` is first said of one of them.
        for refused in [0, 1] {
            let mut c = Completion::new(
                &Expressivity::default(),
                Graph::new(),
                &terms,
                &unfolder,
                &roles,
                &[],
            );
            let x = c.individual_node(IndividualId(0), nominals[0]);
            let w = c.individual_node(IndividualId(1), nominals[1]);
            c.add_edge(x, r, w, DepSet::independent());
            c.add_type([x, w][refused], not_c, DepSet::independent());
            let open = |c: &mut Completion<'_>, disjuncts: [TermId; 2]| {
                c.open_branch(|number, mark| {
                    let all = disjuncts.to_vec();
                    Branch::disjunction(number, mark, x, key, all, DepSet::independent())
                })
            };
            assert!(open(&mut c, [a, b]));
            c.add_type(x, max_one, DepSet::singleton(1));
            assert!(open(&mut c, [no_loops, c_class]));
            // The first alternative fails by itself.
            c.graph_mut()
                .set_clash(Clash::unexplained(x, DepSet::singleton(2)));
            assert!(c.backtrack(), "not C on node {refused}");
        }
    }

    #[test]
    fn an_alternative_with_a_huge_minimum_starts_last() {
        let mut t = Terms::new();
        let (a, r) = (t.class(ClassId(0)), RoleExpr::Named(RoleId(0)));
        let huge = t.min(HUGE_MINIMUM + 1, r, Terms::TOP);
        let small = t.min(HUGE_MINIMUM, r, Terms::TOP);
        let both = t.and([a, huge]);
        assert_eq!(initial_stats(&t, &[huge, a]), vec![LATE, 0]);
        assert_eq!(initial_stats(&t, &[a, small]), vec![0, 0]);
        assert_eq!(initial_stats(&t, &[both, small]), vec![LATE, 0]);
    }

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
        let mut stats = DisjunctStats::default();
        let mut branch = Branch::disjunction(
            1,
            Graph::new().mark(),
            NodeId(0),
            StatsKey::Disjunction(or),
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
            StatsKey::Disjunction(or),
            d.clone(),
            DepSet::empty(),
        );
        later.sort_alternatives(&t, &mut stats);
        let Kind::Disjunction { disjuncts, .. } = &later.kind else {
            unreachable!()
        };
        assert_eq!(disjuncts[0], d[1]);
    }
}

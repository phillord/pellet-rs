//! The completion strategy: state shared by the rules and the main loop (Pellet
//! `CompletionStrategy` and `SROIQStrategy.complete`).
//!
//! [`Completion`] borrows the term arena, the TBox and the role box, owns the graph and the
//! stack of branches, and runs the rules until nothing changes or a clash cannot be undone.
//! The rules of SHIQ exist (unfolding, disjunction, some-values, min, max, choose, and
//! all-values inside `add_type` and `add_edge`); the nominal and role-chain rules come with
//! TASK-19 and TASK-20.

use crate::kb::rbox::RoleBox;
use crate::tableau::blocking::Blocking;
use crate::tableau::branch::{Branch, DisjunctStats};
use crate::tableau::completion::rule::{all_values, Rule};
use crate::tableau::depset::DepSet;
use crate::tableau::graph::{Graph, Mark, NodeId, Restore};
use crate::tbox::tu::Range;
use crate::tbox::unfolder::Unfolder;
use crate::terms::{RoleExpr, TermId, Terms};

pub struct Completion<'a> {
    graph: Graph,
    terms: &'a Terms,
    unfolder: &'a Unfolder,
    roles: &'a RoleBox,
    /// Ranges absorbed from the TBox (`Top subClassOf all(r, C)`), beyond those of the role box.
    ranges: &'a [Range],
    blocking: Blocking<'a>,
    rules: Vec<Rule>,
    branches: Vec<Branch>,
    /// Failure counts per disjunction, kept across backtracking (Pellet `disjBranchStats`).
    disjunct_stats: DisjunctStats,
    /// Whether a fact was added since the sweep began (Pellet `abox.isChanged`).
    changed: bool,
}

impl<'a> Completion<'a> {
    /// A strategy over `graph`, whose concepts must be in negation normal form.
    pub fn new(
        graph: Graph,
        terms: &'a Terms,
        unfolder: &'a Unfolder,
        roles: &'a RoleBox,
        ranges: &'a [Range],
    ) -> Self {
        Completion {
            graph,
            terms,
            unfolder,
            roles,
            ranges,
            blocking: Blocking::choose(terms, roles),
            rules: Rule::configure(terms),
            branches: Vec::new(),
            disjunct_stats: DisjunctStats::new(),
            changed: true,
        }
    }

    pub fn graph(&self) -> &Graph {
        &self.graph
    }

    pub fn graph_mut(&mut self) -> &mut Graph {
        &mut self.graph
    }

    pub fn into_graph(self) -> Graph {
        self.graph
    }

    pub fn terms(&self) -> &'a Terms {
        self.terms
    }

    pub fn unfolder(&self) -> &'a Unfolder {
        self.unfolder
    }

    pub fn roles(&self) -> &'a RoleBox {
        self.roles
    }

    pub fn blocking(&self) -> Blocking<'a> {
        self.blocking
    }

    /// The open branches, oldest first; a branch's number is its index plus one.
    pub fn branches(&self) -> &[Branch] {
        &self.branches
    }

    pub(crate) fn branch_mut(&mut self, index: usize) -> &mut Branch {
        &mut self.branches[index]
    }

    /// Branch `index` and the disjunct statistics, borrowed together.
    pub(crate) fn branch_with_stats(&mut self, index: usize) -> (&mut Branch, &mut DisjunctStats) {
        (&mut self.branches[index], &mut self.disjunct_stats)
    }

    /// Open a branch, built from its number and the graph state before it, and try its first
    /// alternative. True if the graph is clash-free afterwards.
    pub fn open_branch(&mut self, build: impl FnOnce(u32, Mark) -> Branch) -> bool {
        let number = self.branches.len() as u32 + 1;
        self.branches.push(build(number, self.graph.mark()));
        self.try_branch(number as usize - 1)
    }

    /// Note that the graph changed, so that another sweep runs (Pellet `abox.setChanged`).
    pub(super) fn set_changed(&mut self) {
        self.changed = true;
    }

    /// Whether the graph has a clash (Pellet `abox.isClosed`).
    pub fn is_closed(&self) -> bool {
        self.graph.clash().is_some()
    }

    /// Add `concept` to `node` (Pellet `CompletionStrategy.addType`), applying a universal
    /// restriction at once; ignored once closed.
    pub fn add_type(&mut self, node: NodeId, concept: TermId, ds: DepSet) {
        if self.is_closed() {
            return;
        }
        if self
            .graph
            .add_type(self.terms, self.roles, node, concept, ds)
        {
            self.changed = true;
            all_values::on_new_type(self, node, concept);
        }
    }

    /// A new successor-to-be of `parent` (Pellet `createFreshIndividual`).
    pub fn add_fresh_individual(&mut self, parent: NodeId, ds: DepSet) -> NodeId {
        self.changed = true;
        self.graph
            .add_fresh_individual(self.terms, Some(parent), ds)
    }

    /// Add the edge `from -role-> to` (Pellet `CompletionStrategy.addEdge`): the domain and
    /// range of the role and the universal restrictions that cover it are applied at once.
    pub fn add_edge(&mut self, from: NodeId, role: RoleExpr, to: NodeId, ds: DepSet) {
        if self.is_closed() {
            return;
        }
        if self
            .graph
            .add_edge(self.roles, from, role, to, ds.clone())
            .is_none()
        {
            return;
        }
        self.changed = true;
        self.apply_domain_range(from, role, to, &ds);
        all_values::on_new_edge(self, from, role, to, &ds);
    }

    /// Domains go on the subject and ranges on the object, from the role box and from the TBox
    /// ranges, which cover an edge whose role is below theirs, seen from either end.
    fn apply_domain_range(&mut self, from: NodeId, role: RoleExpr, to: NodeId, ds: &DepSet) {
        let mut types: Vec<(NodeId, TermId)> = Vec::new();
        types.extend(self.roles.domains(role).iter().map(|&d| (from, d)));
        types.extend(self.roles.ranges(role).iter().map(|&r| (to, r)));
        for &(range_role, class) in self.ranges {
            if self.roles.is_sub_role_of(role, range_role) {
                types.push((to, class));
            }
            if self.roles.is_sub_role_of(role.inverse(), range_role) {
                types.push((from, class));
            }
        }
        for (node, class) in types {
            self.add_type(node, class, ds.clone());
        }
    }

    /// Run the rules to completion. True if a clash-free graph was built, false if every
    /// clash is unavoidable (Pellet `SROIQStrategy.complete`).
    pub fn complete(&mut self) -> bool {
        loop {
            self.changed = true;
            while self.changed && !self.is_closed() {
                self.changed = false;
                self.sweep();
            }
            if !self.is_closed() {
                return true;
            }
            if !self.backtrack() {
                return false;
            }
            self.graph.clear_clash();
        }
    }

    /// Each rule over every live node, stopping at a clash.
    fn sweep(&mut self) {
        for i in 0..self.rules.len() {
            let rule = self.rules[i];
            // Rules may add nodes; those are swept in the next round.
            for node in self.graph.node_ids().collect::<Vec<_>>() {
                let n = self.graph.node(node);
                if n.is_individual()
                    && !n.is_pruned()
                    && !n.is_merged()
                    && !self.blocking.update(&mut self.graph, node)
                {
                    rule.apply(self, node);
                    if self.is_closed() {
                        return;
                    }
                }
            }
        }
    }

    /// Jump back to the latest branch the clash depends on and try its next alternative,
    /// dropping the branches after it, until some alternative is clash-free (Pellet
    /// `SROIQStrategy.backtrack`). False if the clash depends on no branch, so it is final.
    fn backtrack(&mut self) -> bool {
        loop {
            let target = self
                .graph
                .clash()
                .expect("backtracking needs a clash")
                .backjump_target() as usize;
            if target == 0 {
                return false;
            }
            assert!(
                target <= self.branches.len(),
                "clash depends on a branch that does not exist"
            );
            self.branches.truncate(target);
            if self.retry_branch(target - 1) {
                return true;
            }
        }
    }
}

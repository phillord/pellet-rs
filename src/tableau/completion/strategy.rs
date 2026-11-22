//! The completion strategy: state shared by the rules and the main loop (Pellet
//! `CompletionStrategy` and `SROIQStrategy.complete`).
//!
//! [`Completion`] borrows the term arena and the TBox, owns the graph, and runs the rules
//! until nothing changes or a clash cannot be undone. Only the unfolding rule exists so far;
//! the ALC rules, the all-values rule in `add_type`, branches and `backtrack` come with
//! TASK-68 and TASK-16, and the role box with TASK-112.

use crate::tableau::completion::rule::Rule;
use crate::tableau::depset::DepSet;
use crate::tableau::graph::{Graph, NodeId};
use crate::tbox::unfolder::Unfolder;
use crate::terms::{TermId, Terms};

pub struct Completion<'a> {
    graph: Graph,
    terms: &'a Terms,
    unfolder: &'a Unfolder,
    rules: Vec<Rule>,
    /// Whether a fact was added since the sweep began (Pellet `abox.isChanged`).
    changed: bool,
}

impl<'a> Completion<'a> {
    /// A strategy over `graph`, whose concepts must be in negation normal form.
    pub fn new(graph: Graph, terms: &'a Terms, unfolder: &'a Unfolder) -> Self {
        Completion {
            graph,
            terms,
            unfolder,
            rules: vec![Rule::Unfolding],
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

    /// Whether the graph has a clash (Pellet `abox.isClosed`).
    pub fn is_closed(&self) -> bool {
        self.graph.clash().is_some()
    }

    /// Add `concept` to `node` (Pellet `CompletionStrategy.addType`); ignored once closed.
    pub fn add_type(&mut self, node: NodeId, concept: TermId, ds: DepSet) {
        if self.is_closed() {
            return;
        }
        if self.graph.add_type(self.terms, node, concept, ds) {
            self.changed = true;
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
                if n.is_individual() && !n.is_pruned() && !n.is_merged() && !n.is_blocked() {
                    rule.apply(self, node);
                    if self.is_closed() {
                        return;
                    }
                }
            }
        }
    }

    /// Undo to the latest open branch and try its next alternative. There are no branches
    /// until the disjunction rule exists (TASK-68), so every clash is final.
    fn backtrack(&mut self) -> bool {
        false
    }
}

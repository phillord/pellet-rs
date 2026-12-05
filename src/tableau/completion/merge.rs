//! Node merging (Pellet `CompletionStrategy.mergeTo` and `mergeIndividuals`).
//!
//! Merging `y` into `z` records that they are the same node, copies the concepts of `y` to `z`
//! and moves the edges into `y` to `z`, makes `z` different from everything `y` was different
//! from, prunes `y` with its blockable descendants, and moves the edges from `y` to the nodes
//! that survive to `z`. Everything carries the dependency set of the merge. Nothing is deleted,
//! so restoring undoes it.
//!
//! A merge requested while another is running (the edges moved by one can make a functional
//! role or a maximum restriction merge two more nodes, [`Completion::add_edge`]) waits in the
//! merge list until the running one is done (Pellet `mergeList`, `mergeAll`). Not ported:
//! merging literals (TASK-70).

use crate::tableau::clash::Clash;
use crate::tableau::completion::strategy::Completion;
use crate::tableau::depset::DepSet;
use crate::tableau::graph::NodeId;
use crate::terms::TermId;

impl Completion<'_> {
    /// Merge `y` into `z` (Pellet `mergeTo`), or, while another merge is running, once that
    /// one is done. If they are different that is a clash.
    pub fn merge_to(&mut self, y: NodeId, z: NodeId, ds: DepSet) {
        if !self.merge_is_needed(y, z, &ds) {
            return;
        }
        if self.merging {
            self.merge_list.push_back((y, z, ds));
            return;
        }
        self.merging = true;
        self.merge_individuals(y, z, ds);
        while !self.is_closed() {
            let Some((y, z, ds)) = self.merge_list.pop_front() else {
                break;
            };
            let (y, y_ds) = self.merge_representative(y);
            let (z, z_ds) = self.merge_representative(z);
            let ds = ds.union(&y_ds).union(&z_ds);
            if !self.graph().node(y).is_pruned()
                && !self.graph().node(z).is_pruned()
                && self.merge_is_needed(y, z, &ds)
            {
                self.merge_individuals(y, z, ds);
            }
        }
        self.merging = false;
    }

    /// False if `y` and `z` are the same already or different, which is a clash.
    fn merge_is_needed(&mut self, y: NodeId, z: NodeId, ds: &DepSet) -> bool {
        if let Some(difference) = self.graph().difference_dependency(y, z) {
            let clash_ds = difference.union(ds);
            self.graph_mut().set_clash(Clash::nominal(y, clash_ds, z));
            false
        } else {
            !self.graph().is_same(y, z)
        }
    }

    /// The node that stands for `n` after merges, with the dependency set of those merges.
    pub(crate) fn merge_representative(&self, n: NodeId) -> (NodeId, DepSet) {
        if self.graph().node(n).is_merged() {
            (self.graph().same(n), self.graph().merge_dependency(n, true))
        } else {
            (n, DepSet::empty())
        }
    }

    /// Forget the merges still waiting, after a backtrack.
    pub(crate) fn clear_merge_list(&mut self) {
        self.merge_list.clear();
    }

    fn merge_individuals(&mut self, y: NodeId, x: NodeId, ds: DepSet) {
        if !self.graph_mut().set_same(y, x, ds.clone()) {
            return;
        }
        // If both are blockable the target stays blockable; otherwise it becomes a nominal of
        // the lower level.
        let level = self
            .graph()
            .node(x)
            .nominal_level()
            .min(self.graph().node(y).nominal_level());
        self.graph_mut().set_nominal_level(x, level);
        // The concepts, in a fixed order so that a run is repeatable.
        let mut types: Vec<(TermId, DepSet)> = {
            let label = self.graph().node(y).label();
            label
                .types()
                .map(|t| (t, label.depends(t).expect("in the label").clone()))
                .collect()
        };
        types.sort_by_key(|&(t, _)| t);
        for (t, t_ds) in types {
            self.add_type(x, t, ds.union(&t_ds));
        }
        // An edge z -r-> y becomes z -r-> x, or x -r-> z inverted if z is already a successor of
        // x. The old copy stays in the in-edges of y, for a restore.
        for e in self.graph().node(y).in_edges().to_vec() {
            let edge = self.graph().edge(e);
            let (z, role, edge_ds) = (edge.from, edge.role, ds.union(&edge.ds));
            if self.graph().node(z).is_pruned() {
                // An edge from a node an earlier merge pruned goes nowhere.
                continue;
            }
            if z == y {
                self.add_edge(x, role, x, edge_ds);
            } else if self.graph().has_successor(x, z) {
                self.add_edge(x, role.inverse(), z, edge_ds);
            } else {
                self.add_edge(z, role, x, edge_ds);
            }
            self.graph_mut().remove_out_edge(e);
        }
        self.graph_mut().inherit_differents(x, y, &ds);
        self.graph_mut().prune(y, &ds);
        // The edges from y to the nodes prune spared, which it took out of their in-edges, go
        // with x.
        for e in self.graph().node(y).out_edges().to_vec() {
            let edge = self.graph().edge(e);
            let (z, role, edge_ds) = (edge.to, edge.role, ds.union(&edge.ds));
            if !self.graph().node(z).is_pruned() {
                self.add_edge(x, role, z, edge_ds);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::expressivity::Expressivity;
    use crate::kb::rbox::RoleBox;
    use crate::tableau::clash::ClashKind;
    use crate::tableau::graph::{Graph, Restore};
    use crate::tbox::unfolder::Unfolder;
    use crate::terms::{ClassId, RoleExpr, RoleId, Terms};

    const R: RoleExpr = RoleExpr::Named(RoleId(0));
    const S: RoleExpr = RoleExpr::Named(RoleId(1));

    fn ds(v: &[u32]) -> DepSet {
        v.iter().copied().collect()
    }

    /// A root and the pieces a completion borrows.
    struct Fx {
        terms: Terms,
        unfolder: Unfolder,
        roles: RoleBox,
    }

    fn fixture() -> Fx {
        let mut terms = Terms::new();
        let (unfolder, _) = Unfolder::from_axioms(&mut terms, &Default::default(), None);
        let roles = RoleBox::prepare(&Default::default(), 2);
        Fx {
            terms,
            unfolder,
            roles,
        }
    }

    impl Fx {
        fn completion(&self) -> (Completion<'_>, NodeId) {
            let mut graph = Graph::new();
            let root = graph.add_fresh_individual(&self.terms, None, DepSet::independent());
            let c = Completion::new(
                &Expressivity::default(),
                graph,
                &self.terms,
                &self.unfolder,
                &self.roles,
                &[],
            );
            (c, root)
        }
    }

    fn child(c: &mut Completion<'_>, parent: NodeId, role: RoleExpr) -> NodeId {
        let y = c.add_fresh_individual(parent, DepSet::independent());
        c.add_edge(parent, role, y, DepSet::independent());
        y
    }

    #[test]
    fn merging_siblings_unites_their_concepts_and_differences_and_prunes_the_source() {
        let mut f = fixture();
        let (a, b) = (f.terms.class(ClassId(0)), f.terms.class(ClassId(1)));
        let (mut c, root) = f.completion();
        let (y, z) = (child(&mut c, root, R), child(&mut c, root, R));
        let (below_y, other) = (child(&mut c, y, S), child(&mut c, root, S));
        c.add_type(y, a, ds(&[1]));
        c.add_type(z, b, ds(&[2]));
        c.graph_mut().set_different(y, other, ds(&[4]));
        let mark = c.graph().mark();
        let before = c.graph().clone();

        c.merge_to(y, z, ds(&[3]));
        let g = c.graph();
        assert!(g.clash().is_none());
        assert_eq!(g.same(y), z);
        assert_eq!(g.node(y).merged_to(), Some(z));
        assert!(g.node(y).is_pruned() && g.node(below_y).is_pruned());
        assert!(!g.node(z).is_pruned());
        assert_eq!(g.node(z).depends(a), Some(&ds(&[1, 3])));
        assert_eq!(g.node(z).depends(b), Some(&ds(&[2])));
        assert_eq!(g.difference_dependency(z, other), Some(ds(&[3, 4])));
        assert!(!g.has_successor(root, y) && g.has_successor(root, z));
        assert_eq!(
            g.node(y).in_edges().len(),
            1,
            "the old edge stays for a restore"
        );

        c.graph_mut().restore(mark);
        assert_eq!(c.graph().node(y), before.node(y));
        assert_eq!(c.graph().node(root), before.node(root));
        assert_eq!(c.graph().node(z), before.node(z));
    }

    #[test]
    fn an_edge_to_a_child_of_another_node_goes_with_the_merged_node() {
        let f = fixture();
        let (mut c, root) = f.completion();
        let (y, z) = (child(&mut c, root, R), child(&mut c, root, R));
        let other = child(&mut c, root, S);
        let cousin = child(&mut c, other, S);
        c.add_edge(y, S, cousin, ds(&[1]));
        c.merge_to(y, z, ds(&[2]));
        let g = c.graph();
        assert!(!g.node(cousin).is_pruned());
        assert!(g.has_r_successor_node(&f.roles, z, S, cousin));
        assert!(!g.has_r_successor_node(&f.roles, cousin, S.inverse(), y));
    }

    #[test]
    fn merging_different_nodes_is_a_clash() {
        let f = fixture();
        let (mut c, root) = f.completion();
        let (y, z) = (child(&mut c, root, R), child(&mut c, root, R));
        c.graph_mut().set_different(y, z, ds(&[1]));
        c.merge_to(y, z, ds(&[2]));
        let clash = c.graph().clash().expect("clash");
        assert_eq!(clash.kind, ClashKind::Nominal(z));
        assert_eq!(clash.ds, ds(&[1, 2]));
        assert!(!c.graph().node(y).is_merged());
    }

    #[test]
    fn merging_a_child_into_its_parent_makes_a_self_loop() {
        let f = fixture();
        let (mut c, root) = f.completion();
        let x = child(&mut c, root, S);
        let y = child(&mut c, x, R);
        c.merge_to(y, x, ds(&[1]));
        let g = c.graph();
        assert!(g.node(y).is_pruned());
        assert!(g.has_r_successor_node(&f.roles, x, R, x), "x r x");
    }

    #[test]
    fn a_node_merged_into_a_distant_ancestor_gets_the_edge_the_right_way_round() {
        let f = fixture();
        let (mut c, root) = f.completion();
        let top = child(&mut c, root, S);
        let z = child(&mut c, top, S);
        let y = child(&mut c, z, R);
        // top -s-> z -r-> y: y merged into top, which already has z as a successor, so the
        // edge z -r-> y becomes top -r-> z read backwards.
        c.merge_to(y, top, ds(&[1]));
        let g = c.graph();
        assert!(g.has_r_successor_node(&f.roles, top, R.inverse(), z));
        assert!(!g.has_r_successor_node(&f.roles, z, R, top));
        assert!(!g.has_successor(z, y), "removed from z");
    }
}

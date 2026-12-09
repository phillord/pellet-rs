//! The queue of nodes that may need rules applied (Pellet `mayNeedExpanding`), with snapshots
//! that branches share.
//!
//! Every branch remembers the queue as it was when it opened. A dive can open hundreds of
//! thousands of branches without the queue changing between them (all at one node, one
//! disjunction after another), so copying the queue for each takes memory in proportion to the
//! depth times the number of nodes (6 GB in a second on `chain-dr/RBO.ofn`, TASK-371). A
//! snapshot is kept until the queue next changes, and the branches that open meanwhile share it.

use std::collections::VecDeque;
use std::sync::Arc;

use crate::tableau::graph::NodeId;

/// A queue of nodes, the next to expand first.
#[derive(Clone, Debug, Default)]
pub struct NodeQueue {
    nodes: VecDeque<NodeId>,
    /// A copy of `nodes` as they are now, if one was taken since they last changed.
    snapshot: Option<Arc<VecDeque<NodeId>>>,
}

impl NodeQueue {
    pub fn front(&self) -> Option<&NodeId> {
        self.nodes.front()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    pub fn pop_front(&mut self) {
        self.snapshot = None;
        self.nodes.pop_front();
    }

    pub fn push_front(&mut self, node: NodeId) {
        self.snapshot = None;
        self.nodes.push_front(node);
    }

    pub fn push_back(&mut self, node: NodeId) {
        self.snapshot = None;
        self.nodes.push_back(node);
    }

    pub fn extend(&mut self, nodes: impl IntoIterator<Item = NodeId>) {
        self.snapshot = None;
        self.nodes.extend(nodes);
    }

    pub fn retain(&mut self, keep: impl FnMut(&NodeId) -> bool) {
        self.snapshot = None;
        self.nodes.retain(keep);
    }

    /// Replace the queue by `nodes`.
    pub fn set(&mut self, nodes: VecDeque<NodeId>) {
        self.snapshot = None;
        self.nodes = nodes;
    }

    /// The queue as it is now, shared with the other snapshots taken since it last changed.
    pub fn snapshot(&mut self) -> Arc<VecDeque<NodeId>> {
        Arc::clone(
            self.snapshot
                .get_or_insert_with(|| Arc::new(self.nodes.clone())),
        )
    }

    /// Go back to a snapshot.
    pub fn restore(&mut self, snapshot: &Arc<VecDeque<NodeId>>) {
        self.nodes = (**snapshot).clone();
        self.snapshot = Some(Arc::clone(snapshot));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn queue(nodes: &[u32]) -> NodeQueue {
        let mut q = NodeQueue::default();
        q.extend(nodes.iter().map(|&n| NodeId(n)));
        q
    }

    #[test]
    fn snapshots_of_an_unchanged_queue_are_one_copy() {
        let mut q = queue(&[1, 2, 3]);
        let (a, b) = (q.snapshot(), q.snapshot());
        assert!(Arc::ptr_eq(&a, &b));
        q.pop_front();
        let c = q.snapshot();
        assert!(!Arc::ptr_eq(&a, &c));
        assert_eq!(a.len(), 3);
        assert_eq!(c.len(), 2);
    }

    #[test]
    fn every_change_makes_a_new_snapshot() {
        let changes: [fn(&mut NodeQueue); 5] = [
            |q| q.push_back(NodeId(4)),
            |q| q.push_front(NodeId(0)),
            |q| q.extend([NodeId(9)]),
            |q| q.retain(|n| n.0 != 2),
            |q| q.set(VecDeque::new()),
        ];
        let mut q = queue(&[1, 2, 3]);
        let mut last = q.snapshot();
        for change in changes {
            change(&mut q);
            let next = q.snapshot();
            assert!(!Arc::ptr_eq(&last, &next));
            assert_eq!(*next, q.nodes);
            last = next;
        }
    }

    #[test]
    fn restoring_goes_back_to_the_snapshot_and_shares_it() {
        let mut q = queue(&[1, 2, 3]);
        let snapshot = q.snapshot();
        q.pop_front();
        q.push_back(NodeId(7));
        q.restore(&snapshot);
        assert_eq!(q.front(), Some(&NodeId(1)));
        assert!(Arc::ptr_eq(&q.snapshot(), &snapshot));
    }
}

//! Taxonomy builders (Pellet `TaxonomyBuilder`, `POTaxonomyBuilder`, and the
//! plumbing of `CDOptimizedTaxonomyBuilder` that the EL classifier uses).
//!
//! [`TaxonomyBuilder`] is the interface a classifier implements.
//! [`PoTaxonomyBuilder`] inserts elements one at a time into a [`Taxonomy`],
//! asking a [`PartialOrder`] where each belongs; [`Subsumption`] and
//! [`SubsumptionOrder`] adapt a plain "is `a` subsumed by `b`" test to it.
//! [`BuilderBase`] holds the state shared by classifiers (class list,
//! taxonomy, progress monitor, reset).
//!
//! Not ported (pass 2 / TASK-24): the CD-optimised tableau-driven search,
//! told taxonomy and disjoints, and realisation.

use rustc_hash::FxHashSet as HashSet;
use std::collections::VecDeque;
use std::hash::Hash;

use super::{NodeId, Taxonomy};

/// Pellet's `PartialOrderRelation`, for `compare(a, b)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Order {
    /// `a` is strictly below `b`.
    Less,
    Equal,
    /// `a` is strictly above `b`.
    Greater,
    Incomparable,
}

/// A source of order information between elements.
pub trait PartialOrder<T> {
    fn compare(&mut self, a: &T, b: &T) -> Order;
}

/// A subsumption test: the only thing a told-subsumption stub, the EL
/// saturation or the tableau has to provide.
pub trait Subsumption<T> {
    /// Is `sub` subsumed by (a subclass of) `sup`?
    fn is_subsumed_by(&mut self, sub: &T, sup: &T) -> bool;
}

impl<T, F: FnMut(&T, &T) -> bool> Subsumption<T> for F {
    fn is_subsumed_by(&mut self, sub: &T, sup: &T) -> bool {
        self(sub, sup)
    }
}

/// Pellet's `SubsumptionComparator`: a [`PartialOrder`] from a [`Subsumption`].
#[derive(Debug)]
pub struct SubsumptionOrder<S>(pub S);

impl<T, S: Subsumption<T>> PartialOrder<T> for SubsumptionOrder<S> {
    fn compare(&mut self, a: &T, b: &T) -> Order {
        match (self.0.is_subsumed_by(a, b), self.0.is_subsumed_by(b, a)) {
            (true, true) => Order::Equal,
            (true, false) => Order::Less,
            (false, true) => Order::Greater,
            (false, false) => Order::Incomparable,
        }
    }
}

/// Progress reporting hook (Pellet `ProgressMonitor`, reduced to what
/// classification reports). All methods default to doing nothing.
pub trait ProgressMonitor {
    fn task_started(&mut self, _total: usize) {}
    fn progress(&mut self, _done: usize) {}
    fn task_finished(&mut self) {}
    fn is_canceled(&self) -> bool {
        false
    }
}

/// Pellet's `SilentProgressMonitor`.
#[derive(Debug, Default)]
pub struct SilentMonitor;

impl ProgressMonitor for SilentMonitor {}

/// The classification interface (Pellet `TaxonomyBuilder`, without
/// realisation, which arrives with the DL work).
pub trait TaxonomyBuilder<T> {
    /// Classify every class. Returns `false` if cancelled.
    fn classify(&mut self) -> bool;

    /// Classify one class into the taxonomy built so far.
    fn classify_one(&mut self, c: &T);

    /// The taxonomy built so far.
    fn taxonomy(&self) -> &Taxonomy<T>;
}

/// State common to classifiers (the fields `SimplifiedELClassifier` inherits
/// from `CDOptimizedTaxonomyBuilder`): the classes still to place, the
/// taxonomy under construction and the progress monitor.
pub struct BuilderBase<T> {
    classes: Vec<T>,
    taxonomy: Taxonomy<T>,
    monitor: Box<dyn ProgressMonitor>,
    top: T,
    bottom: T,
}

impl<T: Clone + Eq + Hash + Ord> BuilderBase<T> {
    /// A base for classes `classes` (excluding `top` and `bottom`).
    pub fn new(top: T, bottom: T, classes: Vec<T>) -> Self {
        BuilderBase {
            taxonomy: Taxonomy::new(top.clone(), bottom.clone()),
            classes,
            monitor: Box::new(SilentMonitor),
            top,
            bottom,
        }
    }

    /// Replace the monitor; `None` restores the silent one.
    pub fn set_monitor(&mut self, monitor: Option<Box<dyn ProgressMonitor>>) {
        self.monitor = monitor.unwrap_or_else(|| Box::new(SilentMonitor));
    }

    pub fn monitor(&mut self) -> &mut dyn ProgressMonitor {
        &mut *self.monitor
    }

    pub fn classes(&self) -> &[T] {
        &self.classes
    }

    pub fn taxonomy(&self) -> &Taxonomy<T> {
        &self.taxonomy
    }

    pub fn taxonomy_mut(&mut self) -> &mut Taxonomy<T> {
        &mut self.taxonomy
    }

    /// Discard the taxonomy built so far and start again with `classes`.
    pub fn reset(&mut self, classes: Vec<T>) {
        self.classes = classes;
        self.taxonomy = Taxonomy::new(self.top.clone(), self.bottom.clone());
    }
}

/// Pellet's `PartialOrderBuilder` plus `POTaxonomyBuilder`: builds a taxonomy
/// by inserting each class below its most specific subsumers and above its
/// most general subsumees, found by searching the taxonomy so far.
pub struct PoTaxonomyBuilder<T, O> {
    base: BuilderBase<T>,
    order: O,
}

impl<T: Clone + Eq + Hash + Ord, O: PartialOrder<T>> PoTaxonomyBuilder<T, O> {
    pub fn new(top: T, bottom: T, classes: Vec<T>, order: O) -> Self {
        PoTaxonomyBuilder {
            base: BuilderBase::new(top, bottom, classes),
            order,
        }
    }

    pub fn base_mut(&mut self) -> &mut BuilderBase<T> {
        &mut self.base
    }

    pub fn order_mut(&mut self) -> &mut O {
        &mut self.order
    }

    /// Insert `x`, or record it as equivalent to an element already there.
    /// Elements already in the taxonomy (top and bottom included) are skipped.
    fn insert(&mut self, x: &T) {
        if self.base.taxonomy.contains(x) {
            return;
        }
        let Some(parents) = self.search(x, Dir::Parents) else {
            return;
        };
        let Some(children) = self.search(x, Dir::Children) else {
            return;
        };
        self.base
            .taxonomy
            .add_node(vec![x.clone()], &parents, &children, false);
    }

    /// Representative names of the direct sub (or super) nodes of `node`.
    fn neighbours(&self, node: NodeId, dir: Dir) -> Vec<T> {
        let n = self.base.taxonomy.node(node);
        let ids = match dir {
            Dir::Parents => n.subs(),
            Dir::Children => n.supers(),
        };
        ids.iter()
            .map(|&i| self.base.taxonomy.node(i).name().clone())
            .collect()
    }

    /// Starting points of a search: the maximal elements for parents, the
    /// leaves (direct supers of bottom) for children.
    fn start(&self, dir: Dir) -> Vec<T> {
        let tax = &self.base.taxonomy;
        match dir {
            Dir::Parents => self.neighbours(tax.top(), Dir::Parents),
            Dir::Children => self.neighbours(tax.bottom(), Dir::Children),
        }
        .into_iter()
        .filter(|t| t != tax.node(tax.top()).name() && t != tax.node(tax.bottom()).name())
        .collect()
    }

    /// Breadth-first search for the elements closest to `x` from the
    /// `Parents` side (most specific subsumers) or `Children` side. `None` if
    /// `x` turned out equivalent to an existing element (now recorded).
    fn search(&mut self, x: &T, dir: Dir) -> Option<Vec<T>> {
        let mut found = Vec::new();
        let mut visited: HashSet<NodeId> = HashSet::default();
        let mut pending: VecDeque<(Option<T>, Vec<T>)> = VecDeque::new();
        pending.push_back((None, self.start(dir)));

        while let Some((candidate, from)) = pending.pop_front() {
            if let Some(c) = &candidate {
                let id = self.base.taxonomy.node_of(c).expect("candidate present");
                if !visited.insert(id) {
                    continue;
                }
            }
            let mut has_successors = false;
            for child in from {
                match (self.order.compare(x, &child), dir) {
                    (Order::Equal, _) => {
                        self.base.taxonomy.add_equivalent(&child, x.clone());
                        return None;
                    }
                    (Order::Less, Dir::Parents) | (Order::Greater, Dir::Children) => {
                        let id = self.base.taxonomy.node_of(&child).expect("present");
                        let next = self.neighbours(id, dir);
                        // Bottom (top) is not a candidate: it ends the search.
                        let tax = &self.base.taxonomy;
                        let next = next
                            .into_iter()
                            .filter(|t| t != tax.node(tax.bottom()).name())
                            .filter(|t| t != tax.node(tax.top()).name())
                            .collect();
                        pending.push_back((Some(child), next));
                        has_successors = true;
                    }
                    _ => {}
                }
            }
            if let (false, Some(c)) = (has_successors, candidate) {
                found.push(c);
            }
        }
        Some(found)
    }
}

#[derive(Clone, Copy)]
enum Dir {
    Parents,
    Children,
}

impl<T: Clone + Eq + Hash + Ord, O: PartialOrder<T>> TaxonomyBuilder<T>
    for PoTaxonomyBuilder<T, O>
{
    fn classify(&mut self) -> bool {
        let classes = self.base.classes.clone();
        self.base.monitor.task_started(classes.len());
        for (i, c) in classes.iter().enumerate() {
            if self.base.monitor.is_canceled() {
                return false;
            }
            self.insert(c);
            self.base.monitor.progress(i + 1);
        }
        self.base.monitor.task_finished();
        true
    }

    fn classify_one(&mut self, c: &T) {
        self.insert(c);
    }

    fn taxonomy(&self) -> &Taxonomy<T> {
        &self.base.taxonomy
    }
}

#[cfg(test)]
mod tests;

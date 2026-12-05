//! Saturation state per concept (Pellet `ConceptInfo`).
//!
//! Pellet gives each concept a `ConceptInfo` object that points at others.
//! Here the concepts live in one [`Concepts`] arena and refer to each other
//! by [`ConceptId`], so the edge updates that need two concepts at once
//! (`addSuccessor`) need no shared mutable references.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::idset::{self, IdSet};
use crate::terms::{RoleExpr, TermId};

/// Handle to a concept in a [`Concepts`] arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ConceptId(u32);

impl ConceptId {
    pub(super) fn index(self) -> usize {
        self.0 as usize
    }

    pub(super) fn from_index(i: usize) -> Self {
        ConceptId(u32::try_from(i).expect("more than u32::MAX concepts"))
    }
}

/// Edges labelled by a role, as `role -> concepts`.
type Edges = HashMap<RoleExpr, IdSet>;

/// What the completion rules need to know of a concept's term, so they need not read the term.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Shape {
    /// Neither an intersection nor an existential.
    #[default]
    Other,
    /// An intersection whose conjuncts are `conjuncts[start..start + len]` of the arena's pool.
    And { start: u32, len: u32 },
    /// `some(p, filler)`, with the concept of the filler.
    Some(RoleExpr, ConceptId),
}

#[derive(Debug)]
struct ConceptInfo {
    term: TermId,
    shape: Shape,
    super_classes: IdSet,
    /// The super classes that were not found by following other super classes
    /// (the rest of `super_classes` is their transitive closure).
    direct_super_classes: HashSet<ConceptId>,
    predecessors: HashMap<RoleExpr, HashSet<ConceptId>>,
    /// The same edges seen from the predecessor: composing edges needs them (complex roles), and
    /// they answer "is there already an edge from `pred`" from one small set, not from the
    /// predecessor sets of many different concepts.
    successors: Edges,
}

/// All concepts of one saturation run, one per distinct term.
///
/// A concept is its term's identity, so [`Concepts::intern`] is idempotent.
#[derive(Debug, Default)]
pub struct Concepts {
    infos: Vec<ConceptInfo>,
    /// The conjuncts of the intersections, each as a [`Shape::And`] range.
    conjuncts: Vec<ConceptId>,
    index: HashMap<TermId, ConceptId>,
}

impl Concepts {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.infos.len()
    }

    pub fn is_empty(&self) -> bool {
        self.infos.is_empty()
    }

    /// The concept for `term`, created if new.
    pub fn intern(&mut self, term: TermId) -> ConceptId {
        if let Some(&id) = self.index.get(&term) {
            return id;
        }
        let id = ConceptId(u32::try_from(self.infos.len()).expect("more than u32::MAX concepts"));
        self.infos.push(ConceptInfo {
            term,
            shape: Shape::Other,
            super_classes: IdSet::default(),
            direct_super_classes: HashSet::default(),
            predecessors: Default::default(),
            successors: Edges::default(),
        });
        self.index.insert(term, id);
        id
    }

    /// The shape of `c` (see [`Shape`]); `Other` until it is set.
    pub fn shape(&self, c: ConceptId) -> Shape {
        self.info(c).shape
    }

    /// Say that `c` is the intersection of `conjuncts`.
    pub fn set_conjuncts(&mut self, c: ConceptId, conjuncts: &[ConceptId]) {
        let start = u32::try_from(self.conjuncts.len()).expect("too many conjuncts");
        self.conjuncts.extend_from_slice(conjuncts);
        let len = conjuncts.len() as u32;
        self.info_mut(c).shape = Shape::And { start, len };
    }

    /// Say that `c` is `some(p, filler)`, with `filler` the concept of the filler.
    pub fn set_existential(&mut self, c: ConceptId, p: RoleExpr, filler: ConceptId) {
        self.info_mut(c).shape = Shape::Some(p, filler);
    }

    /// The `i`th conjunct of an intersection, as in [`Shape::And`] (`start + i`).
    pub fn conjunct(&self, i: u32) -> ConceptId {
        self.conjuncts[i as usize]
    }

    /// Make `term` another name for the existing concept `c`. Pellet does
    /// this when it rewrites an existential with its role's range: the
    /// original term and the rewritten one share one concept.
    pub fn alias(&mut self, term: TermId, c: ConceptId) {
        self.index.insert(term, c);
    }

    /// The concept for `term`, if one was created.
    pub fn find(&self, term: TermId) -> Option<ConceptId> {
        self.index.get(&term).copied()
    }

    pub fn term(&self, c: ConceptId) -> TermId {
        self.info(c).term
    }

    /// All concepts, in creation order.
    pub fn ids(&self) -> impl Iterator<Item = ConceptId> {
        (0..self.infos.len() as u32).map(ConceptId)
    }

    /// Record `sup` as a super class of `c` that follows from the super
    /// classes of another super class of `c`; false if it already was one.
    pub fn add_inherited_super_class(&mut self, c: ConceptId, sup: ConceptId) -> bool {
        self.info_mut(c).super_classes.insert(sup)
    }

    /// Record `sup` as a super class of `c` found by another rule, which the
    /// concepts below `c` do not yet get through `c`'s other super classes.
    /// False if it already was a super class (the rules for it have run or
    /// are queued).
    pub fn add_super_class(&mut self, c: ConceptId, sup: ConceptId) -> bool {
        let info = self.info_mut(c);
        info.direct_super_classes.insert(sup);
        info.super_classes.insert(sup)
    }

    pub fn has_super_class(&self, c: ConceptId, sup: ConceptId) -> bool {
        self.info(c).super_classes.contains(sup)
    }

    pub fn super_classes(&self, c: ConceptId) -> idset::Iter<'_> {
        self.info(c).super_classes.iter()
    }

    pub fn super_class_count(&self, c: ConceptId) -> usize {
        self.info(c).super_classes.len()
    }

    /// The super classes of `c` that were added with [`Concepts::add_super_class`]:
    /// all super classes of `c` follow from them and from the super classes
    /// of those, so these are all that need passing on to `c`'s subclasses.
    pub fn direct_super_classes(&self, c: ConceptId) -> impl Iterator<Item = ConceptId> + '_ {
        self.info(c).direct_super_classes.iter().copied()
    }

    /// Record the edge `pred -p-> succ`; false if it already existed.
    pub fn add_successor(&mut self, pred: ConceptId, p: RoleExpr, succ: ConceptId) -> bool {
        if !self
            .info_mut(succ)
            .predecessors
            .entry(p)
            .or_default()
            .insert(pred)
        {
            return false;
        }
        self.info_mut(pred)
            .successors
            .entry(p)
            .or_default()
            .insert(succ);
        true
    }

    /// Whether the edge `pred -p-> succ` exists.
    pub fn has_successor(&self, pred: ConceptId, p: RoleExpr, succ: ConceptId) -> bool {
        self.info(pred)
            .successors
            .get(&p)
            .is_some_and(|s| s.contains(succ))
    }

    /// Call `f` on the `p`-predecessors of `c` that have no `q`-edge to `succ`.
    pub fn predecessors_without_edge(
        &self,
        c: ConceptId,
        p: RoleExpr,
        q: RoleExpr,
        succ: ConceptId,
        f: impl FnMut(ConceptId),
    ) {
        let known = self.info(succ).predecessors.get(&q);
        self.predecessors(c, p)
            .filter(|pred| !known.is_some_and(|k| k.contains(pred)))
            .for_each(f);
    }

    /// Call `f` on the `p`-successors of `c` to which `pred` has no `q`-edge.
    pub fn successors_without_edge(
        &self,
        c: ConceptId,
        p: RoleExpr,
        pred: ConceptId,
        q: RoleExpr,
        mut f: impl FnMut(ConceptId),
    ) {
        let Some(successors) = self.info(c).successors.get(&p) else {
            return;
        };
        match self.info(pred).successors.get(&q) {
            Some(known) => successors.for_each_difference(known, f),
            None => successors.iter().for_each(&mut f),
        }
    }

    /// Record, and push onto `work`, the edges `pred -p-> s` for each super class `s` of `succ`
    /// that is not already an edge of `pred`.
    pub fn add_edges_to_supers(
        &mut self,
        pred: ConceptId,
        p: RoleExpr,
        succ: ConceptId,
        work: &mut Vec<(ConceptId, RoleExpr, ConceptId)>,
    ) {
        let start = work.len();
        let supers = &self.info(succ).super_classes;
        match self.info(pred).successors.get(&p) {
            Some(known) => supers.for_each_difference(known, |s| work.push((pred, p, s))),
            None => work.extend(supers.iter().map(|s| (pred, p, s))),
        }
        for &(pred, p, s) in &work[start..] {
            let fresh = self.add_successor(pred, p, s);
            debug_assert!(fresh);
        }
    }

    /// The `p`-predecessors of `c`.
    pub fn predecessors(&self, c: ConceptId, p: RoleExpr) -> impl Iterator<Item = ConceptId> + '_ {
        self.info(c)
            .predecessors
            .get(&p)
            .into_iter()
            .flatten()
            .copied()
    }

    /// Roles with at least one predecessor edge into `c`.
    pub fn predecessor_roles(&self, c: ConceptId) -> impl Iterator<Item = RoleExpr> + '_ {
        self.info(c).predecessors.keys().copied()
    }

    /// The `p`-successors of `c`.
    pub fn successors(&self, c: ConceptId, p: RoleExpr) -> impl Iterator<Item = ConceptId> + '_ {
        Self::edges(&self.info(c).successors, p)
    }

    /// Roles with at least one successor edge out of `c`.
    pub fn successor_roles(&self, c: ConceptId) -> impl Iterator<Item = RoleExpr> + '_ {
        self.info(c).successors.keys().copied()
    }

    fn edges(edges: &Edges, p: RoleExpr) -> impl Iterator<Item = ConceptId> + '_ {
        edges.get(&p).into_iter().flat_map(IdSet::iter)
    }

    fn info(&self, c: ConceptId) -> &ConceptInfo {
        &self.infos[c.0 as usize]
    }

    fn info_mut(&mut self, c: ConceptId) -> &mut ConceptInfo {
        &mut self.infos[c.0 as usize]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::terms::{ClassId, RoleId, Terms};

    const R: RoleExpr = RoleExpr::Named(RoleId(0));
    const S: RoleExpr = RoleExpr::Named(RoleId(1));

    fn three() -> (Concepts, [ConceptId; 3]) {
        let mut t = Terms::new();
        let mut cs = Concepts::new();
        let ids = [0, 1, 2].map(|i| {
            let term = t.class(ClassId(i));
            cs.intern(term)
        });
        (cs, ids)
    }

    #[test]
    fn intern_is_one_concept_per_term() {
        let mut t = Terms::new();
        let a = t.class(ClassId(0));
        let mut cs = Concepts::new();
        assert!(cs.is_empty());
        let ca = cs.intern(a);
        assert_eq!(ca, cs.intern(a));
        assert_eq!(cs.find(a), Some(ca));
        assert_eq!(cs.find(t.top()), None);
        let ct = cs.intern(t.top());
        assert_ne!(ca, ct);
        assert_eq!(cs.term(ca), a);
        assert_eq!(cs.len(), 2);
        assert_eq!(cs.ids().collect::<Vec<_>>(), [ca, ct]);
    }

    #[test]
    fn super_classes_report_novelty() {
        let (mut cs, [a, b, _]) = three();
        assert!(!cs.has_super_class(a, b));
        assert!(cs.add_super_class(a, b));
        assert!(!cs.add_super_class(a, b));
        assert!(cs.has_super_class(a, b));
        assert!(!cs.has_super_class(b, a));
        assert_eq!(cs.super_classes(a).collect::<Vec<_>>(), [b]);
    }

    #[test]
    fn successor_edges_are_recorded_both_ways() {
        let (mut cs, [a, b, c]) = three();
        assert!(cs.add_successor(a, R, b));
        assert!(!cs.add_successor(a, R, b));
        assert!(cs.add_successor(a, S, b));
        assert!(cs.add_successor(c, R, b));
        assert!(cs.has_successor(a, R, b));
        assert!(!cs.has_successor(b, R, a));
        assert_eq!(cs.successors(a, R).collect::<Vec<_>>(), [b]);
        assert_eq!(cs.successors(a, S).collect::<Vec<_>>(), [b]);
        let mut preds: Vec<_> = cs.predecessors(b, R).collect();
        preds.sort();
        assert_eq!(preds, [a, c]);
        let mut roles: Vec<_> = cs.predecessor_roles(b).collect();
        roles.sort();
        assert_eq!(roles, [R, S]);
        assert_eq!(cs.successor_roles(c).collect::<Vec<_>>(), [R]);
        assert_eq!(cs.predecessors(a, R).count(), 0);
    }

    #[test]
    fn edges_that_exist_are_left_out() {
        let (mut cs, [a, b, c]) = three();
        // b -R-> a and b -R-> c; a -S-> c.
        cs.add_successor(b, R, a);
        cs.add_successor(b, R, c);
        cs.add_successor(a, S, c);
        let mut succs = Vec::new();
        cs.successors_without_edge(b, R, a, S, |s| succs.push(s));
        assert_eq!(succs, [a]);
        // a, c -R-> b, of which only a has an S-edge to c.
        cs.add_successor(a, R, b);
        cs.add_successor(c, R, b);
        let mut preds = Vec::new();
        cs.predecessors_without_edge(b, R, S, c, |p| preds.push(p));
        assert_eq!(preds, [c]);
    }
}

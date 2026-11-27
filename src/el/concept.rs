//! Saturation state per concept (Pellet `ConceptInfo`).
//!
//! Pellet gives each concept a `ConceptInfo` object that points at others.
//! Here the concepts live in one [`Concepts`] arena and refer to each other
//! by [`ConceptId`], so the edge updates that need two concepts at once
//! (`addSuccessor`) need no shared mutable references.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::terms::{RoleExpr, TermId};

/// Handle to a concept in a [`Concepts`] arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ConceptId(u32);

/// Edges labelled by a role, as `role -> concepts`.
type Edges = HashMap<RoleExpr, HashSet<ConceptId>>;

#[derive(Debug)]
struct ConceptInfo {
    term: TermId,
    super_classes: HashSet<ConceptId>,
    /// The super classes that were not found by following other super classes
    /// (the rest of `super_classes` is their transitive closure).
    direct_super_classes: HashSet<ConceptId>,
    predecessors: Edges,
    /// Only kept when the arena stores successors (complex roles).
    successors: Option<Edges>,
}

/// All concepts of one saturation run, one per distinct term.
///
/// Successors are only recorded when asked for, as in Pellet: they are only
/// needed to compose edges for transitive roles and role chains. A concept is
/// its term's identity, so [`Concepts::intern`] is idempotent.
#[derive(Debug)]
pub struct Concepts {
    store_successors: bool,
    infos: Vec<ConceptInfo>,
    index: HashMap<TermId, ConceptId>,
}

impl Concepts {
    pub fn new(store_successors: bool) -> Self {
        Concepts {
            store_successors,
            infos: Vec::new(),
            index: HashMap::default(),
        }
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
            super_classes: HashSet::default(),
            direct_super_classes: HashSet::default(),
            predecessors: Edges::default(),
            successors: self.store_successors.then(Edges::default),
        });
        self.index.insert(term, id);
        id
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
        self.info(c).super_classes.contains(&sup)
    }

    pub fn super_classes(&self, c: ConceptId) -> impl Iterator<Item = ConceptId> + '_ {
        self.info(c).super_classes.iter().copied()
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
        if let Some(successors) = &mut self.info_mut(pred).successors {
            successors.entry(p).or_default().insert(succ);
        }
        true
    }

    /// Whether the edge `pred -p-> succ` exists (read from the predecessor
    /// side, so it is known even when successors are not stored).
    pub fn has_successor(&self, pred: ConceptId, p: RoleExpr, succ: ConceptId) -> bool {
        self.predecessors(succ, p).any(|x| x == pred)
    }

    /// The `p`-predecessors of `c`.
    pub fn predecessors(&self, c: ConceptId, p: RoleExpr) -> impl Iterator<Item = ConceptId> + '_ {
        Self::edges(&self.info(c).predecessors, p)
    }

    /// Roles with at least one predecessor edge into `c`.
    pub fn predecessor_roles(&self, c: ConceptId) -> impl Iterator<Item = RoleExpr> + '_ {
        self.info(c).predecessors.keys().copied()
    }

    /// The `p`-successors of `c`. Empty unless the arena stores successors.
    pub fn successors(&self, c: ConceptId, p: RoleExpr) -> impl Iterator<Item = ConceptId> + '_ {
        let edges = self.info(c).successors.as_ref();
        edges.into_iter().flat_map(move |e| Self::edges(e, p))
    }

    /// Roles with at least one successor edge out of `c`. Empty unless the
    /// arena stores successors.
    pub fn successor_roles(&self, c: ConceptId) -> impl Iterator<Item = RoleExpr> + '_ {
        let edges = self.info(c).successors.as_ref();
        edges.into_iter().flat_map(|e| e.keys().copied())
    }

    fn edges(edges: &Edges, p: RoleExpr) -> impl Iterator<Item = ConceptId> + '_ {
        edges.get(&p).into_iter().flatten().copied()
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

    fn three(store: bool) -> (Concepts, [ConceptId; 3]) {
        let mut t = Terms::new();
        let mut cs = Concepts::new(store);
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
        let mut cs = Concepts::new(false);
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
        let (mut cs, [a, b, _]) = three(false);
        assert!(!cs.has_super_class(a, b));
        assert!(cs.add_super_class(a, b));
        assert!(!cs.add_super_class(a, b));
        assert!(cs.has_super_class(a, b));
        assert!(!cs.has_super_class(b, a));
        assert_eq!(cs.super_classes(a).collect::<Vec<_>>(), [b]);
    }

    #[test]
    fn successor_edges_are_recorded_both_ways() {
        let (mut cs, [a, b, c]) = three(true);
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
    fn successors_are_not_kept_unless_asked() {
        let (mut cs, [a, b, _]) = three(false);
        assert!(cs.add_successor(a, R, b));
        assert!(cs.has_successor(a, R, b));
        assert_eq!(cs.predecessors(b, R).collect::<Vec<_>>(), [a]);
        assert_eq!(cs.successors(a, R).count(), 0);
        assert_eq!(cs.successor_roles(a).count(), 0);
    }
}

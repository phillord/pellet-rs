//! Tableau-driven classification (Pellet `CDOptimizedTaxonomyBuilder`): told information, the
//! top search and the marks that spare subsumption tests.
//!
//! [`classify`] places every named class in a [`Taxonomy`] one at a time, in the order of the
//! told subsumers (supers first). A class is placed by
//!
//! 1. a satisfiability test of the class and of its negation (so unsatisfiable classes go to
//!    bottom and classes equivalent to top to top),
//! 2. a top search: from top down through the nodes that subsume it, with the told subsumers
//!    marked as known subsumers and the told disjoints of the class and of its subsumers as
//!    known non-subsumers, and a mark on a node spreading to the neighbours it settles,
//! 3. when the top search ends in a single node, one test whether that node is subsumed by the
//!    class, which makes the two equivalent, and otherwise a bottom search (the mirror image
//!    from the leaves under the supers found), so the class is also put above the classes
//!    already placed that it subsumes.
//!
//! Subsumption is `kb.is_subclass_of`, the tableau (`sub and not(sup)` unsatisfiable). A class
//! that no axiom mentions (as a deprecated class usually is) goes straight under top, with no
//! search, and is never tested against another: it subsumes only what is unsatisfiable, and only
//! what always holds subsumes it. Pellet tests it like any other.
//!
//! With `useCD` (the default, see [`crate::Options::cd_classification`]) the classes are
//! flagged (`definition::concept_flags`) and placed in two phases: first the completely
//! defined, primitive and role-domain classes, the completely defined ones with no top search
//! (their position is that of their told subsumers) and the primitive ones with no bottom
//! search; then the rest with both. The order is the one the unfolded definitions give
//! (`definition::DefinitionOrder`). Fewer classes skip a search than in Pellet, which skips
//! some it needs (see `definition`). With `useCD` off every class is placed in that order with
//! both searches. Not ported: the told-subsumer explanations (tracing).

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::collections::{BTreeSet, VecDeque};

use horned_owl::model::ForIRI;

use super::definition::{concept_flags, edges_lead_back, ConceptFlag, DefinitionOrder};
use super::{NodeId, Taxonomy};
use crate::kb::KnowledgeBase;
use crate::reasoner::Unsupported;
use crate::tbox::Axiom;
use crate::terms::{Term, TermId};

/// Classify the named classes of `kb`: `None` if the ontology has no model, else the taxonomy
/// with `Top` and `Bottom` as its own top and bottom. `Err` for what the tableau has no rules
/// for. The individuals' types are found separately, by [`super::realise`].
pub fn classify<A: ForIRI>(
    kb: &mut KnowledgeBase<A>,
) -> Result<Option<Taxonomy<TermId>>, Unsupported> {
    if !kb.is_consistent()? {
        return Ok(None);
    }
    let (classes, unmentioned) = class_terms(kb);
    kb.ensure_prepared();
    let expressivity = kb.expressivity_for(None);
    // Pellet `reset`: CD classification needs no general axioms left and no nominals. Nor can
    // it be used when the ABox is part of each test (a nominal absorbed onto its individual is
    // in no term): a subsumption may then come from the individuals alone.
    let use_cd = kb.control().options().cd_classification
        && expressivity.nominals.is_empty()
        && !kb.abox_constrains_classes()
        && !kb.unfolds_top();
    let mut builder = Builder::new(kb, classes, use_cd);
    builder.edges_back = edges_lead_back(builder.kb, &expressivity);
    builder.unmentioned = unmentioned;
    builder.run()?;
    Ok(Some(builder.taxonomy))
}

/// The terms of the named classes, and those of them that no axiom mentions.
fn class_terms<A: ForIRI>(kb: &mut KnowledgeBase<A>) -> (Vec<TermId>, HashSet<TermId>) {
    // An axiom holds the terms of the classes it mentions, so a class without a term is in
    // none. Ask before `KnowledgeBase::class_terms` gives every class one.
    let mentioned: Vec<bool> = kb
        .classes()
        .map(|(c, _)| kb.terms.find_class(c).is_some())
        .collect();
    let classes = kb.class_terms();
    let unmentioned = classes
        .iter()
        .zip(mentioned)
        .filter_map(|(&t, mentioned)| (!mentioned).then_some(t))
        .collect();
    (classes, unmentioned)
}

/// How a mark spreads to the neighbours of a node.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Propagate {
    Up,
    Down,
    None,
}

/// Is `t` a name, in Pellet's sense (`ATermUtils.isPrimitive`: an atom, top and bottom included)?
fn is_primitive(kb_terms: &crate::terms::Terms, t: TermId) -> bool {
    matches!(kb_terms.get(t), Term::Top | Term::Bottom | Term::Class(_))
}

struct Builder<'a, A: ForIRI> {
    kb: &'a mut KnowledgeBase<A>,
    classes: Vec<TermId>,
    /// Told subsumers and equivalents, as a taxonomy of all the classes.
    told: Taxonomy<TermId>,
    /// `c` -> the classes `c` is told to be disjoint with.
    told_disjoints: HashMap<TermId, HashSet<TermId>>,
    /// `c` -> the classes of the union `c` is told to be equivalent to, or subsumed by.
    union_classes: std::collections::BTreeMap<TermId, Vec<TermId>>,
    taxonomy: Taxonomy<TermId>,
    use_cd: bool,
    /// [`edges_lead_back`].
    edges_back: bool,
    flags: HashMap<TermId, ConceptFlag>,
    /// The classes that no axiom mentions.
    unmentioned: HashSet<TermId>,
    /// The mark of each node of `taxonomy` (by node index): `Some(true)` is a known subsumer
    /// (or subsumee), `Some(false)` a known non-subsumer.
    marks: Vec<Option<bool>>,
    marked: Vec<NodeId>,
}

impl<'a, A: ForIRI> Builder<'a, A> {
    fn new(kb: &'a mut KnowledgeBase<A>, classes: Vec<TermId>, use_cd: bool) -> Self {
        let (top, bottom) = (kb.terms.top(), kb.terms.bottom());
        Builder {
            kb,
            classes,
            told: Taxonomy::new(top, bottom),
            told_disjoints: HashMap::default(),
            union_classes: Default::default(),
            taxonomy: Taxonomy::new(top, bottom),
            use_cd,
            edges_back: false,
            flags: HashMap::default(),
            unmentioned: HashSet::default(),
            marks: Vec::new(),
            marked: Vec::new(),
        }
    }

    fn run(&mut self) -> Result<(), Unsupported> {
        self.compute_told_information();
        let order = DefinitionOrder::new(self.kb, &self.classes, self.edges_back);
        // The order has top and bottom too, and each is counted as placed.
        self.kb.control().classes_to_place(order.order.len());
        let (phase_one, phase_two): (Vec<TermId>, Vec<TermId>) = if self.use_cd {
            self.flags = concept_flags(self.kb, &order, &self.told, self.edges_back);
            order
                .order
                .iter()
                .partition(|c| ConceptFlag::in_phase_one(self.flags.get(c).copied()))
        } else {
            (Vec::new(), order.order)
        };
        for (phase, require_top_search) in [(phase_one, false), (phase_two, true)] {
            for c in phase {
                self.classify(c, require_top_search)?;
                self.kb.control().class_placed();
            }
        }
        Ok(())
    }

    // Told information.

    fn compute_told_information(&mut self) {
        for c in self.classes.clone() {
            self.told.add_leaf(c);
        }
        // Pellet's told information reads the TBox's axioms, the derived ones included.
        let derived = self
            .kb
            .prepared
            .as_ref()
            .expect("prepared KB")
            .unfolder
            .derived_axioms();
        let axioms: Vec<Axiom> = self.kb.tbox.iter().chain(derived).cloned().collect();
        // The names in a conjunction are told only in negation normal form, where a complement
        // of a union is one.
        for axiom in axioms {
            match axiom {
                Axiom::SubClassOf { sub, sup } => {
                    let (sub, sup) = (self.kb.terms.nnf(sub), self.kb.terms.nnf(sup));
                    self.add_told_relation(sub, sup, false);
                }
                Axiom::EquivalentClasses(c1, c2) => {
                    let (c1, c2) = (self.kb.terms.nnf(c1), self.kb.terms.nnf(c2));
                    let terms = &self.kb.terms;
                    if !is_primitive(terms, c1) && is_primitive(terms, c2) {
                        self.add_told_relation(c2, c1, true);
                    } else {
                        self.add_told_relation(c1, c2, true);
                    }
                }
                Axiom::DisjointClasses(list) => {
                    let list: Vec<TermId> = list.iter().map(|&c| self.kb.terms.nnf(c)).collect();
                    for (i, &c1) in list.iter().enumerate() {
                        for &c2 in &list[i + 1..] {
                            self.add_disjoint_axiom(c1, c2);
                        }
                    }
                }
            }
        }
        // For a union class C = or(A, B), where A and B are both below D, C is below D too.
        for (c, disjuncts) in std::mem::take(&mut self.union_classes) {
            for d in self.told.compute_lca(&disjuncts).unwrap_or_default() {
                self.add_told_subsumer(c, d);
            }
        }
    }

    /// `c SubClassOf not(c2)`, and `c2 SubClassOf not(c)` if `c2` is a name (the way Pellet's
    /// TBox expands a disjointness).
    fn add_disjoint_axiom(&mut self, c1: TermId, c2: TermId) {
        let not_c2 = self.kb.terms.not(c2);
        self.add_told_relation(c1, not_c2, false);
        if is_primitive(&self.kb.terms, c2) {
            let not_c1 = self.kb.terms.not(c1);
            self.add_told_relation(c2, not_c1, false);
        }
    }

    /// Record what the axiom `c SubClassOf d` (or, if `equivalent`, `c EquivalentTo d`) says
    /// about names: told subsumers, equivalents, and disjoints.
    fn add_told_relation(&mut self, c: TermId, d: TermId, equivalent: bool) {
        if !equivalent && (c == self.kb.terms.bottom() || d == self.kb.terms.top()) {
            return;
        }
        if !is_primitive(&self.kb.terms, c) {
            if let Term::Or(disjuncts) = self.kb.terms.get(c).clone() {
                for &e in disjuncts.iter() {
                    self.add_told_relation(e, d, false);
                }
            }
        } else if is_primitive(&self.kb.terms, d) {
            if equivalent {
                self.add_told_equivalent(c, d);
            } else {
                self.add_told_subsumer(c, d);
            }
        } else {
            match self.kb.terms.get(d).clone() {
                Term::And(conjuncts) => {
                    for &e in conjuncts.iter() {
                        self.add_told_relation(c, e, false);
                    }
                }
                Term::Or(disjuncts) => {
                    let mut all_primitive = true;
                    for &e in disjuncts.iter() {
                        if is_primitive(&self.kb.terms, e) {
                            if equivalent {
                                self.add_told_subsumer(e, c);
                            }
                        } else {
                            all_primitive = false;
                        }
                    }
                    if all_primitive {
                        self.union_classes.insert(c, disjuncts.to_vec());
                    }
                }
                Term::Not(negated) if is_primitive(&self.kb.terms, negated) => {
                    // c SubClassOf not(negated): the two are disjoint
                    self.told_disjoints.entry(c).or_default().insert(negated);
                    self.told_disjoints.entry(negated).or_default().insert(c);
                }
                _ => {}
            }
        }
    }

    fn told_node(&self, c: TermId) -> NodeId {
        self.told
            .node_of(&c)
            .expect("every class is in the told taxonomy")
    }

    fn add_told_equivalent(&mut self, c: TermId, d: TermId) {
        let (cn, dn) = (self.told_node(c), self.told_node(d));
        if cn != dn {
            self.told.merge(cn, dn);
        }
    }

    fn add_told_subsumer(&mut self, c: TermId, d: TermId) {
        let (cn, dn) = (self.told_node(c), self.told_node(d));
        if cn == dn {
            return;
        }
        if cn == self.told.top() {
            self.told.merge(cn, dn);
        } else {
            self.told.add_super(&c, &d);
            self.told.remove_cycles(cn);
        }
    }

    // Marks.

    fn mark_of(&self, node: NodeId) -> Option<bool> {
        self.marks.get(node.0).copied().flatten()
    }

    fn set_mark(&mut self, node: NodeId, value: Option<bool>) {
        if self.marks.len() <= node.0 {
            self.marks.resize(node.0 + 1, None);
        }
        self.marks[node.0] = value;
    }

    fn clear_marks(&mut self) {
        for n in std::mem::take(&mut self.marked) {
            self.set_mark(n, None);
        }
    }

    /// Mark `node` (and, going `Up` to the supers or `Down` to the subs, all it reaches that
    /// is not marked yet) with `value`. Whether `node` was newly marked; the bottom node is
    /// never marked this way. A node already marked the other way is an error.
    fn mark(
        &mut self,
        node: NodeId,
        value: bool,
        propagate: Propagate,
    ) -> Result<bool, Unsupported> {
        let mut first = None;
        let mut pending = vec![node];
        while let Some(n) = pending.pop() {
            let newly = if n == self.taxonomy.bottom() {
                true
            } else if let Some(old) = self.mark_of(n) {
                if old != value {
                    return Err(Unsupported::new(format!(
                        "inconsistent classification result for {:?}: {old} and {value}",
                        self.taxonomy.node(n).name()
                    )));
                }
                false
            } else {
                self.set_mark(n, Some(value));
                self.marked.push(n);
                true
            };
            first.get_or_insert(newly);
            if newly && n != self.taxonomy.bottom() {
                let node = self.taxonomy.node(n);
                match propagate {
                    Propagate::Up => pending.extend(node.supers()),
                    Propagate::Down => pending.extend(node.subs()),
                    Propagate::None => {}
                }
            }
        }
        Ok(first.expect("one node was marked"))
    }

    /// Mark the told subsumers of `c` as subsumers, as far as they are in the taxonomy.
    fn mark_told_subsumers(&mut self, c: TermId) -> Result<(), Unsupported> {
        self.mark_told(c, true, Propagate::Up)
    }

    /// Mark the told subsumees of `c` with `value`, as far as they are in the taxonomy.
    fn mark_told_subsumeds(&mut self, c: TermId, value: bool) -> Result<(), Unsupported> {
        self.mark_told(c, value, Propagate::Down)
    }

    /// Walk the told taxonomy from `c` up or down, marking the nodes the taxonomy has. A node
    /// that already has the mark ends the walk on that path.
    fn mark_told(
        &mut self,
        c: TermId,
        value: bool,
        propagate: Propagate,
    ) -> Result<(), Unsupported> {
        let mut seen = HashSet::from_iter([c]);
        let mut pending = vec![c];
        while let Some(t) = pending.pop() {
            if let Some(node) = self.taxonomy.node_of(&t) {
                if !self.mark(node, value, propagate)? {
                    continue;
                }
            }
            if self.told.contains(&t) {
                let next = match propagate {
                    Propagate::Up => self.told.flattened_supers(&t, true),
                    _ => self.told.flattened_subs(&t, true),
                };
                pending.extend(next.into_iter().filter(|&n| seen.insert(n)));
            }
        }
        Ok(())
    }

    /// For a top search: the classes disjoint with `c`, with a told super of `c`, or with a
    /// super of it in the taxonomy, are not subsumers.
    fn mark_told_disjoints(&mut self, c: TermId) -> Result<(), Unsupported> {
        let mut related = BTreeSet::from([c]);
        if self.taxonomy.contains(&c) {
            related.extend(self.taxonomy.flattened_supers(&c, false));
        }
        if self.told.contains(&c) {
            related.extend(self.told.flattened_supers(&c, false));
        }
        let disjoints: BTreeSet<TermId> = related
            .iter()
            .filter_map(|a| self.told_disjoints.get(a))
            .flatten()
            .copied()
            .collect();
        for d in disjoints {
            if let Some(node) = self.taxonomy.node_of(&d) {
                self.mark(node, false, Propagate::None)?;
            }
        }
        Ok(())
    }

    // Subsumption tests.

    /// Does `sup` subsume `sub`, by the tableau?
    fn subsumes(&mut self, sup: TermId, sub: TermId) -> Result<bool, Unsupported> {
        self.kb.is_subclass_of(sub, sup)
    }

    /// The supers of `node` (`top_down`) or its subs.
    fn relatives(&self, node: NodeId, top_down: bool) -> Vec<NodeId> {
        let node = self.taxonomy.node(node);
        let ids = if top_down { node.supers() } else { node.subs() };
        ids.iter().copied().collect()
    }

    /// Is `node` a subsumer of `c` (`top_down`) or subsumed by it? The mark if the node has
    /// one, else a test, but first any mark of a relative on the way (a non-subsumer's
    /// supers and a non-subsumee's subs are not subsumers either) settles it.
    fn sub_check_with_cache(
        &mut self,
        node: NodeId,
        c: TermId,
        top_down: bool,
    ) -> Result<bool, Unsupported> {
        // `c` is satisfiable and not equivalent to top, or it would not be searched for.
        if self.taxonomy.node(node).is_isolated() {
            return Ok(false);
        }
        crate::prof::count(&crate::prof::QUERIES, 1);
        if let Some(m) = self.mark_of(node) {
            crate::prof::count(&crate::prof::QUERY_MARKED, 1);
            return Ok(m);
        }
        crate::prof::count(&crate::prof::QUERY_WALKS, 1);
        let others = self.relatives(node, top_down);
        if others.len() > 1 {
            // the nodes reached, each with the node it was reached from
            let mut visited: HashMap<NodeId, Option<NodeId>> = HashMap::from_iter([(node, None)]);
            let mut to_visit: VecDeque<(NodeId, NodeId)> =
                others.into_iter().map(|n| (n, node)).collect();
            let mut queued: HashSet<NodeId> = to_visit.iter().map(|&(n, _)| n).collect();
            while let Some((relative, reached_from)) = to_visit.pop_front() {
                queued.remove(&relative);
                match self.mark_of(relative) {
                    Some(false) => {
                        let mut path = Some(reached_from);
                        while let Some(n) = path {
                            self.mark(n, false, Propagate::None)?;
                            path = visited[&n];
                        }
                        return Ok(false);
                    }
                    None => {
                        for n in self.relatives(relative, top_down) {
                            if !visited.contains_key(&n) && queued.insert(n) {
                                to_visit.push_back((n, relative));
                            }
                        }
                    }
                    Some(true) => {}
                }
                visited.insert(relative, Some(reached_from));
            }
        }
        crate::prof::count(&crate::prof::QUERY_TESTS, 1);
        let name = *self.taxonomy.node(node).name();
        let result = if top_down {
            self.subsumes(name, c)?
        } else {
            self.subsumes(c, name)?
        };
        self.mark(node, result, Propagate::None)?;
        Ok(result)
    }

    // Placing a class.

    /// Put `c` in the taxonomy if the tests of its satisfiability and of its negation's say it
    /// is bottom or top. The node `c` is in, if it is.
    fn check_satisfiability(&mut self, c: TermId) -> Result<Option<NodeId>, Unsupported> {
        if !self.kb.is_satisfiable(c)? {
            self.taxonomy.add_equivalent(&self.kb.terms.bottom(), c);
        }
        let not_c = self.kb.terms.not(c);
        if !self.kb.is_satisfiable(not_c)? && !self.taxonomy.contains(&c) {
            self.taxonomy.add_equivalent(&self.kb.terms.top(), c);
        }
        Ok(self.taxonomy.node_of(&c))
    }

    fn classify(&mut self, c: TermId, require_top_search: bool) -> Result<NodeId, Unsupported> {
        if let Some(node) = self.taxonomy.node_of(&c) {
            return Ok(node);
        }
        if let Some(node) = self.check_satisfiability(c)? {
            return Ok(node);
        }
        if self.unmentioned.contains(&c) {
            return Ok(self.taxonomy.add_isolated_node(c));
        }
        self.clear_marks();
        let flag = self.flags.get(&c).copied().unwrap_or(ConceptFlag::Other);
        let skip_top_search =
            !require_top_search && self.use_cd && flag == ConceptFlag::CompletelyDefined;
        let (supers, skip_bottom_search) = if skip_top_search {
            (self.cd_supers(c)?, true)
        } else {
            let skip_bottom = self.use_cd
                && matches!(
                    flag,
                    ConceptFlag::Primitive | ConceptFlag::CompletelyDefined
                );
            (self.top_search(c)?, skip_bottom)
        };
        let subs = if skip_bottom_search {
            vec![self.taxonomy.bottom()]
        } else {
            if let [only] = supers[..] {
                // One super that c is also a super of: c is equivalent to it.
                let sup = *self.taxonomy.node(only).name();
                if self.subsumes(c, sup)? {
                    self.taxonomy.add_equivalent(&sup, c);
                    return Ok(only);
                }
            }
            self.bottom_search(c, &supers)?
        };
        let names = |b: &Self, nodes: &[NodeId]| -> Vec<TermId> {
            nodes.iter().map(|&n| *b.taxonomy.node(n).name()).collect()
        };
        let (sup_names, sub_names) = (names(self, &supers), names(self, &subs));
        let node = self
            .taxonomy
            .add_node(vec![c], &sup_names, &sub_names, false);
        // The told equivalents of c go in the node too.
        let told = self.told.node(self.told_node(c)).equivalents().to_vec();
        for eq in told {
            if !self.taxonomy.contains(&eq) {
                self.taxonomy.add_equivalent(&c, eq);
            }
        }
        Ok(node)
    }

    /// The supers of a completely defined class: its told subsumers already in the taxonomy
    /// that are not above another of them (top if there are none).
    fn cd_supers(&mut self, c: TermId) -> Result<Vec<NodeId>, Unsupported> {
        let told_top = self.told.top();
        let defs: Vec<NodeId> = self
            .told
            .node(self.told_node(c))
            .supers()
            .iter()
            .copied()
            .filter(|&d| d != told_top)
            .collect();
        // a told subsumer that is not placed (a tautological definition) counts as top
        let placed: Vec<NodeId> = defs
            .iter()
            .filter_map(|&d| self.taxonomy.node_of(self.told.node(d).name()))
            .collect();
        let mut supers = Vec::new();
        if let [only] = defs[..] {
            supers.extend(self.taxonomy.node_of(self.told.node(only).name()));
        } else {
            for &candidate in &placed {
                let ancestors: Vec<NodeId> = self
                    .taxonomy
                    .node(candidate)
                    .supers()
                    .iter()
                    .copied()
                    .collect();
                for ancestor in ancestors {
                    self.mark(ancestor, true, Propagate::Up)?;
                }
            }
            for n in placed {
                // Told subsumers the tableau found equivalent share a node: list it once.
                if self.mark_of(n).is_none() && !supers.contains(&n) {
                    supers.push(n);
                }
            }
        }
        if supers.is_empty() {
            supers.push(self.taxonomy.top());
        }
        Ok(supers)
    }

    fn top_search(&mut self, c: TermId) -> Result<Vec<NodeId>, Unsupported> {
        let (top, bottom) = (self.taxonomy.top(), self.taxonomy.bottom());
        self.mark(top, true, Propagate::None)?;
        // Set without being recorded, so `clear_marks` leaves it.
        self.set_mark(bottom, Some(false));
        self.mark_told_subsumers(c)?;
        self.mark_told_disjoints(c)?;
        let mut supers = Vec::new();
        self.search(true, c, top, &mut HashSet::default(), &mut supers)?;
        Ok(supers)
    }

    /// The most general nodes `c` subsumes, below `supers`: the bottom node if none.
    fn bottom_search(&mut self, c: TermId, supers: &[NodeId]) -> Result<Vec<NodeId>, Unsupported> {
        let bottom = self.taxonomy.bottom();
        // A sub of `c` is under every super of `c`: start from the leaves under all of them.
        let mut search_from: Option<BTreeSet<NodeId>> = None;
        for &sup in supers {
            let mut leaves = BTreeSet::new();
            self.collect_leaves(sup, &mut leaves);
            search_from = Some(match search_from {
                Some(so_far) => so_far.intersection(&leaves).copied().collect(),
                None => leaves,
            });
        }
        let search_from = search_from.unwrap_or_default();
        if search_from.is_empty() {
            return Ok(vec![bottom]);
        }
        crate::prof::count(&crate::prof::BOTTOM_SEARCHES, 1);
        crate::prof::count(&crate::prof::BOTTOM_LEAVES, search_from.len() as u64);
        self.clear_marks();
        let top = self.taxonomy.top();
        self.mark(top, false, Propagate::None)?;
        self.set_mark(bottom, Some(true));
        self.mark_told_subsumeds(c, true)?;
        for &sup in supers {
            self.mark(sup, false, Propagate::None)?;
        }
        let mut subs = Vec::new();
        let mut visited = HashSet::default();
        for n in search_from {
            if self.sub_check_with_cache(n, c, false)? {
                self.search(false, c, n, &mut visited, &mut subs)?;
            }
        }
        if subs.is_empty() {
            subs.push(bottom);
        }
        Ok(subs)
    }

    /// The leaves (nodes with only bottom below) at or under `node`.
    fn collect_leaves(&self, node: NodeId, leaves: &mut BTreeSet<NodeId>) {
        let bottom = self.taxonomy.bottom();
        let is_leaf = |n: NodeId| self.taxonomy.node(n).subs() == &BTreeSet::from([bottom]);
        let mut seen = HashSet::from_iter([node]);
        let mut pending = vec![node];
        while let Some(n) = pending.pop() {
            for &sub in self.taxonomy.node(n).subs() {
                if is_leaf(sub) {
                    leaves.insert(sub);
                } else if seen.insert(sub) {
                    pending.push(sub);
                }
            }
        }
    }

    /// Walk from `x` towards the subs (`top_search`, over the subsumers of `c`) or the supers
    /// (over the nodes `c` subsumes), depth first, and collect in `result` the nodes where
    /// the walk cannot go on.
    fn search(
        &mut self,
        top_search: bool,
        c: TermId,
        x: NodeId,
        visited: &mut HashSet<NodeId>,
        result: &mut Vec<NodeId>,
    ) -> Result<(), Unsupported> {
        // each frame: the candidates that passed the test, and how many were walked
        let mut stack: Vec<(Vec<NodeId>, usize)> = Vec::new();
        self.enter(top_search, c, x, visited, result, &mut stack)?;
        while let Some((possible, walked)) = stack.last_mut() {
            let Some(&y) = possible.get(*walked) else {
                stack.pop();
                continue;
            };
            *walked += 1;
            if !visited.contains(&y) {
                self.enter(top_search, c, y, visited, result, &mut stack)?;
            }
        }
        Ok(())
    }

    /// Visit `x` in a search: it is a result if none of its relatives passes the test,
    /// else the passing relatives are pushed to be walked.
    fn enter(
        &mut self,
        top_search: bool,
        c: TermId,
        x: NodeId,
        visited: &mut HashSet<NodeId>,
        result: &mut Vec<NodeId>,
        stack: &mut Vec<(Vec<NodeId>, usize)>,
    ) -> Result<(), Unsupported> {
        visited.insert(x);
        let mut possible = Vec::new();
        for n in self.relatives(x, !top_search) {
            if self.sub_check_with_cache(n, c, top_search)? {
                possible.push(n);
            }
        }
        if possible.is_empty() {
            result.push(x);
        } else {
            stack.push((possible, 0));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;

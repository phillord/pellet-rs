//! Concept caches and pseudo-models (Pellet `tableau/cache`: `ConceptCache`, `ConceptCacheLRU`,
//! `AbstractConceptCache`, `CachedNode`, `CachedConceptNode`, `CachedConstantNode`).
//!
//! The cache maps a concept to what a satisfiability test found out about it: unsatisfiable
//! (and so its negation is `Top`), satisfiable without a model (incomplete), or a pseudo-model,
//! the root of the completion graph with its types, edges and their dependency sets. Two
//! pseudo-models can be tested for a clash without a tableau ([`merge::is_mergable`]), which is
//! what makes `A subClassOf B` cheap once `A` and `not B` have been tested, and the strategy
//! stops expanding a node whose label is a concept with a cached answer ([`safety`] says when
//! that is safe).
//!
//! Differences from Pellet, none visible in an answer:
//! - A concept is keyed by the sorted set of its conjuncts ([`Key`]) rather than by an `and`
//!   term, since the term arena cannot grow during a test; the same set is the same concept.
//! - `ConceptCacheLRU` keeps named classes and their negations (`primitive`) for good and the
//!   rest in an LRU map of at most [`DEFAULT_MAX_SIZE`] entries (`MAX_ANONYMOUS_CACHE`); the LRU
//!   here evicts the oldest tenth when full instead of one entry at a time.
//! - Nominals: nothing about named individuals (`checkNominalEdges` over root nominals,
//!   independence of a node merged into a nominal, disjoint-property neighbours, `different`
//!   individuals) is ported, so the caches are not used when the ontology has a nominal. Pellet's `CacheSafetyAlwaysSafe` and `Never` are `Safety::Always` and `Never`.

use rustc_hash::FxHashMap as HashMap;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::tableau::depset::DepSet;
use crate::tableau::graph::{Graph, NodeId};
use crate::terms::{RoleExpr, Term, TermId, Terms};

pub mod merge;
pub mod safety;

pub use merge::{is_known_subclass_of, is_mergable, Env};
pub use safety::Safety;

/// `PelletOptions.MAX_ANONYMOUS_CACHE`.
pub const DEFAULT_MAX_SIZE: usize = 20_000;

/// A concept as the cache sees it: its conjuncts, sorted and without repeats (one element for a
/// concept that is not a conjunction).
pub type Key = Box<[TermId]>;

/// The key of `c`: the operands of a conjunction, else `c` itself.
pub fn key_of(terms: &Terms, c: TermId) -> Key {
    match terms.get(c) {
        Term::And(operands) => {
            let mut ids = operands.to_vec();
            ids.sort_unstable();
            ids.into_boxed_slice()
        }
        _ => Box::new([c]),
    }
}

/// The key of a set of conjuncts given in any order; no operand is a conjunction.
pub fn key_of_set(mut ids: Vec<TermId>) -> Key {
    ids.sort_unstable();
    ids.dedup();
    ids.into_boxed_slice()
}

/// An edge of a cached node: the role and which node is at the other end (an id of the graph
/// the node was cached from, only good for telling neighbours apart).
#[derive(Clone, Debug)]
pub struct CachedEdge {
    pub role: RoleExpr,
    pub neighbor: NodeId,
    pub ds: DepSet,
}

/// The types of a cached node: its concepts, sorted, each with whether it holds without
/// depending on a branch (the merge test asks nothing more of a dependency set). A sorted slice
/// is much smaller than a hash map holding a dependency set per type. (Interning equal slices
/// across models saved nothing on the small ontologies measured, TASK-190.) Each element is one
/// `u32`, the term id above the independence bit, so that the slice sorts by term: GO caches 78
/// million types.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TypeSet(Box<[u32]>);

/// The concept of a packed element of a [`TypeSet`] and whether it is independent.
fn unpack(packed: u32) -> (TermId, bool) {
    (TermId::from_index(packed >> 1), packed & 1 != 0)
}

impl TypeSet {
    /// The set of these types, in any order and without repeats.
    pub fn new(types: Vec<(TermId, bool)>) -> Self {
        let mut packed: Box<[u32]> = types
            .iter()
            .map(|&(c, independent)| c.index() << 1 | u32::from(independent))
            .collect();
        packed.sort_unstable();
        TypeSet(packed)
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Whether `c` is a type and, if so, whether it is independent of every branch.
    pub fn get(&self, c: TermId) -> Option<bool> {
        self.0
            .binary_search_by_key(&c.index(), |&p| p >> 1)
            .ok()
            .map(|i| unpack(self.0[i]).1)
    }

    /// The types with whether each is independent, in increasing order.
    pub fn iter(&self) -> impl Iterator<Item = (TermId, bool)> + '_ {
        self.0.iter().map(|&p| unpack(p))
    }

    pub fn keys(&self) -> impl Iterator<Item = TermId> + '_ {
        self.iter().map(|(c, _)| c)
    }
}

/// The pseudo-model of a satisfiable concept (Pellet `CachedConceptNode`): the root of the
/// completion graph that showed it satisfiable.
#[derive(Clone, Debug)]
pub struct Model {
    pub types: TypeSet,
    pub out_edges: Vec<CachedEdge>,
    pub in_edges: Vec<CachedEdge>,
    /// Cached without any dependency on a non-deterministic branch of a merge (always, until
    /// nominals exist).
    pub independent: bool,
}

/// What is known about a concept (Pellet `CachedNode`).
#[derive(Clone, Debug)]
pub enum CachedNode {
    /// The negation of an unsatisfiable concept.
    Top,
    /// An unsatisfiable concept.
    Bottom,
    /// Known satisfiable, no model (`CachedConstantNode.INCOMPLETE`).
    Satisfiable,
    Model(Model),
}

impl CachedNode {
    pub fn is_top(&self) -> bool {
        matches!(self, CachedNode::Top)
    }

    pub fn is_bottom(&self) -> bool {
        matches!(self, CachedNode::Bottom)
    }

    /// Everything but a bare `Satisfiable` carries all the information there is.
    pub fn is_complete(&self) -> bool {
        !matches!(self, CachedNode::Satisfiable)
    }

    pub fn is_independent(&self) -> bool {
        match self {
            CachedNode::Model(m) => m.independent,
            _ => true,
        }
    }

    pub fn model(&self) -> Option<&Model> {
        match self {
            CachedNode::Model(m) => Some(m),
            _ => None,
        }
    }

    /// The pseudo-model of the root `root` of a clash-free completion graph (Pellet
    /// `CachedConceptNode` constructor). A root that was merged into another node is cached as
    /// that node. Disjunctions are left out of the types: the merge test looks for a concept and
    /// its negation (a disjunction's is a conjunction of negated disjuncts, which the label
    /// holds as separate types, as it does the disjunct chosen) and a disjunction is no
    /// universal or maximum restriction, so it tells the test nothing the other types do not.
    /// An ontology whose general axioms are disjunctions (GO) puts thousands in every label.
    pub fn from_graph(terms: &Terms, graph: &Graph, root: NodeId) -> CachedNode {
        let independent = graph.merge_dependency(root, true).is_independent();
        let node = graph.node(graph.same(root));
        let copy = |edges: &[crate::tableau::graph::EdgeId], out: bool| {
            edges
                .iter()
                .map(|&e| {
                    let e = graph.edge(e);
                    CachedEdge {
                        role: e.role,
                        neighbor: if out { e.to } else { e.from },
                        ds: e.ds.clone(),
                    }
                })
                .collect()
        };
        let model = Model {
            types: TypeSet::new(
                node.label()
                    .types()
                    .filter(|&c| !matches!(terms.get(c), Term::Or(_)))
                    .map(|c| (c, node.dependency(c).is_independent()))
                    .collect(),
            ),
            out_edges: copy(node.out_edges(), true),
            in_edges: copy(node.in_edges(), false),
            independent,
        };
        if crate::prof::is_on() {
            use std::sync::atomic::Ordering::Relaxed;
            crate::prof::MODELS.fetch_add(1, Relaxed);
            crate::prof::MODEL_TYPES.fetch_add(model.types.len() as u64, Relaxed);
            crate::prof::MODEL_EDGES.fetch_add(
                (model.out_edges.len() + model.in_edges.len()) as u64,
                Relaxed,
            );
        }
        CachedNode::Model(model)
    }
}

/// A cache entry and when it was last used. The time is an atomic so that a lookup takes `&self`
/// (and so hands out a reference to the node, with no reference count to take) and the cache
/// stays `Sync`; relaxed, as one thread uses a cache at a time.
struct Entry {
    node: CachedNode,
    used: AtomicU64,
}

/// The concept cache of one knowledge base state (Pellet `ConceptCacheLRU`).
pub struct ConceptCache {
    primitive: HashMap<Key, Entry>,
    other: HashMap<Key, Entry>,
    max_size: usize,
    clock: AtomicU64,
}

impl std::fmt::Debug for ConceptCache {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "[Cache size: {},{}]",
            self.primitive.len(),
            self.other.len()
        )
    }
}

impl Default for ConceptCache {
    fn default() -> Self {
        Self::new(DEFAULT_MAX_SIZE)
    }
}

/// A named class or its negation: kept for good.
fn is_primitive_or_negated(terms: &Terms, key: &[TermId]) -> bool {
    match key {
        [c] => match terms.get(*c) {
            Term::Class(_) => true,
            Term::Not(inner) => matches!(terms.get(*inner), Term::Class(_)),
            _ => false,
        },
        _ => false,
    }
}

impl ConceptCache {
    pub fn new(max_size: usize) -> Self {
        ConceptCache {
            primitive: HashMap::default(),
            other: HashMap::default(),
            max_size,
            clock: AtomicU64::new(0),
        }
    }

    pub fn len(&self) -> usize {
        self.primitive.len() + self.other.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The cached node of `key`, counted as used.
    pub fn get(&self, key: &[TermId]) -> Option<&CachedNode> {
        let clock = self.clock.load(Ordering::Relaxed) + 1;
        self.clock.store(clock, Ordering::Relaxed);
        let entry = self.primitive.get(key).or_else(|| self.other.get(key))?;
        entry.used.store(clock, Ordering::Relaxed);
        Some(&entry.node)
    }

    /// The cached node of the concept `c`, counted as used; looks up without making a [`Key`]
    /// unless `c` is a conjunction.
    pub fn get_concept(&self, terms: &Terms, c: TermId) -> Option<&CachedNode> {
        match terms.get(c) {
            Term::And(_) => self.get(&key_of(terms, c)),
            _ => self.get(&[c]),
        }
    }

    /// Whether `key` is satisfiable, if known (Pellet `getSat`).
    pub fn get_sat(&self, key: &[TermId]) -> Option<bool> {
        self.get(key).map(|n| !n.is_bottom())
    }

    /// Cache `node` for `key`, replacing what was there.
    pub fn put(&mut self, terms: &Terms, key: Key, node: CachedNode) {
        let clock = self.clock.load(Ordering::Relaxed) + 1;
        self.clock.store(clock, Ordering::Relaxed);
        let entry = Entry {
            node,
            used: AtomicU64::new(clock),
        };
        if is_primitive_or_negated(terms, &key) {
            self.primitive.insert(key, entry);
        } else {
            self.other.insert(key, entry);
            if self.other.len() > self.max_size {
                self.evict();
            }
        }
    }

    /// Drop the least recently used tenth of the entries that are not named classes.
    fn evict(&mut self) {
        let mut used: Vec<u64> = self
            .other
            .values()
            .map(|e| e.used.load(Ordering::Relaxed))
            .collect();
        used.sort_unstable();
        let cut = used[(used.len() / 10).max(1) - 1];
        self.other
            .retain(|_, e| e.used.load(Ordering::Relaxed) > cut);
    }

    /// Record that `key` is (un)satisfiable without a model (Pellet `putSat`). An unsatisfiable
    /// concept also makes its negation `Top`, when the arena has the negation. False if `key`
    /// was already known.
    pub fn put_sat(&mut self, terms: &Terms, key: &[TermId], satisfiable: bool) -> bool {
        if let Some(known) = self.get_sat(key) {
            debug_assert_eq!(known, satisfiable, "caching inconsistent results");
            return false;
        }
        let key: Key = key.into();
        if satisfiable {
            self.put(terms, key, CachedNode::Satisfiable);
        } else {
            let negation = negation_key(terms, &key);
            self.put(terms, key, CachedNode::Bottom);
            if let Some(negation) = negation {
                self.put(terms, negation, CachedNode::Top);
            }
        }
        true
    }
}

/// The key of the negation of the concept `key`, if the arena has it.
fn negation_key(terms: &Terms, key: &[TermId]) -> Option<Key> {
    let concept = match key {
        [c] => *c,
        _ => terms.find_and(key)?,
    };
    terms.find_complement(concept).map(|n| key_of(terms, n))
}

#[cfg(test)]
mod tests;

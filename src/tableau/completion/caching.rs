//! The concept cache inside the strategy (Pellet `EmptySRIQStrategy`: `isCachedSat`,
//! `addCacheSat`, and the caching half of `restore`).
//!
//! Before a node is expanded its label, as a concept, is looked up: a satisfiable concept stops
//! the expansion of the node (its subtree is not needed), an unsatisfiable one is a clash. A
//! concept with no answer is remembered with the node. When the whole graph is clash-free each
//! remembered concept is satisfiable; when a restore throws away the node where the clash was
//! found, that node's concept is unsatisfiable.

use rustc_hash::FxHashMap as HashMap;

use crate::tableau::cache::merge::{is_mergable, Env};
use crate::tableau::cache::{CachedNode, ConceptCache, Key, Safety};
use crate::tableau::clash::Clash;
use crate::tableau::completion::rule::lazy;
use crate::tableau::completion::strategy::Completion;
use crate::tableau::depset::DepSet;
use crate::tableau::graph::NodeId;
use crate::tableau::label::Bucket;
use crate::taxonomy::Bool;
use crate::terms::{Term, TermId, Terms};

/// The cache a test reads and writes, the safety check for its expressivity, and the concept
/// each node was expanded with when it had no cached answer (Pellet `cachedNodes`).
pub struct Caching<'a> {
    pub cache: &'a mut ConceptCache,
    pub safety: Safety,
    nodes: HashMap<NodeId, Key>,
    /// Room for the concept of the node being looked at, kept to save an allocation per node.
    scratch: Vec<TermId>,
}

impl<'a> Caching<'a> {
    pub fn new(cache: &'a mut ConceptCache, safety: Safety) -> Self {
        Caching {
            cache,
            safety,
            nodes: HashMap::default(),
            scratch: Vec::new(),
        }
    }
}

impl Completion<'_> {
    /// Stop expanding `x` if the cache knows its concept (Pellet `expand`, first part): true if
    /// it did, by emptying `x` from the queue (satisfiable) or by a clash (unsatisfiable).
    pub(super) fn expand_from_cache(&mut self, x: NodeId) -> bool {
        let node = self.graph.node(x);
        if self.caching.is_none() || !node.is_live() {
            return false;
        }
        let known = self.cached_sat(x, true);
        self.graph.set_cache_cut(x, known == Some(true));
        match known {
            Some(true) => {
                self.queue.pop_front();
            }
            Some(false) => {
                let mut key = Vec::new();
                self.fill_node_key(x, &mut key);
                let core = self.unsat_core(&key);
                let node = self.graph.node(x);
                let ds = core
                    .iter()
                    .fold(DepSet::empty(), |ds, &c| ds.union(&node.dependency(c)));
                self.graph.set_clash(Clash::unexplained(x, ds));
            }
            None => return false,
        }
        true
    }

    /// Whether `x` is not to be expanded because the cache says its concept is satisfiable.
    pub(super) fn is_satisfiable_by_cache(&mut self, x: NodeId) -> bool {
        let sat = self.cached_sat(x, false) == Some(true);
        // A cut node that has since gained concepts the cache does not know is expanded in
        // full, and a node expanded in full can block again (funcinv-262: the chain it cut
        // never stopped growing).
        self.graph.set_cache_cut(x, sat);
        sat
    }

    /// The types of `x` that make the cached concept `key` unsatisfiable: the clash depends on
    /// these alone, where Pellet takes all of `key`.
    fn unsat_core(&mut self, key: &[TermId]) -> Vec<TermId> {
        let env = Env {
            terms: self.terms,
            roles: self.roles,
            unfolder: self.unfolder,
        };
        let Some(caching) = self.caching.as_mut() else {
            return key.to_vec();
        };
        unsat_core_of_concept(caching.cache, env, key)
    }

    /// Put in `key` the concept of `x`: the conjunction of what its label has (Pellet
    /// `createConcept`), sorted and without repeats, `Top` if it has nothing else. The negated
    /// self restrictions, which are in no bucket, are part of it: without them a node was taken
    /// for satisfiable by what the rest of its label is (TASK-347).
    fn fill_node_key(&self, x: NodeId, key: &mut Vec<TermId>) {
        let label = self.graph.node(x).label();
        key.clear();
        for &b in Bucket::ALL.iter().filter(|&&b| b != Bucket::Nom) {
            key.extend(label.bucket(b).iter().filter(|&&c| c != self.terms.top()));
        }
        if self.terms.has_self_restrictions() {
            key.extend(label.types().filter(|&c| match self.terms.get(c) {
                Term::Not(inner) => matches!(self.terms.get(*inner), Term::SelfRestriction(_)),
                _ => false,
            }));
        }
        if key.is_empty() {
            key.push(self.terms.top());
        }
        key.sort_unstable();
        key.dedup();
    }

    /// The cached satisfiability of the concept of `x`, if it is known and safe to use for `x`
    /// (Pellet `isCachedSat(Individual)`); with `record`, a concept with no answer is kept to be
    /// cached when the test ends.
    fn cached_sat(&mut self, x: NodeId, record: bool) -> Option<bool> {
        self.graph.node(x).parent()?;
        let mut key = std::mem::take(&mut self.caching.as_mut()?.scratch);
        self.fill_node_key(x, &mut key);
        let sat = self.cached_sat_of_key(x, &key, record);
        self.caching.as_mut()?.scratch = key;
        sat
    }

    fn cached_sat_of_key(&mut self, x: NodeId, key: &[TermId], record: bool) -> Option<bool> {
        let env = Env {
            terms: self.terms,
            roles: self.roles,
            unfolder: self.unfolder,
        };
        // A node a marker may cross to or from is expanded whatever the cache says (see
        // `lazy::may_cross`); an unsatisfiable answer holds anyway.
        let lazy_edge = lazy::may_cross(&self.graph, self.roles.lazy_rules(), x);
        let caching = self.caching.as_mut()?;
        let Some(sat) = cached_sat_of_concept(caching.cache, env, key) else {
            if record && caching.safety.records_node_concepts() {
                caching.nodes.insert(x, key.into());
            }
            return None;
        };
        if record {
            // An earlier expansion of `x` may have left a smaller concept: it is not what `x`
            // is expanded with now, and `x` is not remembered for a concept that is known.
            caching.nodes.remove(&x);
        }
        caching
            .safety
            .is_safe(caching.cache, self.terms, self.roles, &self.graph, x, key)
            .then_some(sat)
            .filter(|&sat| !(sat && lazy_edge))
    }

    /// Every concept remembered for a node is satisfiable: the graph is clash-free (Pellet
    /// `complete`, last part).
    pub(super) fn cache_satisfiable_concepts(&mut self) {
        let Some(caching) = self.caching.as_mut() else {
            return;
        };
        // `IndividualIterator` skips the pruned nodes, those merged into others included.
        let keys: Vec<Key> = caching
            .nodes
            .iter()
            .filter(|(&n, _)| !self.graph.node(n).is_pruned())
            .map(|(_, key)| key.clone())
            .collect();
        for key in keys {
            add_cache_sat(caching.cache, self.terms, &key);
        }
    }

    /// Whether the clash at `n` can be blamed on the concept `n` was expanded with. It cannot if
    /// the parent has universal or number restrictions: a universal adds its filler to `n`, and a
    /// maximum can merge a sibling into `n`, after the concept was looked up and remembered, and
    /// the clash can be theirs (`gold-standard/sat-repros/cache-unsat-parent-universal.ofn`).
    /// Ask before the restore, which takes the labels back.
    pub(crate) fn clash_is_of_own_concept(&self, n: NodeId) -> bool {
        self.graph.node(n).parent().is_none_or(|p| {
            let label = self.graph.node(p).label();
            label.bucket(Bucket::All).is_empty() && label.bucket(Bucket::Max).is_empty()
        })
    }

    /// The graph was restored: forget the concepts of the nodes it removed, and cache as
    /// unsatisfiable the one of the node where the clash was found if that was removed and the
    /// clash was its own (Pellet `restore`). `clash_node` is where the clash was; the nodes from
    /// `kept` on are gone.
    pub(crate) fn forget_cached_nodes(
        &mut self,
        clash_node: Option<NodeId>,
        own_clash: bool,
        kept: usize,
    ) {
        let Some(caching) = self.caching.as_mut() else {
            return;
        };
        if caching.nodes.is_empty() {
            return;
        }
        // Not with lazy rules: the clash can then be at a node whose concept is not at fault,
        // one that a neighbour's class (arriving after the node was expanded) gave a type, and
        // the cache would call the concept unsatisfiable (random `alc` ontology 228 of seed 14).
        // Still needed after TASK-215: without it a cached run misses an unsatisfiable class
        // (`sat-repros/lazy-domain-cache-keeps-unsat.ofn`, TASK-217).
        let unsatisfiable = clash_node
            .filter(|n| {
                own_clash
                    && n.0 as usize >= kept
                    && matches!(caching.safety, Safety::Always)
                    && self.roles.lazy_rules().is_empty()
            })
            .and_then(|n| caching.nodes.get(&n).cloned());
        // A node that survives may have lost types the restore took back, ones added after the
        // concept was remembered (a universal sent down by a branch that was then given up): the
        // concept is not what the node now holds, and its subtree may no longer need it to be
        // satisfiable (`sat-repros/cache-subsumption-differs-alc29456.ofn`, TASK-255).
        let graph = &self.graph;
        caching.nodes.retain(|&n, key| {
            (n.0 as usize) < kept && Some(n) != clash_node && {
                let label = graph.node(n).label();
                key.iter().all(|&c| label.contains(c))
            }
        });
        if let Some(key) = unsatisfiable {
            caching.cache.put_sat(self.terms, &key, false);
        }
    }
}

/// `isCachedSat(ATermAppl)`: the answer for a concept, from its own entry or, for a
/// conjunction, from whether the models of its (at most two, non-trivial) conjuncts merge.
pub fn cached_sat_of_concept(
    cache: &mut ConceptCache,
    env: Env<'_>,
    key: &[TermId],
) -> Option<bool> {
    if let Some(sat) = cache.get_sat(key) {
        return Some(sat);
    }
    if key.len() < 2 {
        return None;
    }
    let mut models: Vec<&CachedNode> = Vec::new();
    let mut sat = None;
    for &d in key.iter() {
        match cache.get(&[d]) {
            Some(node) if node.is_complete() => match node {
                CachedNode::Bottom => {
                    sat = Some(Bool::False);
                    break;
                }
                CachedNode::Top => {}
                _ if models.len() < 2 => models.push(node),
                // more than two models cannot be checked
                _ => return None,
            },
            // no complete information about a conjunct
            _ => return None,
        }
    }
    let sat = sat.unwrap_or_else(|| match models.as_slice() {
        [] | [_] => Bool::True,
        [a, b] => is_mergable(env, a, b),
        _ => unreachable!("at most two models are kept"),
    });
    let sat = match sat {
        Bool::True => true,
        Bool::False => false,
        Bool::Unknown => return None,
    };
    cache.put_sat(env.terms, key, sat);
    Some(sat)
}

/// The conjuncts of the unsatisfiable concept `key` that are enough to make it so (see
/// `Completion::unsat_core`): each conjunct is dropped in turn if what is left is still known to
/// be unsatisfiable, by an entry of its own or by a conjunct or two conjuncts that cannot merge.
fn unsat_core_of_concept(cache: &mut ConceptCache, env: Env<'_>, key: &[TermId]) -> Vec<TermId> {
    let mut core = key.to_vec();
    let mut i = 0;
    while core.len() > 1 && i < core.len() {
        let mut rest = core.clone();
        rest.remove(i);
        if cached_sat_of_concept(cache, env, &rest) == Some(false) {
            core = rest;
        } else {
            i += 1;
        }
    }
    core
}

/// `addCacheSat`: the concept and, for a conjunction, each conjunct are satisfiable.
fn add_cache_sat(cache: &mut ConceptCache, terms: &Terms, key: &[TermId]) {
    if !cache.put_sat(terms, key, true) {
        return;
    }
    if key.len() > 1 {
        for &d in key.iter() {
            add_cache_sat(cache, terms, &[d]);
        }
    }
}

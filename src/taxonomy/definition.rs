//! What `CDOptimizedTaxonomyBuilder` works out before it places any class: the definition order
//! (Pellet `JGraphBasedDefinitionOrder`) and the concept flags that let the "completely
//! defined" (CD) classes skip searches.
//!
//! A search skipped must lose nothing, and Pellet's rules for it do (TASK-344, TASK-347):
//! [`super::closure`] says why the ones skipped here lose nothing.
//!
//! The definition order lists every class after the classes its unfolded definition uses
//! (primitives found by [`find_primitives`]), so a definition is classified once what it
//! mentions is in the taxonomy. A cycle of definitions is collapsed into one vertex and its
//! members are listed together. Ties are broken by term id (Pellet uses the hash code of
//! the class name; TASK-175).

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use horned_owl::model::ForIRI;

use super::closure::{find_primitives, Closures};
use super::Taxonomy;
use crate::expressivity::Expressivity;
use crate::kb::KnowledgeBase;
use crate::terms::{Term, TermId, Terms};

/// Pellet's `ConceptFlag`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ConceptFlag {
    /// Defined only by primitives, negated primitives and universal restrictions, and its told
    /// subsumers settle where it goes.
    CompletelyDefined,
    /// A told-primitive class (no bottom search needed).
    Primitive,
    /// Has an equivalence definition, a cyclic definition or told equivalents.
    NonPrimitive,
    /// A primitive class with a told subsumer that is non-primitive.
    NonPrimitiveTa,
    /// Mentioned in a role domain.
    Other,
}

impl ConceptFlag {
    /// Classes of this flag go in phase 1 of the CD classification (no top search needed).
    pub(super) fn in_phase_one(flag: Option<Self>) -> bool {
        matches!(
            flag,
            Some(Self::CompletelyDefined | Self::Primitive | Self::Other)
        )
    }
}

/// The classes in the order they are to be placed, and which of them are cyclically defined.
pub(super) struct DefinitionOrder {
    pub(super) order: Vec<TermId>,
    cyclic: HashSet<TermId>,
}

impl DefinitionOrder {
    /// The order for `classes` (named classes of `kb`, neither top nor bottom): top, then the
    /// classes, then bottom. `kb` must be prepared; `edges_back` is [`edges_lead_back`] (then
    /// restrictions count as uses too).
    pub(super) fn new<A: ForIRI>(
        kb: &KnowledgeBase<A>,
        classes: &[TermId],
        edges_back: bool,
    ) -> Self {
        let prepared = kb.prepared.as_ref().expect("prepared KB");
        let index: HashMap<TermId, usize> =
            classes.iter().enumerate().map(|(i, &c)| (c, i)).collect();
        let mut graph = Graph::new(classes.len());
        for (i, &c) in classes.iter().enumerate() {
            for unfolded in prepared.unfolder.unfold(&kb.terms, c) {
                let mut used = HashSet::default();
                find_primitives(&kb.terms, unfolded, !edges_back, true, &mut used);
                for u in used {
                    if let Some(&j) = index.get(&u) {
                        graph.add_edge(i, j);
                    }
                }
            }
        }
        let key = |i: usize| classes[i];
        let mut cyclic = HashSet::default();
        let mut equivalents: HashMap<usize, Vec<usize>> = HashMap::default();
        for scc in graph.strongly_connected_components() {
            if scc.len() > 1 {
                cyclic.extend(scc.iter().map(|&i| classes[i]));
                // Pellet keeps whichever member its hash set yields first; the smallest term id
                // is a stable choice.
                let rep = *scc.iter().min_by_key(|&&i| key(i)).expect("non-empty");
                let others: Vec<usize> = scc.into_iter().filter(|&i| i != rep).collect();
                graph.collapse(rep, &others);
                equivalents.insert(rep, others);
            }
        }
        let mut order = vec![kb.terms.top()];
        for i in graph.sorted(key) {
            let mut group = vec![i];
            group.extend(equivalents.remove(&i).unwrap_or_default());
            group.sort_by_key(|&j| key(j));
            order.extend(group.into_iter().map(|j| classes[j]));
        }
        order.push(kb.terms.bottom());
        DefinitionOrder { order, cyclic }
    }

    pub(super) fn is_cyclic(&self, c: TermId) -> bool {
        self.cyclic.contains(&c)
    }
}

/// Whether what a restriction's filler says can come back to the node with the restriction:
/// with inverse roles ([`Expressivity::edges_go_up`]), and with self loops, which
/// `ObjectHasSelf` and reflexive roles (the top role among them) make. Pellet counts only the
/// inverses (TASK-344). `kb` must be prepared.
pub(super) fn edges_lead_back<A: ForIRI>(
    kb: &KnowledgeBase<A>,
    expressivity: &Expressivity,
) -> bool {
    let prepared = kb.prepared.as_ref().expect("prepared KB");
    expressivity.edges_go_up(&prepared.roles)
        || kb.terms.has_self_restrictions()
        || !prepared.roles.entailed_reflexive_roles().is_empty()
}

/// A directed graph over `0..n` that can drop vertices.
struct Graph {
    out: Vec<HashSet<usize>>,
    incoming: Vec<HashSet<usize>>,
    removed: Vec<bool>,
}

impl Graph {
    fn new(n: usize) -> Self {
        Graph {
            out: vec![HashSet::default(); n],
            incoming: vec![HashSet::default(); n],
            removed: vec![false; n],
        }
    }

    /// A class that uses itself adds no edge and is not cyclic: Pellet's
    /// `JGraphBasedDefinitionOrder.addUses` skips `c == usedByC`, and only components of more
    /// than one class count as cycles.
    fn add_edge(&mut self, from: usize, to: usize) {
        if from != to {
            self.out[from].insert(to);
            self.incoming[to].insert(from);
        }
    }

    /// Strongly connected components (Tarjan, iterative: definition chains can be long).
    fn strongly_connected_components(&self) -> Vec<Vec<usize>> {
        let n = self.out.len();
        let mut index = vec![usize::MAX; n];
        let mut low = vec![0; n];
        let mut on_stack = vec![false; n];
        let mut stack = Vec::new();
        let mut result = Vec::new();
        let mut next = 0;
        for root in 0..n {
            if index[root] != usize::MAX {
                continue;
            }
            // frames: the vertex and the successors still to look at
            let mut frames = vec![(root, self.sorted_out(root))];
            index[root] = next;
            low[root] = next;
            next += 1;
            stack.push(root);
            on_stack[root] = true;
            while let Some((v, successors)) = frames.last_mut() {
                let v = *v;
                if let Some(w) = successors.pop() {
                    if index[w] == usize::MAX {
                        index[w] = next;
                        low[w] = next;
                        next += 1;
                        stack.push(w);
                        on_stack[w] = true;
                        frames.push((w, self.sorted_out(w)));
                    } else if on_stack[w] {
                        low[v] = low[v].min(index[w]);
                    }
                } else {
                    frames.pop();
                    if let Some(&(parent, _)) = frames.last() {
                        low[parent] = low[parent].min(low[v]);
                    }
                    if low[v] == index[v] {
                        let mut component = Vec::new();
                        while let Some(w) = stack.pop() {
                            on_stack[w] = false;
                            component.push(w);
                            if w == v {
                                break;
                            }
                        }
                        result.push(component);
                    }
                }
            }
        }
        result
    }

    fn sorted_out(&self, v: usize) -> Vec<usize> {
        let mut out: Vec<usize> = self.out[v].iter().copied().collect();
        out.sort_unstable();
        out
    }

    /// Merge `others` into `rep`: their edges go to `rep` (none to itself), they are removed.
    fn collapse(&mut self, rep: usize, others: &[usize]) {
        for &node in others {
            for from in std::mem::take(&mut self.incoming[node]) {
                self.out[from].remove(&node);
                if from != rep && !others.contains(&from) {
                    self.add_edge(from, rep);
                }
            }
            for to in std::mem::take(&mut self.out[node]) {
                self.incoming[to].remove(&node);
                if to != rep && !others.contains(&to) {
                    self.add_edge(rep, to);
                }
            }
            self.removed[node] = true;
        }
    }

    /// The vertices, each after those it has an edge to; of those ready, the smallest `key`
    /// first (Pellet `destructiveTopologocialSort`). The graph must be acyclic.
    fn sorted<K: Ord>(&self, key: impl Fn(usize) -> K) -> Vec<usize> {
        let mut pending: BinaryHeap<Reverse<(K, usize)>> = BinaryHeap::new();
        let mut degree: Vec<usize> = self.out.iter().map(HashSet::len).collect();
        for v in (0..self.out.len()).filter(|&v| !self.removed[v]) {
            if degree[v] == 0 {
                pending.push(Reverse((key(v), v)));
            }
        }
        let mut sorted = Vec::new();
        while let Some(Reverse((_, v))) = pending.pop() {
            sorted.push(v);
            for &source in &self.incoming[v] {
                degree[source] -= 1;
                if degree[source] == 0 {
                    pending.push(Reverse((key(source), source)));
                }
            }
        }
        sorted
    }
}

/// `ATermUtils.isPrimitive`, for what a definition can mention: a class or top.
fn is_name(terms: &Terms, t: TermId) -> bool {
    matches!(terms.get(t), Term::Top | Term::Class(_))
}

/// Is the unfolding `desc` one a completely defined class may have (Pellet `isCDDesc`): names,
/// negated names, universal restrictions and conjunctions of those.
fn is_cd_desc(terms: &Terms, desc: TermId) -> bool {
    match terms.get(desc) {
        Term::Top | Term::Class(_) | Term::All(..) | Term::AllChain(..) => true,
        Term::Not(arg) => is_name(terms, *arg),
        Term::And(args) => args.iter().all(|&a| is_cd_desc(terms, a)),
        _ => false,
    }
}

/// Pellet `computeConceptFlags`: the flag of each class in `order`, from the role domains, the
/// unfolded definitions and the told taxonomy.
pub(super) fn concept_flags<A: ForIRI>(
    kb: &KnowledgeBase<A>,
    order: &DefinitionOrder,
    told: &Taxonomy<TermId>,
    edges_back: bool,
) -> HashMap<TermId, ConceptFlag> {
    let prepared = kb.prepared.as_ref().expect("prepared KB");
    let terms = &kb.terms;
    let mut flags: HashMap<TermId, ConceptFlag> = HashMap::default();

    // A class in a role domain is complex (the domain makes edges add to its instances). So is
    // a class the unfolding of a negated name leads to, and whatever the definitions of those
    // lead to.
    let closures = Closures::new(
        terms,
        &prepared.unfolder,
        &prepared.roles,
        &prepared.ranges,
        edges_back,
    );
    for c in closures.reached() {
        flags.insert(c, ConceptFlag::Other);
    }

    let unfolder = &prepared.unfolder;
    for &c in &order.order {
        if c == terms.top() || c == terms.bottom() {
            continue;
        }
        if !unfolder.is_primitive(terms, c)
            || order.is_cyclic(c)
            || !told.equivalents(&c).is_empty()
        {
            flags.insert(c, ConceptFlag::NonPrimitive);
            for unfolded in unfolder.unfold(terms, c) {
                let mut used = HashSet::default();
                find_primitives(terms, unfolded, false, false, &mut used);
                for d in used {
                    if matches!(flags.get(&d), None | Some(ConceptFlag::CompletelyDefined)) {
                        flags.insert(d, ConceptFlag::Primitive);
                    }
                }
            }
            continue;
        }
        let told_supers = told.flattened_supers(&c, true);
        if told_supers.iter().any(|s| {
            matches!(
                flags.get(s),
                Some(ConceptFlag::NonPrimitive | ConceptFlag::NonPrimitiveTa)
            )
        }) {
            flags.insert(c, ConceptFlag::NonPrimitiveTa);
            continue;
        }
        // It may have appeared in a non-primitive definition, or in a domain.
        if flags.contains_key(&c) {
            continue;
        }
        let completely_defined = unfolder.unfold(terms, c).all(|d| is_cd_desc(terms, d))
            && closures.parts_are_independent(c);
        flags.insert(
            c,
            if completely_defined {
                ConceptFlag::CompletelyDefined
            } else {
                ConceptFlag::Primitive
            },
        );
    }
    flags
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kb::load::load;
    use crate::test_support::parse_ofn;

    /// Order and flags of the classes of `body`, by short name.
    fn order_and_flags(body: &str) -> (Vec<String>, Vec<(String, ConceptFlag)>) {
        let loaded = load(&parse_ofn(body));
        let mut kb = loaded.kb;
        kb.ensure_prepared();
        let ids: Vec<_> = kb.classes().map(|(c, _)| c).collect();
        let classes: Vec<_> = ids.iter().map(|&c| kb.terms.class(c)).collect();
        let expressivity = kb.expressivity_for(None);
        let edges_back = edges_lead_back(&kb, &expressivity);
        let order = DefinitionOrder::new(&kb, &classes, edges_back);
        let mut told = Taxonomy::new(kb.terms.top(), kb.terms.bottom());
        classes.iter().for_each(|&c| {
            told.add_leaf(c);
        });
        let flags = concept_flags(&kb, &order, &told, edges_back);
        let name = |t: TermId| match kb.terms.get(t) {
            Term::Top => "Thing".to_string(),
            Term::Bottom => "Nothing".to_string(),
            Term::Class(c) => kb
                .class_iri(*c)
                .to_string()
                .replace("http://example.org/t#", ""),
            other => panic!("{other:?}"),
        };
        let names = order.order.iter().map(|&t| name(t)).collect();
        let mut flags: Vec<_> = flags.into_iter().map(|(t, f)| (name(t), f)).collect();
        flags.sort_by(|a, b| a.0.cmp(&b.0));
        (names, flags)
    }

    #[test]
    fn definitions_come_before_their_users_and_cycles_are_grouped() {
        let (order, flags) = order_and_flags(
            "EquivalentClasses(:A ObjectIntersectionOf(:B :C)) EquivalentClasses(:B :D) \
             SubClassOf(:E :G) SubClassOf(:G :E) SubClassOf(:F :A)",
        );
        let at = |n: &str| order.iter().position(|x| x == n).unwrap();
        assert_eq!(order.first().map(String::as_str), Some("Thing"));
        assert_eq!(order.last().map(String::as_str), Some("Nothing"));
        assert!(at("B") < at("A") && at("C") < at("A") && at("B") < at("D"));
        let flag = |n: &str| flags.iter().find(|f| f.0 == n).map(|f| f.1);
        // E and G define each other (cyclic), A and B have definitions: non-primitive, and what
        // their definitions mention is primitive; F is primitive below a non-primitive.
        assert_eq!(flag("E"), Some(ConceptFlag::NonPrimitive));
        assert_eq!(flag("G"), Some(ConceptFlag::NonPrimitive));
        assert!(at("E").abs_diff(at("G")) == 1, "a cycle is listed together");
        assert_eq!(flag("A"), Some(ConceptFlag::NonPrimitive));
        assert_eq!(flag("C"), Some(ConceptFlag::Primitive));
        // B and D are equivalent: whichever the operand order makes the definition is non-primitive.
        assert_ne!(flag("B"), flag("D"));
    }

    #[test]
    fn domain_classes_and_completely_defined_classes() {
        let (_, flags) = order_and_flags(
            "ObjectPropertyDomain(:r :P) SubClassOf(:P :Q) SubClassOf(:X ObjectAllValuesFrom(:r :Q)) \
             SubClassOf(:Y ObjectSomeValuesFrom(:r :Q)) SubClassOf(:Z ObjectComplementOf(:Q))",
        );
        let flag = |n: &str| flags.iter().find(|f| f.0 == n).map(|f| f.1);
        assert_eq!(flag("P"), Some(ConceptFlag::Other));
        assert_eq!(flag("X"), Some(ConceptFlag::CompletelyDefined));
        assert_eq!(flag("Z"), Some(ConceptFlag::CompletelyDefined));
        assert_eq!(flag("Y"), Some(ConceptFlag::Primitive));
    }
}

//! The pigeonhole check of a `HasKey` over one data property ([`DataKey`]): named instances of
//! the class that must differ share no value of the property, so there must be a value for each
//! of those that have to have one. The key's rules alone find that only by trying the ways to
//! share the values out, which grows exponentially with their number.
//!
//! The check only closes branches: it takes from each individual the values asserted of it, or
//! one literal successor that has finitely many, and matches those of pairwise different
//! individuals to values ([`hall_violator`]).

use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::Universe;
use crate::datatypes::matching::{greedy_clique, hall_violator};
use crate::datatypes::Value;
use crate::kb::Origins;
use crate::options::Watch;
use crate::rules::DataKey;
use crate::tableau::clash::Clash;
use crate::tableau::completion::strategy::Completion;
use crate::tableau::depset::DepSet;
use crate::tableau::graph::NodeId;
use crate::terms::{RoleExpr, TermId, Terms};

/// A literal with more values than this does not take part.
const MAX_LITERAL_VALUES: usize = 64;

/// A [`DataKey`] with its class in negation normal form.
#[derive(Clone, Debug)]
pub struct CompiledKey {
    class: TermId,
    role: RoleExpr,
    /// The ontology axiom of the key when tracing, else empty.
    why: DepSet,
}

/// Intern what the checks of `keys` need.
pub fn compile_keys(
    terms: &mut Terms,
    keys: &[DataKey],
    origins: Option<&Origins>,
) -> Vec<CompiledKey> {
    keys.iter()
        .map(|key| CompiledKey {
            class: terms.nnf(key.class),
            role: key.role,
            why: origins.map_or_else(DepSet::empty, |o| Origins::why(&o.rules, key.rule)),
        })
        .collect()
}

/// A value an individual has to have to itself: one of `values`, for the reasons in `ds`.
struct Slot {
    values: Vec<Value>,
    ds: DepSet,
}

/// An instance of the key's class that has to have a value.
struct Member {
    node: NodeId,
    /// One for each value asserted of it, or one for a literal successor with few values.
    slots: Vec<Slot>,
    /// Whether the slot is such a literal's, which the rules cannot see through at once.
    open: bool,
}

impl Completion<'_> {
    /// Clash if the individuals of some key need more values than there are.
    pub(super) fn close_if_keys_overfull(&mut self, universe: &Universe) -> bool {
        for k in 0..self.data_keys.len() {
            let members = self.key_members(&self.data_keys[k], universe);
            if let Some((node, ds)) = self.overfull(&members) {
                let ds = ds.union(&self.data_keys[k].why);
                self.graph.set_clash(Clash::unexplained(node, ds));
                return true;
            }
        }
        false
    }

    fn key_members(&self, key: &CompiledKey, universe: &Universe) -> Vec<Member> {
        universe
            .iter()
            .filter_map(|&i| {
                let (node, merged) = self.resolve(i);
                let mut ds = DepSet::independent().union(&merged);
                ds = ds.union(self.graph.node(node).depends(key.class)?);
                if let Some(why) = self.individual_why.get(i.0 as usize) {
                    ds = ds.union(why);
                }
                let mut constants: Vec<Slot> = Vec::new();
                let mut smallest: Option<Slot> = None;
                for (edge, y) in self.graph.r_neighbor_ends(self.roles, node, key.role) {
                    let literal = self.graph.same(y);
                    let successor = self.graph.node(literal);
                    if successor.is_pruned() {
                        continue;
                    }
                    let why = ds
                        .union(
                            &self
                                .graph
                                .neighbor_edge_ds(self.roles, node, edge, key.role),
                        )
                        .union(&self.graph.merge_dependency(y, true));
                    if let Some(value) = successor.value() {
                        if constants.iter().all(|s| s.values[0] != *value) {
                            constants.push(Slot {
                                values: vec![value.clone()],
                                ds: why,
                            });
                        }
                        continue;
                    }
                    let (ranges, range_ds) = self.literal_ranges(literal);
                    if ranges.is_empty() {
                        continue;
                    }
                    // An error leaves the question to the tableau.
                    let Ok(Some(values)) =
                        self.datatypes().values_if_few(&ranges, MAX_LITERAL_VALUES)
                    else {
                        continue;
                    };
                    if smallest
                        .as_ref()
                        .is_none_or(|s| values.len() < s.values.len())
                    {
                        smallest = Some(Slot {
                            values,
                            ds: why.union(&range_ds),
                        });
                    }
                }
                let open = constants.is_empty();
                let slots = if open { vec![smallest?] } else { constants };
                Some(Member { node, slots, open })
            })
            .collect()
    }

    /// A node and what it depends on, if some members that must differ have too few values.
    /// Only members linked by values to one with an open slot are looked at: the key's rules
    /// see two asserted values that are one.
    fn overfull(&self, members: &[Member]) -> Option<(NodeId, DepSet)> {
        let mut holders: HashMap<&Value, Vec<usize>> = HashMap::new();
        for (m, member) in members.iter().enumerate() {
            for value in member.slots.iter().flat_map(|s| &s.values) {
                holders.entry(value).or_default().push(m);
            }
        }
        let mut seen = vec![false; members.len()];
        for start in 0..members.len() {
            if seen[start] || !members[start].open {
                continue;
            }
            seen[start] = true;
            let mut linked = vec![start];
            let mut next = 0;
            while next < linked.len() {
                for value in members[linked[next]].slots.iter().flat_map(|s| &s.values) {
                    // Taken out, so each value's holders are gone through once.
                    for m in holders.remove(value).unwrap_or_default() {
                        if !std::mem::replace(&mut seen[m], true) {
                            linked.push(m);
                        }
                    }
                }
                next += 1;
            }
            if let Some(found) = self.pigeonhole(members, &linked) {
                return Some(found);
            }
        }
        None
    }

    /// The Hall violation among a clique of pairwise different members of `linked`, if any.
    fn pigeonhole(&self, members: &[Member], linked: &[usize]) -> Option<(NodeId, DepSet)> {
        if linked.len() < 2 {
            return None;
        }
        let node = |a: usize| members[linked[a]].node;
        let mut adjacent: Vec<Vec<usize>> = vec![Vec::new(); linked.len()];
        let mut differences: BTreeMap<(usize, usize), DepSet> = BTreeMap::new();
        for a in 0..linked.len() {
            for b in a + 1..linked.len() {
                if let Some(ds) = self.graph.difference_dependency(node(a), node(b)) {
                    adjacent[a].push(b);
                    adjacent[b].push(a);
                    differences.insert((a, b), ds);
                }
            }
        }
        // Not interrupted: the members are named individuals, and there is no one to tell.
        let mut watch = Watch::default();
        let mut clique = greedy_clique(&adjacent, &mut watch).ok()?;
        clique.sort_unstable();
        // The slots of the clique, each with its member, and their values numbered.
        let mut numbers: HashMap<&Value, usize> = HashMap::new();
        let mut slots: Vec<(usize, &Slot)> = Vec::new();
        let mut domains: Vec<BTreeSet<usize>> = Vec::new();
        for &a in &clique {
            for slot in &members[linked[a]].slots {
                let domain = slot.values.iter().map(|v| {
                    let next = numbers.len();
                    *numbers.entry(v).or_insert(next)
                });
                domains.push(domain.collect());
                slots.push((a, slot));
            }
        }
        let all: Vec<usize> = (0..slots.len()).collect();
        let violator = hall_violator(&all, &domains, &mut watch).ok()??;
        let mut ds = DepSet::independent();
        let mut owners = BTreeSet::new();
        for s in violator {
            let (a, slot) = slots[s];
            ds = ds.union(&slot.ds);
            owners.insert(a);
        }
        for ((a, b), difference) in &differences {
            if owners.contains(a) && owners.contains(b) {
                ds = ds.union(difference);
            }
        }
        Some((node(*owners.first()?), ds))
    }
}

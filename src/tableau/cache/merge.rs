//! Can two pseudo-models be merged without a clash (Pellet `AbstractConceptCache.isMergable`),
//! and what that says about subsumption (`ABox.isKnownSubClassOf`, `ABox.isType` for a cached
//! node).
//!
//! The answers are three-valued ([`Bool`]): `True` means the two models can be merged, so the
//! conjunction of their concepts is satisfiable; `False` that they clash for sure; `Unknown`
//! that a clash may appear once the models are expanded (an edge meets a universal restriction,
//! two maximum restrictions share neighbours, ...) and only a tableau can tell.
//!
//! Not ported (nominals, the caches are off with them): the clash tests between named individuals (`different`,
//! irreflexive edges, functional neighbours that are different, disjoint properties through a
//! shared named neighbour). A concept model has no named neighbours, and `checkBinaryClash`
//! (unfoldings with a condition other than `Top`) and `checkSelfClash` (Pellet compares the
//! neighbour's name with the concept's, which never match) never find anything.

use rustc_hash::FxHashSet as HashSet;

use crate::kb::lazy::LazyRules;
use crate::kb::rbox::RoleBox;
use crate::tableau::cache::{CachedNode, ConceptCache, Model};
use crate::tableau::completion::rule::all_values::steps;
use crate::tableau::graph::NodeId;
use crate::taxonomy::Bool;
use crate::tbox::unfolder::Unfolder;
use crate::terms::{RoleExpr, Term, TermId, Terms};

/// What the checks read besides the models.
#[derive(Clone, Copy)]
pub struct Env<'a> {
    pub terms: &'a Terms,
    pub roles: &'a RoleBox,
    pub unfolder: &'a Unfolder,
}

fn not(b: Bool) -> Bool {
    match b {
        Bool::True => Bool::False,
        Bool::False => Bool::True,
        Bool::Unknown => Bool::Unknown,
    }
}

impl Model {
    /// Pellet `hasRNeighbor`: an out-edge below `role`, or an in-edge below its inverse.
    fn has_r_neighbor(&self, roles: &RoleBox, role: RoleExpr) -> bool {
        self.out_edges
            .iter()
            .any(|e| roles.is_sub_role_of(e.role, role))
            || self
                .in_edges
                .iter()
                .any(|e| roles.is_sub_role_of(e.role, role.inverse()))
    }

    /// The distinct `role`-neighbours (Pellet `getRNeighbors`).
    fn r_neighbors(&self, roles: &RoleBox, role: RoleExpr) -> HashSet<NodeId> {
        let out = self
            .out_edges
            .iter()
            .filter(|e| roles.is_sub_role_of(e.role, role))
            .map(|e| e.neighbor);
        let inn = self
            .in_edges
            .iter()
            .filter(|e| roles.is_sub_role_of(e.role, role.inverse()))
            .map(|e| e.neighbor);
        out.chain(inn).collect()
    }
}

/// The roles a chain below `role` can start with: `role` itself and the first role of each of
/// its sub-role chains (the initial transitions of Pellet's `Role.getFSM`).
pub fn first_roles(roles: &RoleBox, role: RoleExpr) -> Vec<RoleExpr> {
    steps(roles, &[role]).map(|(first, _, _)| first).collect()
}

/// Whether `node` has a neighbour that a universal restriction over `role` reaches.
fn reaches_neighbor(roles: &RoleBox, node: &Model, role: RoleExpr) -> bool {
    if roles.has_complex_sub_role(role) {
        first_roles(roles, role)
            .into_iter()
            .any(|r| node.has_r_neighbor(roles, r))
    } else {
        node.has_r_neighbor(roles, role)
    }
}

/// Can the two cached nodes be merged (Pellet `isMergable`)? Nodes that are not complete give
/// `Unknown`.
pub fn is_mergable(env: Env<'_>, node1: &CachedNode, node2: &CachedNode) -> Bool {
    if node1.is_bottom() || node2.is_bottom() {
        return Bool::False;
    }
    if node1.is_top() || node2.is_top() {
        return Bool::True;
    }
    let (Some(m1), Some(m2)) = (node1.model(), node2.model()) else {
        return Bool::Unknown;
    };
    let models = [m1, m2];
    let independent = m1.independent && m2.independent;

    // A concept and its negation: the smaller side is looked up in the larger.
    let first = usize::from(m1.types.len() >= m2.types.len());
    let (small, large) = (models[first], models[1 - first]);
    let mut unknown = false;
    for (c, independent1) in small.types.iter() {
        let Some(independent2) = env
            .terms
            .find_complement(c)
            .and_then(|not_c| large.types.get(not_c))
        else {
            continue;
        };
        if independent && independent1 && independent2 {
            return Bool::False;
        }
        unknown = true;
    }
    // If there is a suspicion there is no way to fix it later.
    if unknown {
        return Bool::Unknown;
    }

    for (root, other) in [(m1, m2), (m2, m1)] {
        for c in root.types.keys() {
            let clash = match env.terms.get(c) {
                Term::All(r, _) => all_values_clash(env, *r, other),
                Term::AllChain(chain, _) => all_values_clash(env, chain[0], other),
                Term::Max(max, r, _) => max_clash(env, *max, *r, root, other),
                _ => false,
            };
            if clash {
                return Bool::Unknown;
            }
        }
    }

    if self_clash(env, m1, m2) || self_clash(env, m2, m1) {
        return Bool::Unknown;
    }

    // Anonymous roots share no neighbour but themselves (a self loop) and literals, and over
    // disjoint roles neither can be shared.
    if disjoint_role_clash(env.roles, m1, m2) {
        return Bool::Unknown;
    }

    // What a lazy rule gives is in no label until its condition and marker are, so the merged
    // root can fire rules neither root did.
    let rules = env.roles.lazy_rules();
    if !rules.is_empty() && (lazy_clash(rules, m1, m2) || lazy_clash(rules, m2, m1)) {
        return Bool::Unknown;
    }

    if env.roles.has_functional_roles() {
        let edges = |m: &Model| m.out_edges.len() + m.in_edges.len();
        let (root, other) = if edges(m1) < edges(m2) {
            (m1, m2)
        } else {
            (m2, m1)
        };
        if functionality_clash(env.roles, root, other) {
            return Bool::Unknown;
        }
    }

    // No obvious clash: the conjunction is satisfiable.
    Bool::True
}

/// `not(self(r))` at `root` and a self loop over a sub-role of `r` or of its inverse at `other`
/// (the same role is already a clash of a concept and its negation). Pellet's `checkSelfClash`
/// never finds this.
fn self_clash(env: Env<'_>, root: &Model, other: &Model) -> bool {
    root.types.keys().any(|c| {
        let Term::Not(inner) = env.terms.get(c) else {
            return false;
        };
        let Term::SelfRestriction(r) = *env.terms.get(*inner) else {
            return false;
        };
        other.types.keys().any(|d| {
            matches!(*env.terms.get(d), Term::SelfRestriction(s)
                if env.roles.is_sub_role_of(s, r) || env.roles.is_sub_role_of(s, r.inverse()))
        })
    })
}

/// Edges of the two roots over disjoint roles.
fn disjoint_role_clash(roles: &RoleBox, root: &Model, other: &Model) -> bool {
    let out = root.out_edges.iter().map(|e| e.role);
    let inn = root.in_edges.iter().map(|e| e.role.inverse());
    out.chain(inn).any(|role| {
        roles
            .disjoint_roles(role)
            .iter()
            .any(|&d| other.has_r_neighbor(roles, d))
    })
}

/// A lazy rule that fires on merging the roots: its marker at `root` and its condition at
/// `other`, or a neighbour of `root` that gets from a class or marker of `other` a marker it
/// does not get from `root`.
fn lazy_clash(rules: &LazyRules, root: &Model, other: &Model) -> bool {
    let has = |c| root.types.get(c).is_some() || other.types.get(c).is_some();
    let fires = root.types.keys().any(|marker| {
        rules.waiting(marker).iter().any(|rule| {
            rule.when
                .is_some_and(|when| other.types.get(when).is_some() && !has(rule.then))
        })
    });
    // The neighbour sees an out-edge of the root inverted, an in-edge as it is.
    let out = root.out_edges.iter().map(|e| e.role.inverse());
    let inn = root.in_edges.iter().map(|e| e.role);
    fires
        || out
            .chain(inn)
            .filter(|&role| rules.watches(role))
            .any(|role| {
                other
                    .types
                    .keys()
                    .flat_map(|c| rules.gives(role, c))
                    .any(|marker| {
                        !root
                            .types
                            .keys()
                            .any(|c| rules.gives(role, c).contains(marker))
                    })
            })
}

/// `all(role, _)` at one root and a neighbour for it at the other (`checkAllValuesClash`).
fn all_values_clash(env: Env<'_>, role: RoleExpr, other: &Model) -> bool {
    reaches_neighbor(env.roles, other, role)
}

/// `max(n, role)` at one root: both roots together have more than `n` neighbours
/// (`checkMaxClash`; the filler is not looked at).
fn max_clash(env: Env<'_>, max: u32, role: RoleExpr, root: &Model, other: &Model) -> bool {
    let n1 = root.r_neighbors(env.roles, role).len();
    let n2 = other.r_neighbors(env.roles, role).len();
    n1 + n2 > max as usize
}

/// An edge of `root` over a functional role that `other` has a neighbour for as well
/// (`checkFunctionalityClash`).
fn functionality_clash(roles: &RoleBox, root: &Model, other: &Model) -> bool {
    let mut checked: HashSet<RoleExpr> = HashSet::default();
    let out = root.out_edges.iter().map(|e| e.role);
    let inn = root.in_edges.iter().map(|e| e.role.inverse());
    for role in out.chain(inn) {
        if !roles.is_functional(role) {
            continue;
        }
        for &sup in roles.functional_supers(role) {
            if checked.insert(sup) && other.has_r_neighbor(roles, sup) {
                return true;
            }
        }
    }
    false
}

/// `Pellet ABox.isType(CachedNode, c)`: whether a cached node is known to be (or not to be) of
/// type `c`, with `not_c` its complement.
fn is_type(
    cache: &ConceptCache,
    env: Env<'_>,
    node: &CachedNode,
    c: TermId,
    not_c: Option<TermId>,
) -> Bool {
    if let Some(m) = node.model().filter(|_| node.is_complete()) {
        if env.unfolder.is_primitive(env.terms, c) {
            match m.types.get(c) {
                None => return Bool::False,
                Some(true) if m.independent => return Bool::True,
                Some(_) => {}
            }
        }
    }
    let mut known = Bool::Unknown;
    if let Some(cached) = not_c.and_then(|n| cache.get_concept(env.terms, n)) {
        if cached.is_complete() {
            known = not(is_mergable(env, node, cached));
        }
    }
    if known == Bool::Unknown {
        if let Some(cached) = cache.get_concept(env.terms, c) {
            known = check_nominal_edges(env, node, cached);
        }
    }
    known
}

/// Is `c1` known to be (not) a subclass of `c2`, from the cached models alone (Pellet
/// `ABox.isKnownSubClassOf`)? `not_c2` is the complement of `c2`.
pub fn is_known_subclass_of(
    cache: &ConceptCache,
    env: Env<'_>,
    c1: TermId,
    c2: TermId,
    not_c2: Option<TermId>,
) -> Bool {
    match cache.get_concept(env.terms, c1) {
        Some(node) => is_type(cache, env, node, c2, not_c2),
        None => Bool::Unknown,
    }
}

/// `checkNominalEdges` for a model without nominals: `p` is not of the type of `c` if `c` has
/// an edge that does not depend on a choice and `p` has no neighbour over its role.
fn check_nominal_edges(env: Env<'_>, p: &CachedNode, c: &CachedNode) -> Bool {
    let (Some(p), Some(c)) = (p.model(), c.model()) else {
        return Bool::Unknown;
    };
    if !c.independent {
        return Bool::Unknown;
    }
    let out = c.out_edges.iter().map(|e| (e.role, &e.ds));
    let inn = c.in_edges.iter().map(|e| (e.role.inverse(), &e.ds));
    for (role, ds) in out.chain(inn) {
        if ds.is_independent() && !reaches_neighbor(env.roles, p, role) {
            return Bool::False;
        }
    }
    Bool::Unknown
}

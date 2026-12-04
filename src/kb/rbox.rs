//! Asserted role axioms (Pellet `RBox`; closure and FSMs come at prepare time).
//!
//! Stored as loaded, like [`crate::tbox`]. Role characteristics that EL uses
//! (transitive, reflexive) are axioms rather than flags on a role object, so
//! the loader stays a plain translation.

use std::collections::{HashMap, HashSet};

use crate::tableau::depset::DepSet;
use crate::tableau::graph::RoleHierarchy;
use crate::terms::{RoleExpr, RoleId, Term, TermId, Terms};

mod trace;
use trace::Trace;

/// One asserted role axiom.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RoleAxiom {
    /// `sub <= sup`.
    SubRole {
        sub: RoleExpr,
        sup: RoleExpr,
    },
    /// `chain[0] o ... o chain[n-1] <= sup`, with `n >= 2`.
    SubRoleChain {
        chain: Vec<RoleExpr>,
        sup: RoleExpr,
    },
    /// A pair; `EquivalentObjectProperties(r1..rn)` is stored as `n - 1`
    /// adjacent pairs.
    EquivalentRoles(RoleExpr, RoleExpr),
    Transitive(RoleExpr),
    Reflexive(RoleExpr),
    /// No individual is related to itself over the role.
    Irreflexive(RoleExpr),
    /// `r(a, b)` excludes `r(b, a)`.
    Asymmetric(RoleExpr),
    /// No pair is related over both roles; `DisjointObjectProperties(r1..rn)` is stored as
    /// one axiom per pair.
    Disjoint(RoleExpr, RoleExpr),
    /// At most one successor over the role; `InverseFunctionalObjectProperty(r)` is
    /// `Functional(r-)`.
    Functional(RoleExpr),
    /// Anything with a `role` successor is in `class`.
    Domain {
        role: RoleExpr,
        class: TermId,
    },
    /// Every `role` successor is in `class`.
    Range {
        role: RoleExpr,
        class: TermId,
    },
    /// An axiom Pellet ignores (a transitivity or chain axiom of a role forced simple), kept in
    /// place so the ids of the other axioms, which are positions, do not change.
    Ignored,
}

/// The asserted role axioms, in load order.
#[derive(Clone, Debug, Default)]
pub struct RoleAxioms {
    axioms: Vec<RoleAxiom>,
}

impl RoleAxioms {
    pub fn add(&mut self, axiom: RoleAxiom) {
        self.axioms.push(axiom);
    }

    pub fn iter(&self) -> impl Iterator<Item = &RoleAxiom> {
        self.axioms.iter()
    }

    pub fn len(&self) -> usize {
        self.axioms.len()
    }

    pub fn is_empty(&self) -> bool {
        self.axioms.is_empty()
    }
}

/// Prepared role information (Pellet `RBox.prepare` and `propagateDomainRange`).
///
/// Built from the asserted [`RoleAxioms`] for the EL slice: sub-role and
/// super-role closure, sub-role chains, transitivity, reflexivity, and
/// domains and ranges propagated down the hierarchy. Every query takes a
/// [`RoleExpr`]; an inverse is a role in its own right, and every axiom is
/// mirrored onto the inverses (`r <= s` gives `r- <= s-`, a chain
/// `r1 o r2 <= s` gives `r2- o r1- <= s-`, `Transitive(r)` gives
/// `Transitive(r-)`). Roles at or above `role_count` have no information.
///
/// Functionality is a flag per role expression: asserted for it, or for the inverse of an
/// inverse-functional role, and passed down to its sub-roles (Pellet `RBox.prepare`, which keeps
/// `isFunctional`, `isInverseFunctional` and the maximal functional super-roles).
///
/// Irreflexive and asymmetric roles pass down to sub-roles, disjointness to the sub-roles of both
/// sides (TASK-20). Not covered: simplicity checks, role automata (`fsm`). Dependency
/// tracking is opt-in ([`RoleBox::with_tracing`], the `why_*` queries). As in Pellet, reflexivity is not propagated to super-roles.
#[derive(Clone, Debug, Default)]
pub struct RoleBox {
    subs: Vec<Vec<RoleExpr>>,
    supers: Vec<Vec<RoleExpr>>,
    chains: Vec<Vec<Vec<RoleExpr>>>,
    transitive: Vec<bool>,
    reflexive: Vec<bool>,
    /// Named roles every element has to itself: see [`RoleBox::entailed_reflexive_roles`].
    entailed_reflexive: Vec<RoleId>,
    irreflexive: Vec<bool>,
    asymmetric: Vec<bool>,
    /// For each role, the roles it is disjoint with, sorted: asserted, through inverses (the
    /// inverses of a disjoint pair are disjoint), and down both sides' sub-roles.
    disjoint: Vec<Vec<RoleExpr>>,
    functional: Vec<bool>,
    /// The roles `functional` holds, in the order of [`RoleBox::role_exprs`].
    functional_roles: Vec<RoleExpr>,
    /// For a functional role, the most general functional roles above it (itself included).
    functional_supers: Vec<Vec<RoleExpr>>,
    complex: Vec<bool>,
    domains: Vec<Vec<TermId>>,
    /// The domains the tableau applies at once to a node with an edge, when some are applied
    /// only once the filler arrives instead ([`RoleBox::with_lazy_domains`]).
    eager_domains: Option<Vec<Vec<TermId>>>,
    /// The domains applied when the filler arrives; empty unless
    /// [`RoleBox::with_lazy_domains`] was called.
    lazy_domains: LazyDomains,
    /// `owl:topObjectProperty`, when the ontology mentions it.
    top: Option<RoleId>,
    /// Which named roles are universal: `owl:topObjectProperty` and the roles above it.
    universal: Vec<bool>,
    /// Which named roles are data properties, whose neighbours are literals.
    data: Vec<bool>,
    /// Why the closure says what it does, for [`RoleBox::why_sub`] and the other `why_*`
    /// queries; present only after [`RoleBox::with_tracing`].
    trace: Option<Box<Trace>>,
}

/// `(s, X)` if `t` is `all(s, not X)` for a named class `X`: in a disjunction, the disjunct that
/// holds unless an `s`-neighbour is in `X` (the form absorption gives `some(s, X)` on the left).
pub fn guard(terms: &Terms, t: TermId) -> Option<(RoleExpr, TermId)> {
    let Term::All(r, negated) = *terms.get(t) else {
        return None;
    };
    let Term::Not(filler) = *terms.get(negated) else {
        return None;
    };
    matches!(terms.get(filler), Term::Class(_)).then_some((r, filler))
}

/// The [`guard`]s among the disjuncts of `t`; none if `t` is not a disjunction.
pub fn guards(terms: &Terms, t: TermId) -> impl Iterator<Item = (RoleExpr, TermId)> + '_ {
    let operands: &[TermId] = match terms.get(t) {
        Term::Or(operands) => operands,
        _ => &[],
    };
    operands.iter().filter_map(|&o| guard(terms, o))
}

/// A domain `or(all(s, not X), Y)` for a named class `X` (from `some(s, X) SubClassOf Y`): it
/// holds at a node with an `s`-neighbour (an edge below `s`, seen from either end) if the node is
/// in `Y` or no such neighbour is in `X`.
#[derive(Clone, Copy, Debug)]
pub struct LazyDomain {
    pub role: RoleExpr,
    /// The whole disjunction, which names the axioms behind it ([`RoleBox::why_domain`]).
    pub domain: TermId,
    pub filler: TermId,
    pub then: TermId,
}

impl LazyDomain {
    /// The domain `class` of `role` as a lazy one, if it is `or(all(role, not X), Y)` for a
    /// named class `X`.
    pub fn of(terms: &Terms, role: RoleExpr, class: TermId) -> Option<Self> {
        let Term::Or(operands) = terms.get(class) else {
            return None;
        };
        let [a, b] = **operands else { return None };
        [(a, b), (b, a)].into_iter().find_map(|(all, then)| {
            let (r, filler) = guard(terms, all)?;
            (r == role).then_some(LazyDomain {
                role,
                domain: class,
                filler,
                then,
            })
        })
    }
}

/// What a node with an edge over a role gets once a neighbour is in a class, instead of the
/// disjunction at once: `then` of each [`LazyDomain`] with that filler, whose role is above the
/// edge's. Sound for a named class, which holds at a node if and only if it is in its label, so
/// a neighbour without it needs no `all(s, not X)`; the disjunction's two ways out reduce to
/// `Y` once `X` arrives.
#[derive(Clone, Debug, Default)]
struct LazyDomains {
    /// Per role: filler to the (`then`, whole domain) pairs.
    by_role: Vec<HashMap<TermId, Vec<(TermId, TermId)>>>,
    /// The fillers of any.
    fillers: HashSet<TermId>,
}

/// Dense index of a role expression: `2 * id` for named, `2 * id + 1` inverse.
fn index(r: RoleExpr) -> usize {
    match r {
        RoleExpr::Named(id) => 2 * id.0 as usize,
        RoleExpr::Inverse(id) => 2 * id.0 as usize + 1,
    }
}

fn expr(i: usize) -> RoleExpr {
    let id = RoleId((i / 2) as u32);
    if i % 2 == 0 {
        RoleExpr::Named(id)
    } else {
        RoleExpr::Inverse(id)
    }
}

/// `r1 o ... o rn` inverted is `rn- o ... o r1-`.
fn inverse_chain(chain: &[RoleExpr]) -> Vec<RoleExpr> {
    chain.iter().rev().map(|r| r.inverse()).collect()
}

fn sorted<T: Ord>(mut v: Vec<T>) -> Vec<T> {
    v.sort_unstable();
    v.dedup();
    v
}

impl RoleBox {
    /// Compute the closure for `role_count` named roles.
    pub fn prepare(axioms: &RoleAxioms, role_count: usize) -> Self {
        let n = 2 * role_count;
        let mut direct_subs = vec![Vec::new(); n];
        let mut direct_chains = vec![Vec::new(); n];
        let mut transitive = vec![false; n];
        let mut reflexive = vec![false; n];
        let mut asserted_irreflexive = vec![false; n];
        let mut asserted_asymmetric = vec![false; n];
        let mut asserted_disjoint: Vec<(RoleExpr, RoleExpr)> = Vec::new();
        let mut asserted_functional = vec![false; n];
        let mut asserted_domains = vec![Vec::new(); n];

        // Each asserted fact is recorded for the expression and its inverse.
        for axiom in axioms.iter() {
            match axiom {
                RoleAxiom::SubRole { sub, sup } => {
                    for (s, p) in [(*sub, *sup), (sub.inverse(), sup.inverse())] {
                        direct_subs[index(p)].push(s);
                    }
                }
                RoleAxiom::EquivalentRoles(a, b) => {
                    for (s, p) in [(*a, *b), (*b, *a)] {
                        direct_subs[index(p)].push(s);
                        direct_subs[index(p.inverse())].push(s.inverse());
                    }
                }
                RoleAxiom::SubRoleChain { chain, sup } => {
                    direct_chains[index(*sup)].push(chain.clone());
                    direct_chains[index(sup.inverse())].push(inverse_chain(chain));
                    // `r o r <= r` is transitivity, however it was written (the W3C case
                    // chain2trans1; Pellet classifies it so).
                    if chain[..] == [*sup, *sup] {
                        transitive[index(*sup)] = true;
                        transitive[index(sup.inverse())] = true;
                    }
                }
                RoleAxiom::Transitive(r) => {
                    for r in [*r, r.inverse()] {
                        transitive[index(r)] = true;
                        direct_chains[index(r)].push(vec![r, r]);
                    }
                }
                RoleAxiom::Reflexive(r) => {
                    reflexive[index(*r)] = true;
                    reflexive[index(r.inverse())] = true;
                }
                RoleAxiom::Irreflexive(r) => asserted_irreflexive[index(*r)] = true,
                // Pellet mirrors asymmetry onto the inverse in the second pass of `prepare`.
                RoleAxiom::Asymmetric(r) => {
                    asserted_asymmetric[index(*r)] = true;
                    asserted_asymmetric[index(r.inverse())] = true;
                }
                RoleAxiom::Disjoint(r, s) => {
                    asserted_disjoint.push((*r, *s));
                    asserted_disjoint.push((r.inverse(), s.inverse()));
                }
                RoleAxiom::Functional(r) => asserted_functional[index(*r)] = true,
                // A range of `r` is a domain of `r-`.
                RoleAxiom::Domain { role, class } => asserted_domains[index(*role)].push(*class),
                RoleAxiom::Range { role, class } => {
                    asserted_domains[index(role.inverse())].push(*class)
                }
                RoleAxiom::Ignored => {}
            }
        }

        let subs: Vec<Vec<RoleExpr>> = (0..n)
            .map(|i| Self::sub_closure(&direct_subs, expr(i)))
            .collect();
        let mut supers = vec![Vec::new(); n];
        for (i, ss) in subs.iter().enumerate() {
            for s in ss {
                supers[index(*s)].push(expr(i));
            }
        }
        // `subs` and `supers` are each sorted: indices ascend in `expr` order.

        let chains: Vec<Vec<Vec<RoleExpr>>> = subs
            .iter()
            .map(|ss| {
                sorted(
                    ss.iter()
                        .flat_map(|s| direct_chains[index(*s)].clone())
                        .collect(),
                )
            })
            .collect();

        // A role is complex when some chain is not just `s o s` for a
        // sub-role `s` (those only make the role transitive).
        let complex = (0..n)
            .map(|i| {
                chains[i].iter().any(|c| match c[..] {
                    [a, b] => a != b || !subs[i].contains(&a),
                    _ => true,
                })
            })
            .collect();

        // Equivalent to a transitive role is transitive (Pellet's third pass).
        let transitive = (0..n)
            .map(|i| {
                subs[i]
                    .iter()
                    .any(|s| transitive[index(*s)] && subs[index(*s)].contains(&expr(i)))
            })
            .collect();

        // A role below a functional one is functional.
        let functional: Vec<bool> = (0..n)
            .map(|i| supers[i].iter().any(|s| asserted_functional[index(*s)]))
            .collect();
        let functional_supers = (0..n)
            .map(|i| Self::maximal_functional(&supers[i], &subs, &functional))
            .collect();

        // Irreflexivity and asymmetry pass down to sub-roles (third pass of `prepare`).
        let down = |asserted: &[bool]| -> Vec<bool> {
            (0..n)
                .map(|i| supers[i].iter().any(|s| asserted[index(*s)]))
                .collect()
        };
        let irreflexive = down(&asserted_irreflexive);
        let asymmetric = down(&asserted_asymmetric);

        // A disjoint pair holds for every pair of sub-roles, in both directions.
        let mut disjoint = vec![Vec::new(); n];
        for &(r, s) in &asserted_disjoint {
            for &r2 in &subs[index(r)] {
                for &s2 in &subs[index(s)] {
                    disjoint[index(r2)].push(s2);
                    disjoint[index(s2)].push(r2);
                }
            }
        }
        let disjoint = disjoint.into_iter().map(sorted).collect();

        let domains = (0..n)
            .map(|i| {
                sorted(
                    supers[i]
                        .iter()
                        .flat_map(|s| asserted_domains[index(*s)].iter().copied())
                        .collect(),
                )
            })
            .collect();

        let mut boxed = RoleBox {
            subs,
            supers,
            chains,
            transitive,
            reflexive,
            entailed_reflexive: Vec::new(),
            irreflexive,
            asymmetric,
            disjoint,
            functional,
            functional_roles: Vec::new(),
            functional_supers,
            complex,
            domains,
            eager_domains: None,
            lazy_domains: LazyDomains::default(),
            top: None,
            universal: Vec::new(),
            data: Vec::new(),
            trace: None,
        };
        boxed.functional_roles = boxed
            .role_exprs()
            .filter(|&r| boxed.is_functional(r))
            .collect();
        boxed.entailed_reflexive = boxed.close_reflexive();
        boxed
    }

    /// The functional roles among `supers` that have no other functional role above them (one
    /// of each set of equivalent roles), as Pellet's `addFunctionalSuper` keeps them.
    fn maximal_functional(
        supers: &[RoleExpr],
        subs: &[Vec<RoleExpr>],
        functional: &[bool],
    ) -> Vec<RoleExpr> {
        let functional_supers: Vec<RoleExpr> = supers
            .iter()
            .copied()
            .filter(|s| functional[index(*s)])
            .collect();
        let mut maximal: Vec<RoleExpr> = Vec::new();
        for &s in &functional_supers {
            let covered = |m: &RoleExpr| subs[index(*m)].contains(&s);
            if !maximal.iter().any(covered) {
                maximal.retain(|m| !subs[index(s)].contains(m));
                maximal.push(s);
            }
        }
        maximal
    }

    /// Record which role is `owl:topObjectProperty`, so the tableau can tell it from the rest.
    pub fn with_top(mut self, top: Option<RoleId>) -> Self {
        self.top = top;
        self.universal = vec![false; self.role_count()];
        if let Some(top) = top {
            let above = Self::get(&self.supers, RoleExpr::Named(top));
            for r in above.iter().map(|r| r.role()).chain([top]) {
                if let Some(u) = self.universal.get_mut(r.0 as usize) {
                    *u = true;
                }
            }
        }
        self
    }

    /// Record which roles are data properties.
    pub fn with_data_roles<'a>(mut self, roles: impl IntoIterator<Item = &'a RoleId>) -> Self {
        self.data = vec![false; self.role_count()];
        for r in roles {
            if let Some(d) = self.data.get_mut(r.0 as usize) {
                *d = true;
            }
        }
        self
    }

    /// Whether `r` is a data property: its neighbours are literal nodes.
    pub fn is_data(&self, r: RoleExpr) -> bool {
        self.data.get(r.role().0 as usize).copied().unwrap_or(false)
    }

    /// Whether `r` relates every pair: the top object property, a role above it
    /// (`SubObjectPropertyOf(owl:topObjectProperty r)`), or the inverse of either (which is the
    /// same relation).
    pub fn is_top(&self, r: RoleExpr) -> bool {
        self.universal
            .get(r.role().0 as usize)
            .copied()
            .unwrap_or(false)
    }

    /// Whether the ontology has the top object property.
    pub fn has_top(&self) -> bool {
        self.top.is_some()
    }

    /// Whether every `r`-neighbour is at the other end of an edge, so that what waits for a
    /// class at an `r`-neighbour can fire as the class arrives: not over a transitive role or a
    /// chain, a data role, or with the top role about.
    pub fn neighbours_are_edges(&self, r: RoleExpr) -> bool {
        self.sub_role_chains(r).is_empty() && !self.has_top() && !self.is_data(r)
    }

    /// Number of named roles this box was prepared for.
    pub fn role_count(&self) -> usize {
        self.subs.len() / 2
    }

    /// Every role followed by its inverse, in the order of the ids.
    pub fn role_exprs(&self) -> impl Iterator<Item = RoleExpr> {
        (0..self.role_count() as u32)
            .flat_map(|id| [RoleExpr::Named(RoleId(id)), RoleExpr::Inverse(RoleId(id))])
    }

    /// The functional roles and inverses, in the order of [`Self::role_exprs`].
    pub fn functional_roles(&self) -> &[RoleExpr] {
        &self.functional_roles
    }

    /// `r` and everything below it, by reflexive transitive closure.
    fn sub_closure(direct: &[Vec<RoleExpr>], r: RoleExpr) -> Vec<RoleExpr> {
        let mut seen = vec![r];
        let mut stack = vec![r];
        while let Some(x) = stack.pop() {
            for &s in &direct[index(x)] {
                if !seen.contains(&s) {
                    seen.push(s);
                    stack.push(s);
                }
            }
        }
        sorted(seen)
    }

    fn get<T>(table: &[Vec<T>], r: RoleExpr) -> &[T] {
        table.get(index(r)).map_or(&[], Vec::as_slice)
    }

    fn flag(table: &[bool], r: RoleExpr) -> bool {
        table.get(index(r)).copied().unwrap_or(false)
    }

    /// `r` and its sub-roles (including through inverses), sorted.
    pub fn sub_roles(&self, r: RoleExpr) -> &[RoleExpr] {
        Self::get(&self.subs, r)
    }

    /// `r` and its super-roles, sorted.
    pub fn super_roles(&self, r: RoleExpr) -> &[RoleExpr] {
        Self::get(&self.supers, r)
    }

    /// Chains `r1 o ... o rn` (n >= 2) that entail `r`, from `r` or any of its
    /// sub-roles. Includes `[s, s]` for a transitive sub-role `s`.
    pub fn sub_role_chains(&self, r: RoleExpr) -> &[Vec<RoleExpr>] {
        Self::get(&self.chains, r)
    }

    /// The transitive roles `t` below `r` (or `r` itself) whose chain `t o t` is among the
    /// chains of `r`: a universal restriction over `r` propagates over each of them.
    pub fn transitive_sub_roles(&self, r: RoleExpr) -> impl Iterator<Item = RoleExpr> + '_ {
        self.sub_role_chains(r).iter().filter_map(|c| match c[..] {
            [a, b] if a == b => Some(a),
            _ => None,
        })
    }

    pub fn is_sub_role_of(&self, sub: RoleExpr, sup: RoleExpr) -> bool {
        self.sub_roles(sup).binary_search(&sub).is_ok()
    }

    /// Transitive by assertion, through an inverse, or by being equivalent to
    /// a transitive role.
    pub fn is_transitive(&self, r: RoleExpr) -> bool {
        Self::flag(&self.transitive, r)
    }

    /// Asserted reflexive, or the inverse of a reflexive role.
    pub fn is_reflexive(&self, r: RoleExpr) -> bool {
        Self::flag(&self.reflexive, r)
    }

    /// Asserted irreflexive, or below an irreflexive role (not through an inverse: Pellet's
    /// edge checks look at an edge from both ends instead).
    pub fn is_irreflexive(&self, r: RoleExpr) -> bool {
        Self::flag(&self.irreflexive, r)
    }

    /// Asserted asymmetric (or its inverse is), or below an asymmetric role.
    pub fn is_asymmetric(&self, r: RoleExpr) -> bool {
        Self::flag(&self.asymmetric, r)
    }

    /// The roles `r` is disjoint with.
    pub fn disjoint_roles(&self, r: RoleExpr) -> &[RoleExpr] {
        Self::get(&self.disjoint, r)
    }

    /// At most one `r`-successor, asserted or through a functional super-role or the inverse
    /// role being inverse-functional.
    pub fn is_functional(&self, r: RoleExpr) -> bool {
        Self::flag(&self.functional, r)
    }

    /// The functional roles `f` above `r` (itself included) that have no functional role above
    /// them: empty unless `r` is functional (Pellet `getFunctionalSupers`).
    pub fn functional_supers(&self, r: RoleExpr) -> &[RoleExpr] {
        Self::get(&self.functional_supers, r)
    }

    /// Some sub-role chain is more than `s o s` for a sub-role `s`
    /// (Pellet `hasComplexSubRole`).
    pub fn has_complex_sub_role(&self, r: RoleExpr) -> bool {
        Self::flag(&self.complex, r)
    }

    /// Asserted domains of `r` and its super-roles, plus ranges of their
    /// inverses, sorted.
    pub fn domains(&self, r: RoleExpr) -> &[TermId] {
        Self::get(&self.domains, r)
    }

    /// The domains to apply to a node as soon as it has an edge over `r`: [`RoleBox::domains`]
    /// less the ones [`RoleBox::lazy_domains`] gives.
    pub fn eager_domains(&self, r: RoleExpr) -> &[TermId] {
        self.eager_domains
            .as_deref()
            .map_or(self.domains(r), |table| Self::get(table, r))
    }

    /// Ranges to apply at once, the eager domains of the inverse.
    pub fn eager_ranges(&self, r: RoleExpr) -> &[TermId] {
        self.eager_domains(r.inverse())
    }

    /// Make the `lazy` domains apply when the filler arrives instead of at once. `eager` is
    /// the domains table of a box built without them. The caller guarantees that each has
    /// the form `or(all(role, not filler), then)` with `filler` a named class.
    pub fn with_lazy_domains(mut self, eager: &RoleBox, lazy: &[LazyDomain]) -> Self {
        let mut by_role = vec![HashMap::new(); self.domains.len()];
        let mut fillers = HashSet::new();
        for d in lazy {
            fillers.insert(d.filler);
            for &sub in self.sub_roles(d.role) {
                let entry: &mut Vec<_> = by_role[index(sub)].entry(d.filler).or_default();
                if !entry.contains(&(d.then, d.domain)) {
                    entry.push((d.then, d.domain));
                }
            }
        }
        self.eager_domains = Some(eager.domains.clone());
        self.lazy_domains = LazyDomains { by_role, fillers };
        self
    }

    /// Whether any domain waits for its filler.
    pub fn has_lazy_domains(&self) -> bool {
        !self.lazy_domains.fillers.is_empty()
    }

    /// Whether some lazy domain waits for `class`.
    pub fn is_lazy_filler(&self, class: TermId) -> bool {
        self.lazy_domains.fillers.contains(&class)
    }

    /// Whether some lazy domain covers a node with an edge over `r`.
    pub fn has_lazy_domains_over(&self, r: RoleExpr) -> bool {
        self.lazy_domains
            .by_role
            .get(index(r))
            .is_some_and(|m| !m.is_empty())
    }

    /// What a node with an edge over `r` gets when a neighbour is in `filler`: the pairs of the
    /// class and the domain it comes from.
    pub fn lazy_domains(&self, r: RoleExpr, filler: TermId) -> &[(TermId, TermId)] {
        self.lazy_domains
            .by_role
            .get(index(r))
            .and_then(|m| m.get(&filler))
            .map_or(&[], Vec::as_slice)
    }

    /// Ranges of `r`: the domains of its inverse.
    pub fn ranges(&self, r: RoleExpr) -> &[TermId] {
        self.domains(r.inverse())
    }

    /// Whether a named role has an inverse among its sub-roles (`r <= s-`), which an edge
    /// labelled with a named role cannot show from its far end without inverse reasoning, or
    /// an inverse role is functional (a named role is inverse-functional; Pellet counts that as
    /// an inverse in its expressivity).
    pub fn has_inverse_roles(&self) -> bool {
        self.subs
            .iter()
            .step_by(2)
            .any(|subs| subs.iter().any(|r| r.is_inverse()))
            || self.functional.iter().skip(1).step_by(2).any(|&f| f)
    }

    /// The named roles whose inverse is a step of a sub-role chain of a named role (`r- o s o r-
    /// <= t`). The expressivity does not count these as inverses, but a node can then be given
    /// an edge and types from its far end (TASK-217).
    pub fn chain_inverses(&self) -> impl Iterator<Item = RoleId> + '_ {
        self.chains
            .iter()
            .step_by(2)
            .flatten()
            .flatten()
            .filter_map(|r| match r {
                RoleExpr::Inverse(id) => Some(*id),
                RoleExpr::Named(_) => None,
            })
    }

    /// Whether any role is functional (Pellet `Expressivity.hasFunctionality`).
    pub fn has_functional_roles(&self) -> bool {
        self.functional.iter().any(|&f| f)
    }

    /// Whether any named role is transitive or has a complex sub-role
    /// chain (Pellet `hasTransitivity() || hasComplexSubRoles()`).
    pub fn has_complex_roles(&self) -> bool {
        self.transitive
            .iter()
            .zip(&self.complex)
            .any(|(&t, &c)| t || c)
    }

    /// Whether any role has a sub-role chain or is transitive, however it is written. Wider than
    /// [`Self::has_complex_roles`], which follows Pellet and leaves out `r0 o r0 <= r1` with
    /// `r1 <= r0` (a transitive role Pellet's flags do not see): what the EL saturation needs to
    /// compose edges.
    pub fn has_role_compositions(&self) -> bool {
        self.chains.iter().any(|c| !c.is_empty())
    }

    /// Whether some role has a sub-role chain beyond `t o t` for a transitive `t`.
    pub fn has_role_chains(&self) -> bool {
        self.complex.iter().any(|&c| c)
    }

    /// Named roles that are reflexive.
    pub fn reflexive_roles(&self) -> impl Iterator<Item = RoleId> + '_ {
        self.reflexive
            .iter()
            .enumerate()
            .step_by(2)
            .filter(|(_, &b)| b)
            .map(|(i, _)| RoleId((i / 2) as u32))
    }

    /// Named roles that every element has to itself: the asserted reflexive roles, their
    /// super-roles, and roles that a chain of such roles entails. (`is_reflexive` and
    /// [`Self::reflexive_roles`] are the asserted ones, as in Pellet.)
    pub fn entailed_reflexive_roles(&self) -> &[RoleId] {
        &self.entailed_reflexive
    }

    fn close_reflexive(&self) -> Vec<RoleId> {
        let n = self.role_count();
        let mut reflexive: Vec<bool> = (0..n)
            .map(|i| self.is_reflexive(RoleExpr::Named(RoleId(i as u32))))
            .collect();
        let is = |reflexive: &[bool], r: RoleExpr| {
            !r.is_inverse() && reflexive.get(r.role().0 as usize).copied().unwrap_or(false)
        };
        loop {
            let mut changed = false;
            for i in 0..n {
                let r = RoleExpr::Named(RoleId(i as u32));
                if reflexive[i] {
                    continue;
                }
                let below = self
                    .sub_roles(r)
                    .iter()
                    .any(|&s| is(&reflexive, s) && s != r)
                    || self
                        .sub_role_chains(r)
                        .iter()
                        .any(|chain| chain.iter().all(|&s| is(&reflexive, s)));
                if below {
                    reflexive[i] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        (0..n)
            .filter(|&i| reflexive[i])
            .map(|i| RoleId(i as u32))
            .collect()
    }
}

impl RoleHierarchy for RoleBox {
    fn is_sub_role_of(&self, sub: RoleExpr, sup: RoleExpr) -> bool {
        RoleBox::is_sub_role_of(self, sub, sup)
    }

    fn is_functional(&self, role: RoleExpr) -> bool {
        RoleBox::is_functional(self, role)
    }

    fn why_sub(&self, sub: RoleExpr, sup: RoleExpr) -> DepSet {
        RoleBox::why_sub(self, sub, sup)
    }

    fn why_functional(&self, role: RoleExpr) -> DepSet {
        RoleBox::why_functional(self, role)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn n(i: u32) -> RoleExpr {
        RoleExpr::Named(RoleId(i))
    }
    fn inv(i: u32) -> RoleExpr {
        n(i).inverse()
    }
    fn sub(sub: RoleExpr, sup: RoleExpr) -> RoleAxiom {
        RoleAxiom::SubRole { sub, sup }
    }
    fn prepare(count: usize, axs: Vec<RoleAxiom>) -> RoleBox {
        let mut a = RoleAxioms::default();
        for x in axs {
            a.add(x);
        }
        RoleBox::prepare(&a, count)
    }
    fn class(i: u32) -> TermId {
        // Any distinct ids will do; the box never inspects them.
        let mut t = crate::terms::Terms::new();
        (0..=i)
            .map(|c| t.class(crate::terms::ClassId(c)))
            .last()
            .unwrap()
    }

    #[test]
    fn irreflexive_and_asymmetric_pass_down_and_asymmetric_to_the_inverse() {
        let b = prepare(
            3,
            vec![
                sub(n(0), n(1)),
                sub(n(1), n(2)),
                RoleAxiom::Irreflexive(n(1)),
                RoleAxiom::Asymmetric(n(1)),
            ],
        );
        assert!(!b.is_irreflexive(n(2)) && !b.is_asymmetric(n(2)));
        assert!(b.is_irreflexive(n(1)) && b.is_irreflexive(n(0)));
        assert!(b.is_asymmetric(n(1)) && b.is_asymmetric(n(0)));
        // Asymmetry is mirrored (Pellet's second pass); irreflexivity is not.
        assert!(b.is_asymmetric(inv(1)) && b.is_asymmetric(inv(0)));
        assert!(!b.is_irreflexive(inv(1)));
        assert!(!b.is_asymmetric(inv(2)));
    }

    #[test]
    fn disjoint_roles_are_symmetric_mirrored_and_pass_down_both_sides() {
        let b = prepare(
            4,
            vec![
                sub(n(2), n(0)),
                sub(n(3), n(1)),
                RoleAxiom::Disjoint(n(0), n(1)),
            ],
        );
        assert_eq!(b.disjoint_roles(n(0)), [n(1), n(3)]);
        assert_eq!(b.disjoint_roles(n(1)), [n(0), n(2)]);
        assert_eq!(b.disjoint_roles(n(2)), [n(1), n(3)]);
        assert_eq!(b.disjoint_roles(n(3)), [n(0), n(2)]);
        assert_eq!(b.disjoint_roles(inv(2)), [inv(1), inv(3)]);
        // A role with no axioms is disjoint with nothing.
        assert!(prepare(1, vec![]).disjoint_roles(n(0)).is_empty());
    }

    #[test]
    fn hierarchy_is_reflexive_transitive_and_mirrored() {
        let b = prepare(3, vec![sub(n(0), n(1)), sub(n(1), n(2))]);
        assert_eq!(b.sub_roles(n(2)), [n(0), n(1), n(2)]);
        assert_eq!(b.super_roles(n(0)), [n(0), n(1), n(2)]);
        assert_eq!(b.sub_roles(inv(2)), [inv(0), inv(1), inv(2)]);
        assert!(b.is_sub_role_of(inv(0), inv(2)));
        assert!(!b.is_sub_role_of(n(2), n(0)));
        // A role with no axioms is its own sub and super role.
        let b = prepare(1, vec![]);
        assert_eq!(b.sub_roles(n(0)), [n(0)]);
        // Unknown roles have no information.
        assert!(b.sub_roles(n(9)).is_empty());
    }

    #[test]
    fn functionality_goes_down_the_hierarchy_and_not_to_the_inverse() {
        // r <= s <= t, with s and t functional: r is functional too; the most general
        // functional role above r (and s) is t. The inverses are inverse-functional, which is
        // not functional.
        let b = prepare(
            4,
            vec![
                sub(n(0), n(1)),
                sub(n(1), n(2)),
                RoleAxiom::Functional(n(1)),
                RoleAxiom::Functional(n(2)),
            ],
        );
        assert!(b.is_functional(n(0)) && b.is_functional(n(1)) && b.is_functional(n(2)));
        assert!(!b.is_functional(n(3)) && !b.is_functional(inv(0)));
        assert_eq!(b.functional_supers(n(0)), [n(2)]);
        assert_eq!(b.functional_supers(n(2)), [n(2)]);
        assert!(b.functional_supers(n(3)).is_empty());
        assert!(b.has_functional_roles());
        assert!(!b.has_inverse_roles());
        // Inverse-functional `r` is `Functional(r-)`: it brings inverse roles with it.
        let b = prepare(1, vec![RoleAxiom::Functional(inv(0))]);
        assert!(b.is_functional(inv(0)) && !b.is_functional(n(0)));
        assert!(b.has_inverse_roles());
    }

    #[test]
    fn functional_roles_that_are_not_comparable_both_stay_maximal() {
        let b = prepare(
            3,
            vec![
                sub(n(0), n(1)),
                sub(n(0), n(2)),
                RoleAxiom::Functional(n(1)),
                RoleAxiom::Functional(n(2)),
            ],
        );
        assert_eq!(b.functional_supers(n(0)), [n(1), n(2)]);
    }

    #[test]
    fn inverse_sub_role_and_cycles() {
        // r <= s-, hence r- <= s; and a cycle terminates.
        let b = prepare(2, vec![sub(n(0), inv(1)), sub(n(1), n(0))]);
        assert!(b.is_sub_role_of(inv(0), n(1)));
        assert!(b.is_sub_role_of(n(1), n(0)));
        assert!(b.is_sub_role_of(n(0), inv(1)));
    }

    #[test]
    fn equivalent_roles_are_mutual_sub_roles() {
        let b = prepare(2, vec![RoleAxiom::EquivalentRoles(n(0), inv(1))]);
        assert!(b.is_sub_role_of(n(0), inv(1)) && b.is_sub_role_of(inv(1), n(0)));
        assert!(b.is_sub_role_of(inv(0), n(1)) && b.is_sub_role_of(n(1), inv(0)));
    }

    #[test]
    fn chains_are_inherited_and_inverted() {
        let b = prepare(
            4,
            vec![
                RoleAxiom::SubRoleChain {
                    chain: vec![n(0), n(1)],
                    sup: n(2),
                },
                sub(n(2), n(3)),
            ],
        );
        assert_eq!(b.sub_role_chains(n(2)), [vec![n(0), n(1)]]);
        assert_eq!(b.sub_role_chains(n(3)), [vec![n(0), n(1)]]);
        assert_eq!(b.sub_role_chains(inv(3)), [vec![inv(1), inv(0)]]);
        assert!(b.has_complex_sub_role(n(3)));
        assert!(!b.has_complex_sub_role(n(0)));
    }

    #[test]
    fn transitive_is_simple_chain_not_complex() {
        let b = prepare(2, vec![RoleAxiom::Transitive(n(0)), sub(n(0), n(1))]);
        assert!(b.is_transitive(n(0)) && b.is_transitive(inv(0)));
        assert!(!b.is_transitive(n(1)));
        assert_eq!(b.sub_role_chains(n(0)), [vec![n(0), n(0)]]);
        assert_eq!(b.sub_role_chains(n(1)), [vec![n(0), n(0)]]);
        assert!(!b.has_complex_sub_role(n(0)));
        assert!(!b.has_complex_sub_role(n(1)));
    }

    #[test]
    fn equivalent_to_transitive_is_transitive() {
        let b = prepare(
            2,
            vec![
                RoleAxiom::Transitive(n(0)),
                RoleAxiom::EquivalentRoles(n(0), n(1)),
            ],
        );
        assert!(b.is_transitive(n(1)));
    }

    #[test]
    fn reflexive_follows_inverse_only() {
        let b = prepare(3, vec![RoleAxiom::Reflexive(n(0)), sub(n(0), n(1))]);
        assert!(b.is_reflexive(n(0)) && b.is_reflexive(inv(0)));
        assert!(!b.is_reflexive(n(1)));
        assert_eq!(b.reflexive_roles().collect::<Vec<_>>(), [RoleId(0)]);
    }

    #[test]
    fn domains_and_ranges_propagate_to_sub_roles_and_inverses() {
        let (c0, c1, c2) = (class(0), class(1), class(2));
        let b = prepare(
            3,
            vec![
                sub(n(0), n(1)),
                RoleAxiom::Domain {
                    role: n(1),
                    class: c0,
                },
                RoleAxiom::Range {
                    role: n(1),
                    class: c1,
                },
                RoleAxiom::Domain {
                    role: inv(2),
                    class: c2,
                },
            ],
        );
        assert_eq!(b.domains(n(0)), [c0]);
        assert_eq!(b.ranges(n(0)), [c1]);
        assert_eq!(b.domains(inv(0)), [c1]);
        assert_eq!(b.ranges(inv(0)), [c0]);
        // The domain of r- is the range of r.
        assert_eq!(b.ranges(n(2)), [c2]);
        // Not inherited upwards.
        assert!(b.domains(n(2)).is_empty());
        assert_eq!(b.domains(n(1)), [c0]);
    }

    /// A small deterministic generator, so the random tests need no dependency.
    struct Lcg(u64);
    impl Lcg {
        fn below(&mut self, n: u64) -> u64 {
            self.0 = self
                .0
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (self.0 >> 33) % n
        }
        fn role(&mut self, count: u64) -> RoleExpr {
            let r = n(self.below(count) as u32);
            if self.below(3) == 0 {
                r.inverse()
            } else {
                r
            }
        }
    }

    /// Every fact the closure derives has a `why_*` set from which the closure derives it again.
    #[test]
    fn the_axioms_named_for_a_derived_fact_derive_it_alone() {
        let (count, classes) = (4u64, [class(0), class(1)]);
        let mut rng = Lcg(7);
        let mut checked = 0;
        for _ in 0..300 {
            let mut axs = Vec::new();
            for _ in 0..rng.below(9) {
                let (r, s) = (rng.role(count), rng.role(count));
                axs.push(match rng.below(10) {
                    0 | 1 => sub(r, s),
                    2 => RoleAxiom::EquivalentRoles(r, s),
                    3 => RoleAxiom::SubRoleChain {
                        chain: vec![r, s],
                        sup: rng.role(count),
                    },
                    4 => RoleAxiom::Transitive(r),
                    5 => RoleAxiom::Irreflexive(r),
                    6 => RoleAxiom::Asymmetric(r),
                    7 => RoleAxiom::Disjoint(r, s),
                    8 => RoleAxiom::Functional(r),
                    _ => RoleAxiom::Domain {
                        role: r,
                        class: classes[rng.below(2) as usize],
                    },
                });
            }
            let mut all = RoleAxioms::default();
            axs.iter().cloned().for_each(|a| all.add(a));
            let full = RoleBox::prepare(&all, count as usize)
                .with_tracing(&all, (0..axs.len() as u32).map(DepSet::axiom).collect());
            // The box of just the named axioms (of this role box's own, so not renumbered).
            let alone = |why: DepSet| {
                let mut some = RoleAxioms::default();
                why.axioms().for_each(|i| some.add(axs[i as usize].clone()));
                RoleBox::prepare(&some, count as usize)
            };
            let roles: Vec<RoleExpr> = (0..count as u32).flat_map(|i| [n(i), inv(i)]).collect();
            for &r in &roles {
                if full.is_functional(r) {
                    assert!(
                        alone(full.why_functional(r)).is_functional(r),
                        "{axs:?} {r:?}"
                    );
                    checked += 1;
                }
                if full.is_irreflexive(r) {
                    assert!(
                        alone(full.why_irreflexive(r)).is_irreflexive(r),
                        "{axs:?} {r:?}"
                    );
                    checked += 1;
                }
                if full.is_asymmetric(r) {
                    assert!(
                        alone(full.why_asymmetric(r)).is_asymmetric(r),
                        "{axs:?} {r:?}"
                    );
                    checked += 1;
                }
                for &c in full.domains(r) {
                    assert!(
                        alone(full.why_domain(r, c)).domains(r).contains(&c),
                        "{axs:?} {r:?}"
                    );
                    checked += 1;
                }
                for &s in &roles {
                    if full.is_sub_role_of(r, s) {
                        assert!(
                            alone(full.why_sub(r, s)).is_sub_role_of(r, s),
                            "{axs:?} {r:?} {s:?}"
                        );
                        checked += 1;
                    }
                    if full.disjoint_roles(r).contains(&s) {
                        let b = alone(full.why_disjoint(r, s));
                        assert!(b.disjoint_roles(r).contains(&s), "{axs:?} {r:?} {s:?}");
                        checked += 1;
                    }
                }
                for chain in full.sub_role_chains(r) {
                    let b = alone(full.why_chain(r, chain));
                    assert!(
                        b.sub_role_chains(r).contains(chain),
                        "{axs:?} {r:?} {chain:?}"
                    );
                    checked += 1;
                }
            }
        }
        assert!(checked > 2000, "{checked} facts checked");
    }

    #[test]
    fn a_box_that_is_not_tracing_explains_nothing() {
        let b = prepare(2, vec![sub(n(0), n(1))]);
        assert!(!b.is_tracing());
        assert!(b.is_sub_role_of(n(0), n(1)));
        assert_eq!(b.why_sub(n(0), n(1)), DepSet::empty());
    }
}

//! DL-safe SWRL rules in the tableau (Pellet `ContinuousRulesStrategy`, `RuleAtomAsserter`,
//! `TrivialSatisfactionHelpers`, `BindingGenerator` and the `rete` package).
//!
//! A rule stands for its ground instances: one for each assignment of the named individuals to
//! its variables. For an instance `B1 and .. and Bn -> H` the tableau must make some `Bi` false
//! or `H` true. When every `Bi` already holds, `H` is asserted; when some do not it is a choice
//! (a [`Branch::rule`]) between the negation of each of those and `H`. A rule with several head
//! atoms is split into one rule per head atom: the clause for each atom is the same as the
//! conjunction's, whereas Pellet's single choice between all of them is weaker (a deviation,
//! see docs/deviations.md).
//!
//! Where Pellet keeps its partial matches in a Rete network, updated as facts arrive, the rules
//! are run when the queue of nodes is empty: [`Completion::apply_swrl_rules`] finds the instances
//! afresh from the graph by a join over the facts it holds. What Pellet's `isSafe` calls a safe
//! atom (a primitive class, or a simple role: one that can only gain facts by the rules) is
//! matched against the known facts only, so an instance is looked at only once all its safe atoms
//! hold. The other atoms (a defined or complex class, a non-simple role, `differentFrom`) and any
//! variable no safe atom covers range over all the named individuals, and an instance of them
//! whose atoms do not hold is decided by a choice. An instance with a body atom already false
//! or the head already true is satisfied and skipped; because that is read from the graph, a
//! restore needs no record of which instances were applied (Pellet's `rulesApplied`).
//!
//! The main loop expands the nodes between passes and calls for another until a pass changes
//! nothing; every instance a pass applies ends up satisfied, so it ends.

mod keys;

pub use keys::{compile_keys, CompiledKey};

use rustc_hash::FxHashSet as HashSet;

use crate::kb::rbox::RoleBox;
use crate::kb::Origins;
use crate::options::Ticker;
use crate::rules::{Arg, Atom, Rule};
use crate::tableau::branch::Branch;
use crate::tableau::clash::Clash;
use crate::tableau::completion::strategy::Completion;
use crate::tableau::depset::DepSet;
use crate::tableau::graph::NodeId;
use crate::tbox::unfolder::Unfolder;
use crate::terms::{IndividualId, RoleExpr, Term, TermId, Terms};

/// An atom with the terms its tests and assertions need, all interned before the test.
#[derive(Clone, Copy, Debug)]
pub enum CompiledAtom {
    Class {
        /// The class in negation normal form, and its complement.
        pos: TermId,
        neg: TermId,
        arg: Arg,
        safe: bool,
    },
    Role {
        role: RoleExpr,
        from: Arg,
        to: Arg,
        safe: bool,
    },
    Same(Arg, Arg),
    Different(Arg, Arg),
}

impl CompiledAtom {
    /// Whether the atom is matched against known facts (Pellet `SafetyChecker`).
    fn is_safe(&self) -> bool {
        match *self {
            CompiledAtom::Class { safe, .. } | CompiledAtom::Role { safe, .. } => safe,
            CompiledAtom::Same(..) => true,
            CompiledAtom::Different(..) => false,
        }
    }

    fn args(&self) -> [Option<Arg>; 2] {
        match *self {
            CompiledAtom::Class { arg, .. } => [Some(arg), None],
            CompiledAtom::Role { from, to, .. } => [Some(from), Some(to)],
            CompiledAtom::Same(a, b) | CompiledAtom::Different(a, b) => [Some(a), Some(b)],
        }
    }

    fn vars(&self) -> impl Iterator<Item = usize> {
        self.args().into_iter().flatten().filter_map(|a| match a {
            Arg::Var(v) => Some(v),
            Arg::Individual(_) => None,
        })
    }
}

/// A rule with at most one head atom.
#[derive(Clone, Debug)]
pub struct CompiledRule {
    body: Vec<CompiledAtom>,
    head: Option<CompiledAtom>,
    vars: usize,
    /// The ontology axiom of the rule when tracing, else empty.
    why: DepSet,
}

/// Which atom of a rule instance an alternative of a [`Branch::rule`] asserts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Alternative {
    /// The negation of body atom `i`.
    NotBody(usize),
    /// The head atom.
    Head,
}

/// Intern what the rules need and split them by head atom. `individuals` is how many
/// individuals the knowledge base has.
pub fn compile(
    terms: &mut Terms,
    unfolder: &Unfolder,
    roles: &RoleBox,
    rules: &[Rule],
    individuals: usize,
    origins: Option<&Origins>,
) -> Vec<CompiledRule> {
    let atom = |terms: &mut Terms, a: &Atom| match *a {
        Atom::Class { class, arg } => {
            let pos = terms.nnf(class);
            let neg = terms.complement(pos);
            CompiledAtom::Class {
                pos,
                neg,
                arg,
                safe: unfolder.is_primitive(terms, pos),
            }
        }
        Atom::Role { role, from, to } => {
            // The negation of `role(x, y)` is `all(role, not {y})` at `x`.
            for i in 0..individuals {
                let nominal = terms.nominal(IndividualId(i as u32));
                let not = terms.not(nominal);
                terms.all(role, not);
            }
            CompiledAtom::Role {
                role,
                from,
                to,
                safe: roles.sub_role_chains(role).is_empty(),
            }
        }
        Atom::Same(a, b) => {
            for arg in [a, b] {
                if let Arg::Individual(i) = arg {
                    terms.nominal(i);
                }
            }
            CompiledAtom::Same(a, b)
        }
        Atom::Different(a, b) => CompiledAtom::Different(a, b),
    };
    let mut out = Vec::new();
    for (n, rule) in rules.iter().enumerate() {
        let why = origins.map_or_else(DepSet::empty, |o| Origins::why(&o.rules, n));
        let body: Vec<_> = rule.body.iter().map(|a| atom(terms, a)).collect();
        let heads: Vec<Option<CompiledAtom>> = if rule.head.is_empty() {
            vec![None]
        } else {
            rule.head.iter().map(|a| Some(atom(terms, a))).collect()
        };
        for head in heads {
            out.push(CompiledRule {
                body: body.clone(),
                head,
                vars: rule.vars,
                why: why.clone(),
            });
        }
    }
    out
}

/// The individuals of a pass: one for each node, the first to name it.
type Universe = Vec<IndividualId>;

/// The most instances of one rule to look at in a pass. Looking at one costs a microsecond or
/// more, so this is a quarter of an hour; a rule with more has too many variables that no safe
/// atom binds (a role with a chain makes its atom unsafe), and Pellet would not finish either.
const MAX_INSTANCES: u128 = 1_000_000_000;

/// The bindings of a rule from its safe atoms, and the variables left to take every individual.
#[derive(Default)]
struct Bindings {
    partial: Vec<Vec<Option<IndividualId>>>,
    free: Vec<usize>,
}

impl Bindings {
    /// How many instances there are, with `universe` individuals to choose from.
    fn count(&self, universe: usize) -> u128 {
        let each = (universe as u128).saturating_pow(self.free.len() as u32);
        (self.partial.len() as u128).saturating_mul(each)
    }
}

/// Step `digits`, a number in base `base`, to the next; false after the last.
fn next_digits(digits: &mut [usize], base: usize) -> bool {
    for d in digits.iter_mut() {
        *d += 1;
        if *d < base {
            return true;
        }
        *d = 0;
    }
    false
}

impl Completion<'_> {
    /// Whether the knowledge base has rules to run.
    pub(crate) fn has_swrl_rules(&self) -> bool {
        !self.rules.is_empty()
    }

    /// Apply every rule instance that is not yet satisfied, once over. True if anything changed
    /// (the graph is closed, or has more to expand: the caller expands it and calls again).
    pub(crate) fn apply_swrl_rules(&mut self) -> bool {
        let start = self.graph.version();
        let universe = self.universe();
        if self.close_if_keys_overfull(&universe) {
            return true;
        }
        let Some(&first) = universe.first() else {
            return false;
        };
        // Where a clash that stops the run is put.
        let anchor = self.node_of(first);
        let mut ticker = Ticker::default();
        for r in 0..self.rules.len() {
            let rule = self.rules[r].clone();
            let joined = self.bindings(&rule, &universe);
            let count = joined.count(universe.len());
            if count > MAX_INSTANCES {
                self.refuse(
                    anchor,
                    DepSet::independent(),
                    format!(
                        "a rule with {} variables that no safe atom binds has {count} instances",
                        joined.free.len()
                    ),
                );
                return true;
            }
            for partial in &joined.partial {
                let mut binding: Vec<Option<IndividualId>> = partial.clone();
                let mut digits = vec![0; joined.free.len()];
                loop {
                    for (&v, &d) in joined.free.iter().zip(&digits) {
                        binding[v] = Some(universe[d]);
                    }
                    let full: Vec<IndividualId> = binding
                        .iter()
                        .map(|i| i.expect("every variable is bound"))
                        .collect();
                    self.apply_instance(r, &rule, &full);
                    if self.is_closed() || self.is_interrupted(anchor, &mut ticker) {
                        return true;
                    }
                    if !next_digits(&mut digits, universe.len()) {
                        break;
                    }
                }
            }
        }
        self.graph.version() != start
    }

    /// The individuals rules range over: the named ones, each node once.
    fn universe(&self) -> Universe {
        let mut seen = HashSet::default();
        (0..self.individual_count)
            .map(|i| IndividualId(i as u32))
            .filter(|&i| seen.insert(self.node_of(i).0))
            .collect()
    }

    /// The node standing for `i` now, and what its merge depends on.
    fn resolve(&self, i: IndividualId) -> (NodeId, DepSet) {
        let node = self
            .graph
            .node_by_name(i)
            .expect("every individual is a node");
        (
            self.graph.same(node),
            self.graph.merge_dependency(node, true),
        )
    }

    fn node_of(&self, i: IndividualId) -> NodeId {
        self.resolve(i).0
    }

    // ----- bindings (Pellet `BindingGenerator`, `rete`) -----

    /// The assignments of individuals to the variables of `rule` that satisfy its safe atoms
    /// against the facts known now. The other variables take every individual: they are left
    /// out of the assignments and named in [`Bindings::free`], since their product is too large
    /// to hold when there are many (TASK-371).
    fn bindings(&self, rule: &CompiledRule, universe: &Universe) -> Bindings {
        let mut partial: Vec<Vec<Option<IndividualId>>> = vec![vec![None; rule.vars]];
        let mut pending: Vec<&CompiledAtom> = rule.body.iter().filter(|a| a.is_safe()).collect();
        let mut bound: HashSet<usize> = HashSet::default();
        while !pending.is_empty() {
            // Prefer an atom that shares a variable with those joined already.
            let next = pending
                .iter()
                .position(|a| a.vars().any(|v| bound.contains(&v)))
                .unwrap_or(0);
            let atom = pending.remove(next);
            partial = partial
                .into_iter()
                .flat_map(|b| self.extend(atom, b, universe))
                .collect();
            bound.extend(atom.vars());
            if partial.is_empty() {
                return Bindings::default();
            }
        }
        let free = (0..rule.vars).filter(|v| !bound.contains(v)).collect();
        Bindings { partial, free }
    }

    /// The ways to bind the variables of the safe `atom` that `binding` leaves open so that it
    /// holds in the graph.
    fn extend(
        &self,
        atom: &CompiledAtom,
        binding: Vec<Option<IndividualId>>,
        universe: &Universe,
    ) -> Vec<Vec<Option<IndividualId>>> {
        let value = |a: Arg, b: &[Option<IndividualId>]| match a {
            Arg::Individual(i) => Some(i),
            Arg::Var(v) => b[v],
        };
        let set = |a: Arg, i: IndividualId, b: &mut Vec<Option<IndividualId>>| {
            if let Arg::Var(v) = a {
                b[v] = Some(i);
            }
        };
        let holds = |b: &[Option<IndividualId>]| {
            let bound: Vec<IndividualId> = b.iter().map(|i| i.unwrap_or(IndividualId(0))).collect();
            self.atom_true(atom, &bound).is_some()
        };
        match *atom {
            CompiledAtom::Class { arg, .. } => {
                let candidates: Vec<IndividualId> = match value(arg, &binding) {
                    Some(i) => vec![i],
                    None => universe.clone(),
                };
                candidates
                    .into_iter()
                    .filter_map(|i| {
                        let mut b = binding.clone();
                        set(arg, i, &mut b);
                        holds(&b).then_some(b)
                    })
                    .collect()
            }
            CompiledAtom::Role { role, from, to, .. } => {
                let sources: Vec<IndividualId> = match value(from, &binding) {
                    Some(i) => vec![i],
                    None => universe.clone(),
                };
                let mut out = Vec::new();
                for x in sources {
                    let nx = self.node_of(x);
                    for n in self.graph.r_neighbors(self.roles, nx, role) {
                        let n = self.graph.same(n);
                        // `to` is bound already, or any individual whose node this is.
                        let targets: Vec<IndividualId> = match value(to, &binding) {
                            Some(y) => vec![y],
                            None => universe
                                .iter()
                                .copied()
                                .filter(|&y| self.node_of(y) == n)
                                .collect(),
                        };
                        for y in targets {
                            let mut b = binding.clone();
                            set(from, x, &mut b);
                            set(to, y, &mut b);
                            if holds(&b) && !out.contains(&b) {
                                out.push(b);
                            }
                        }
                    }
                }
                out
            }
            CompiledAtom::Same(a, b2) => {
                let xs: Vec<IndividualId> = match value(a, &binding) {
                    Some(i) => vec![i],
                    None => universe.clone(),
                };
                let ys: Vec<IndividualId> = match value(b2, &binding) {
                    Some(i) => vec![i],
                    None => universe.clone(),
                };
                let mut out = Vec::new();
                for &x in &xs {
                    for &y in &ys {
                        let mut b = binding.clone();
                        set(a, x, &mut b);
                        set(b2, y, &mut b);
                        if holds(&b) && !out.contains(&b) {
                            out.push(b);
                        }
                    }
                }
                out
            }
            CompiledAtom::Different(..) => unreachable!("a different atom is not safe"),
        }
    }

    // ----- atoms (Pellet `TrivialSatisfactionHelpers`) -----

    fn arg(&self, a: Arg, binding: &[IndividualId]) -> IndividualId {
        match a {
            Arg::Individual(i) => i,
            Arg::Var(v) => binding[v],
        }
    }

    /// What the atom depends on if it holds at `binding`.
    fn atom_true(&self, atom: &CompiledAtom, binding: &[IndividualId]) -> Option<DepSet> {
        match *atom {
            CompiledAtom::Class { pos, arg, .. } => {
                let (n, ds) = self.resolve(self.arg(arg, binding));
                self.graph.node(n).depends(pos).map(|d| d.union(&ds))
            }
            CompiledAtom::Role { role, from, to, .. } => {
                let ((nx, dx), (ny, dy)) = (
                    self.resolve(self.arg(from, binding)),
                    self.resolve(self.arg(to, binding)),
                );
                self.graph
                    .r_neighbor_ends(self.roles, nx, role)
                    .find(|&(_, n)| self.graph.same(n) == ny)
                    .map(|(e, _)| {
                        // The edge may be of a sub-role (or an inverse one) of the atom's role.
                        self.graph
                            .neighbor_edge_ds(self.roles, nx, e, role)
                            .union(&dx)
                            .union(&dy)
                    })
            }
            CompiledAtom::Same(a, b) => {
                let (y, x) = (self.arg(b, binding), self.arg(a, binding));
                let ((nx, dx), (ny, dy)) = (self.resolve(x), self.resolve(y));
                if nx == ny {
                    return Some(dx.union(&dy));
                }
                // `{y}` at `x` makes them the same as soon as the nominal rule has run.
                let nominal = self.terms.find_nominal(y)?;
                self.graph
                    .node(nx)
                    .depends(nominal)
                    .map(|d| d.union(&dx).union(&dy))
            }
            CompiledAtom::Different(a, b) => {
                let ((nx, dx), (ny, dy)) = (
                    self.resolve(self.arg(a, binding)),
                    self.resolve(self.arg(b, binding)),
                );
                self.graph
                    .difference_dependency(nx, ny)
                    .map(|d| d.union(&dx).union(&dy))
            }
        }
    }

    /// Whether the atom is false at `binding` in the graph, or in the model it stands for, so a
    /// rule with it in the body is satisfied.
    fn atom_false(&self, atom: &CompiledAtom, binding: &[IndividualId]) -> bool {
        match *atom {
            CompiledAtom::Class { pos, neg, arg, .. } => {
                let n = self.node_of(self.arg(arg, binding));
                self.graph.node(n).has_type(neg) || self.does_without_data_value(n, pos)
            }
            CompiledAtom::Role { role, from, to, .. } => {
                let nx = self.node_of(self.arg(from, binding));
                self.not_role_term(role, self.arg(to, binding))
                    .is_some_and(|t| self.graph.node(nx).has_type(t))
            }
            CompiledAtom::Same(a, b) => {
                let (nx, ny) = (
                    self.node_of(self.arg(a, binding)),
                    self.node_of(self.arg(b, binding)),
                );
                self.graph.is_different(nx, ny)
            }
            CompiledAtom::Different(a, b) => {
                self.atom_true(&CompiledAtom::Same(a, b), binding).is_some()
            }
        }
    }

    /// `all(role, not {y})`, which says `role(x, y)` is false at `x`.
    fn not_role_term(&self, role: RoleExpr, y: IndividualId) -> Option<TermId> {
        let nominal = self.terms.find_nominal(y)?;
        let not = self.terms.find_not(nominal)?;
        self.terms.find_all(role, not)
    }

    /// Make the atom, or its negation, hold at `binding`.
    fn assert_atom(
        &mut self,
        atom: &CompiledAtom,
        binding: &[IndividualId],
        negated: bool,
        ds: &DepSet,
    ) {
        match *atom {
            CompiledAtom::Class { pos, neg, arg, .. } => {
                let (n, mds) = self.resolve(self.arg(arg, binding));
                self.add_type(n, if negated { neg } else { pos }, ds.union(&mds));
            }
            CompiledAtom::Role { role, from, to, .. } => {
                let (y, x) = (self.arg(to, binding), self.arg(from, binding));
                let ((nx, dx), (ny, dy)) = (self.resolve(x), self.resolve(y));
                if negated {
                    let not = self
                        .not_role_term(role, y)
                        .expect("interned by `compile` for every individual");
                    self.add_type(nx, not, ds.union(&dx));
                } else {
                    self.add_edge(nx, role, ny, ds.union(&dx).union(&dy));
                }
            }
            CompiledAtom::Same(a, b) => self.assert_same_or_different(a, b, negated, binding, ds),
            CompiledAtom::Different(a, b) => {
                self.assert_same_or_different(a, b, !negated, binding, ds)
            }
        }
    }

    /// Make two individuals the same (the nominal rule merges them) or different.
    fn assert_same_or_different(
        &mut self,
        a: Arg,
        b: Arg,
        different: bool,
        binding: &[IndividualId],
        ds: &DepSet,
    ) {
        let (y, x) = (self.arg(b, binding), self.arg(a, binding));
        let ((nx, dx), (ny, dy)) = (self.resolve(x), self.resolve(y));
        let ds = ds.union(&dx).union(&dy);
        if different {
            self.graph.set_different(nx, ny, ds);
        } else {
            let nominal = self
                .terms
                .find_nominal(y)
                .expect("interned with the individuals");
            self.add_type(nx, nominal, ds);
        }
    }

    // ----- instances (Pellet `ContinuousRulesStrategy.createDisjunctionsFromBinding`) -----

    /// Apply the instance of `rule` at `binding` if it is not satisfied.
    fn apply_instance(&mut self, index: usize, rule: &CompiledRule, binding: &[IndividualId]) {
        if self.is_closed() {
            return;
        }
        if rule.body.iter().any(|a| self.atom_false(a, binding)) {
            return;
        }
        let mut ds = DepSet::independent().union(&rule.why);
        // The individuals the instance is about have to exist.
        for i in binding {
            if let Some(why) = self.individual_why.get(i.0 as usize) {
                ds = ds.union(why);
            }
        }
        let mut open = Vec::new();
        for (i, atom) in rule.body.iter().enumerate() {
            match self.atom_true(atom, binding) {
                Some(d) => ds = ds.union(&d),
                None => open.push(i),
            }
        }
        if let Some(head) = &rule.head {
            if self.atom_true(head, binding).is_some() {
                return;
            }
        }
        if open.is_empty() {
            match &rule.head {
                Some(head) => self.assert_atom(head, binding, false, &ds),
                None => {
                    let node = self.rule_node(rule, binding);
                    self.graph.set_clash(Clash::unexplained(node, ds));
                }
            }
            return;
        }
        let mut alternatives: Vec<Alternative> =
            open.into_iter().map(Alternative::NotBody).collect();
        if rule.head.is_some() {
            alternatives.push(Alternative::Head);
            // A key over data values that no assertion gives: merging first finds a model at
            // once where individuals may be the same, whereas taking values away from one
            // after another is a search for one.
            if alternatives
                .iter()
                .any(|a| matches!(a, Alternative::NotBody(i) if self.is_data_value(&rule.body[*i])))
            {
                alternatives.rotate_right(1);
            }
        }
        if let [Alternative::NotBody(i)] = alternatives[..] {
            self.assert_atom(&rule.body[i], binding, true, &ds);
            return;
        }
        let node = self.rule_node(rule, binding);
        let binding = binding.to_vec();
        self.open_branch(|number, mark| {
            Branch::rule(number, mark, node, (index, binding, alternatives), ds)
        });
    }

    /// Whether the atom is `some(p, value)` over a data property.
    fn is_data_value(&self, atom: &CompiledAtom) -> bool {
        matches!(atom, CompiledAtom::Class { pos, .. }
            if matches!(*self.terms.get(*pos), Term::Some(_, filler)
                if matches!(self.terms.get(filler), Term::DataValue(_))))
    }

    /// A node to attach a clash of the instance to: the first argument of its first atom.
    fn rule_node(&self, rule: &CompiledRule, binding: &[IndividualId]) -> NodeId {
        let first = rule
            .body
            .iter()
            .chain(rule.head.iter())
            .flat_map(|a| a.args())
            .flatten()
            .next();
        match first {
            Some(a) => self.node_of(self.arg(a, binding)),
            None => NodeId(0),
        }
    }

    /// Try alternative `alternative` of the instance of rule `index` at `binding`, which depends
    /// on `ds`.
    pub(crate) fn assert_alternative(
        &mut self,
        index: usize,
        binding: &[IndividualId],
        alternative: Alternative,
        ds: &DepSet,
    ) {
        let rule = self.rules[index].clone();
        match alternative {
            Alternative::NotBody(i) => self.assert_atom(&rule.body[i], binding, true, ds),
            Alternative::Head => {
                let head = rule.head.as_ref().expect("a head alternative has a head");
                self.assert_atom(head, binding, false, ds);
            }
        }
    }
}

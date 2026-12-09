//! One satisfiability or consistency test (Pellet `ABox.isSatisfiable` and `ABox.isConsistent`,
//! with the strategy choice of `KnowledgeBase.chooseStrategy` reduced to the only strategy so
//! far).

use crate::datatypes::DatatypeReasoner;
use crate::expressivity::Expressivity;
use crate::kb::abox::{AboxStamp, Assertion, Assertions};
use crate::kb::rbox::RoleBox;
use crate::kb::Origins;
use crate::options::{Control, Ticker};
use crate::rules::{DataKey, Rule};
use crate::tableau::branch::{Branch, DisjunctStats};
use crate::tableau::cache::{key_of, CachedNode, ConceptCache, Safety};
use crate::tableau::choice::{Choice, Strategy};
use crate::tableau::completion::caching::Caching;
use crate::tableau::completion::rule::{all_values, swrl};
use crate::tableau::completion::strategy::{Addition, Completion};
use crate::tableau::depset::DepSet;
use crate::tableau::graph::Graph;
use crate::tbox::tu::Range;
use crate::tbox::unfolder::Unfolder;
use crate::terms::{IndividualId, TermId, Terms};
use crate::Error;

/// Is `concept`, in negation normal form, satisfiable with respect to the TBox, the role box
/// and the ranges the TBox absorbed?
///
/// The rules cover SHOIQ and the role axioms of SROIQ: ALC with sub-roles, domains and ranges,
/// inverse, transitive, reflexive, irreflexive, asymmetric and disjoint roles, role chains,
/// `Self`, qualified number restrictions, functional roles and nominals. A nominal is the
/// individual it names, so a test that mentions one needs the asserted individuals too (see
/// [`Individuals`]); this function has none. Role chains that are not regular are `Error`.
pub fn is_satisfiable(
    expressivity: &Expressivity,
    terms: &mut Terms,
    unfolder: &Unfolder,
    roles: &RoleBox,
    ranges: &[Range],
    concept: TermId,
) -> Result<bool, Error> {
    let test = Test {
        expressivity,
        unfolder,
        roles,
        ranges,
        datatypes: &DatatypeReasoner::new(),
        concept: Some(concept),
        individuals: None,
    };
    run(terms, test, &mut Carried::default(), None, None)
}

/// What the tests of one knowledge base state hand on to the next.
#[derive(Debug, Default)]
pub struct Carried {
    /// How many terms are closed under transitivity for the role box (see
    /// [`all_values::close_under_chains`]); 0 for a new role box.
    pub chains_closed: usize,
    /// Whether one of those terms is a restriction with a step over the top role.
    pub universals_over_top: bool,
    /// How often each alternative of a disjunction failed: the tests share them, as the ABoxes
    /// Pellet copies for a test share `disjBranchStats`, so what one test learns orders the
    /// alternatives of the next. Only the order changes, never an answer.
    pub disjunct_stats: DisjunctStats,
    /// The completed ABox for each kind of test, to start a concept test or an instance check
    /// from (see [`AboxBase`]).
    bases: Vec<AboxBase>,
}

/// The ABox completed once, with nothing added, for the tests of one expressivity (Pellet
/// copies the completed ABox for each satisfiability test and instance check). A test clones it
/// and adds its own root node or classes, instead of making every individual a node again.
#[derive(Debug)]
struct AboxBase {
    /// Of the tests it is for, [without names](Expressivity::without_names): each instance check
    /// with a nominal of its own would otherwise complete the ABox again.
    expressivity: Expressivity,
    /// The size of the ABox it was made from.
    stamp: AboxStamp,
    /// None if the ABox cannot be reused: it is inconsistent.
    completed: Option<CompletedAbox>,
}

/// A completed ABox with the branches it left open. A test that starts from it carries on the
/// search, and a clash that backtracks into one of the branches makes the test's addition again
/// (see [`Completion::from_completed_abox`]); the graph keeps its undo trail for that.
#[derive(Clone, Debug)]
struct CompletedAbox {
    graph: Graph,
    branches: Vec<Branch>,
}

impl Carried {
    /// How many kinds of test to keep a completed ABox for.
    const MAX_BASES: usize = 8;

    fn base_for(&self, ex: &Expressivity, individuals: &Individuals<'_>) -> Option<&AboxBase> {
        let ex = ex.without_names();
        self.bases
            .iter()
            .find(|b| b.expressivity == ex && b.stamp == individuals.stamp())
    }
}

/// What a test needs to use the concept cache.
pub struct Caches<'a> {
    pub cache: &'a mut ConceptCache,
    /// For the expressivity of the KB and the concept tested.
    pub safety: Safety,
    /// Look the concept up first, and cache what is found about it (Pellet's `cacheModel`);
    /// otherwise only the nodes of the tableau use the cache (a subsumption test).
    pub cache_model: bool,
}

/// The asserted individuals a test starts from (the ABox of the knowledge base): each is a
/// node, with the classes and roles asserted of it, the same and different ones.
#[derive(Clone, Copy)]
pub struct Individuals<'a> {
    /// How many individuals the knowledge base has: each is a node, since an individual named
    /// only in a class expression still is an element every axiom holds for.
    pub count: usize,
    pub assertions: &'a Assertions,
    /// Classes the TBox absorbed onto individuals (`{a} subClassOf C`).
    pub absorbed: &'a [(IndividualId, TermId)],
    /// The axioms behind each of `absorbed`; empty unless tracing.
    pub absorbed_why: &'a [DepSet],
    /// More class assertions, for an instance check (one) or a partition test (several).
    pub extra: &'a [(IndividualId, TermId)],
    /// The DL-safe rules to apply to the individuals.
    pub rules: &'a [Rule],
    /// The keys among them to check as a whole.
    pub data_keys: &'a [DataKey],
    /// Where the assertions and rules came from, in a tracing run: the facts they give the
    /// tableau then name the ontology axiom.
    pub origins: Option<&'a Origins>,
}

impl Individuals<'_> {
    /// The size of the ABox, as [`AboxStamp`] has it.
    fn stamp(&self) -> AboxStamp {
        AboxStamp {
            individuals: self.count,
            assertions: self.assertions.len(),
        }
    }

    /// The set naming the ontology axiom of assertion `i`; empty unless tracing.
    fn assertion_why(&self, i: usize) -> DepSet {
        self.origins
            .map_or_else(DepSet::empty, |o| Origins::why(&o.abox, i))
    }

    /// The sets naming the ontology axiom that first mentioned each individual; empty unless
    /// tracing.
    fn existence_whys(&self) -> Vec<DepSet> {
        self.origins
            .map_or_else(Vec::new, |o| Origins::whys(&o.individuals, self.count))
    }

    /// Whether there is nothing to make a node of.
    fn is_empty(&self) -> bool {
        self.count == 0 && self.extra.is_empty()
    }
}

/// The pieces of a test, which the knowledge base prepares once and a test only reads.
#[derive(Clone, Copy)]
pub struct Test<'a> {
    /// The expressivity of the KB, and of the concept tested: it chooses strategy and blocking.
    pub expressivity: &'a Expressivity,
    pub unfolder: &'a Unfolder,
    pub roles: &'a RoleBox,
    pub ranges: &'a [Range],
    /// The datatype reasoner, for the literal nodes of data properties.
    pub datatypes: &'a DatatypeReasoner,
    /// A concept to be satisfied by a node of its own; none for a consistency check.
    pub concept: Option<TermId>,
    pub individuals: Option<&'a Individuals<'a>>,
}

/// [`is_satisfiable`] for a caller that tests many concepts against one role box: `carried`
/// is what the earlier tests left (a new one for each role box). `caches` is the
/// concept cache to use, if any (Pellet `ABox.isSatisfiable`), and `control` the run to stop
/// when it says so. A test with individuals does not use the cache.
pub fn run(
    terms: &mut Terms,
    test: Test<'_>,
    carried: &mut Carried,
    caches: Option<Caches<'_>>,
    control: Option<&Control>,
) -> Result<bool, Error> {
    run_with_clash(terms, test, carried, caches, control).map(|(satisfiable, _)| satisfiable)
}

/// [`run`], and for an unsatisfiable test the dependency set of the clash that ended it, with
/// no branch left: with a tracing role box ([`RoleBox::with_tracing`]) it names the role axioms
/// the contradiction used. Not yet a justification. A test
/// answered from the cache has no clash.
pub(crate) fn run_with_clash(
    terms: &mut Terms,
    test: Test<'_>,
    carried: &mut Carried,
    caches: Option<Caches<'_>>,
    control: Option<&Control>,
) -> Result<(bool, Option<DepSet>), Error> {
    let (satisfiable, graph) = run_graph(terms, test, carried, caches, control)?;
    let clash = graph
        .and_then(|g| g.clash().map(|c| c.ds.clone()))
        .filter(|_| !satisfiable);
    Ok((satisfiable, clash))
}

/// [`run`], and the completed graph (none for a test answered from the cache): the clashing
/// graph of an unsatisfiable test, otherwise a model.
pub(crate) fn run_graph(
    terms: &mut Terms,
    test: Test<'_>,
    carried: &mut Carried,
    caches: Option<Caches<'_>>,
    control: Option<&Control>,
) -> Result<(bool, Option<Graph>), Error> {
    if let Some(control) = control {
        control.test_started()?;
    }
    let base = match test.individuals.filter(|i| reuses_abox(&test, i)) {
        Some(individuals) => abox_base(terms, &test, individuals, carried, control)?,
        None => None,
    };
    run_on(terms, test, carried, caches, control, base)
        .map(|(satisfiable, graph, _)| (satisfiable, graph))
}

/// Whether tests can start from the ABox of `individuals` completed once: there are no rules
/// or trace to apply to it.
fn can_complete_once(individuals: &Individuals<'_>) -> bool {
    individuals.rules.is_empty() && individuals.origins.is_none()
}

/// Whether `test` starts from the completed ABox: it adds to it either a concept (a root node
/// of its own) or classes of individuals (an instance check), as Pellet's `ABox.isConsistent`
/// copies its pseudo-model for both. A consistency check adds nothing, and completes the ABox
/// itself.
fn reuses_abox(test: &Test<'_>, individuals: &Individuals<'_>) -> bool {
    can_complete_once(individuals) && test.concept.is_some() == individuals.extra.is_empty()
}

/// A clash-free completed graph of the ABox, for a consistency `test` (no concept, nothing
/// added); none if it is inconsistent. It is kept for the tests that start from it, so that
/// asking for a model first costs them nothing.
pub(crate) fn completed_abox(
    terms: &mut Terms,
    test: Test<'_>,
    carried: &mut Carried,
    control: Option<&Control>,
) -> Result<Option<Graph>, Error> {
    match test.individuals.filter(|i| can_complete_once(i)) {
        Some(individuals) => {
            if let Some(control) = control {
                control.test_started()?;
            }
            let base = abox_base(terms, &test, individuals, carried, control)?;
            Ok(base.map(|b| b.graph))
        }
        None => {
            let (satisfiable, graph) = run_graph(terms, test, carried, None, control)?;
            Ok(graph.filter(|_| satisfiable))
        }
    }
}

/// A copy of the ABox completed for `test`, made on first use; none if it cannot be reused.
fn abox_base(
    terms: &mut Terms,
    test: &Test<'_>,
    individuals: &Individuals<'_>,
    carried: &mut Carried,
    control: Option<&Control>,
) -> Result<Option<CompletedAbox>, Error> {
    if let Some(base) = carried.base_for(test.expressivity, individuals) {
        return Ok(base.completed.clone());
    }
    let alone = Individuals {
        extra: &[],
        ..*individuals
    };
    let (satisfiable, graph, branches) = run_on(
        terms,
        Test {
            concept: None,
            individuals: Some(&alone),
            ..*test
        },
        carried,
        None,
        control,
        None,
    )?;
    let completed = graph.filter(|_| satisfiable).map(|mut graph| {
        if branches.is_empty() {
            graph.forget_history();
        }
        CompletedAbox { graph, branches }
    });
    if carried.bases.len() == Carried::MAX_BASES {
        carried.bases.remove(0);
    }
    carried.bases.push(AboxBase {
        expressivity: test.expressivity.without_names(),
        stamp: individuals.stamp(),
        completed: completed.clone(),
    });
    Ok(completed)
}

/// [`run_graph`] from `base`, a completed ABox, when there is one, and the branches left open.
fn run_on(
    terms: &mut Terms,
    test: Test<'_>,
    carried: &mut Carried,
    mut caches: Option<Caches<'_>>,
    control: Option<&Control>,
    base: Option<CompletedAbox>,
) -> Result<(bool, Option<Graph>, Vec<Branch>), Error> {
    let individuals = test.individuals;
    let t_prepare = crate::prof::time(crate::prof::Phase::Prepare);
    let strategy = Strategy::choose(
        test.expressivity,
        Choice {
            rules: individuals.is_some_and(|i| !i.rules.is_empty()),
            concept_satisfiability: test.concept.is_some() && individuals.is_none(),
            full_datatype_reasoning: control.is_none_or(|c| c.options().full_datatype_reasoning),
        },
    );
    // Only the caching strategy looks concepts up and caches them.
    caches = caches.filter(|_| strategy == Strategy::EmptySriq);
    let rules = individuals
        .filter(|_| strategy == Strategy::ContinuousRules)
        .map(|i| {
            swrl::compile(
                terms,
                test.unfolder,
                test.roles,
                i.rules,
                i.count,
                i.origins,
            )
        })
        .unwrap_or_default();
    let data_keys = individuals
        .filter(|_| strategy == Strategy::ContinuousRules)
        .map(|i| swrl::compile_keys(terms, i.data_keys, i.origins))
        .unwrap_or_default();
    intern_complements(terms);
    let classes = prepare_individuals(terms, test.roles, test.individuals, base.is_none());
    // Last, so that the universals the two steps above intern (the negation normal form of
    // an assertion, say) are closed too.
    all_values::close_under_chains(
        terms,
        test.roles,
        &mut carried.chains_closed,
        &mut carried.universals_over_top,
    )?;
    let terms = &*terms;
    let key = test.concept.map(|c| key_of(terms, c));
    drop(t_prepare);
    let t_lookup = crate::prof::time(crate::prof::Phase::Lookup);
    if let (Some(c), Some(key)) = (caches.as_mut().filter(|c| c.cache_model), key.as_ref()) {
        if let Some(known) = c.cache.get(key).filter(|k| k.is_complete()) {
            return Ok((!known.is_bottom(), None, Vec::new()));
        }
    }
    drop(t_lookup);
    let t_setup = crate::prof::time(crate::prof::Phase::Setup);
    // A consistency check with no individuals tests `Top` at a node of its own (Pellet's
    // `emptyConsistencyCheck`), so that a TBox with no model is found.
    let concept = test.concept.or_else(|| {
        test.individuals
            .is_none_or(|i| i.is_empty())
            .then_some(Terms::TOP)
    });
    let from_base = base.is_some();
    let (graph, open_branches) = base.map_or_else(Default::default, |b| (b.graph, b.branches));
    let mut completion = Completion::new(
        test.expressivity,
        graph,
        terms,
        test.unfolder,
        test.roles,
        test.ranges,
    )
    .with_datatypes(test.datatypes)
    .with_disjunct_stats(std::mem::take(&mut carried.disjunct_stats))
    .with_universals_over_top(carried.universals_over_top);
    if let Some(control) = control {
        completion = completion.with_control(control);
    }
    if let Some(c) = caches.as_mut() {
        completion = completion.with_caching(Caching::new(&mut *c.cache, c.safety.clone()));
    }
    let root = if from_base {
        let addition = match concept {
            Some(concept) => Addition::Root(concept),
            None => Addition::Types(classes.iter().map(|&(i, class, _)| (i, class)).collect()),
        };
        completion = completion.from_completed_abox(open_branches, addition);
        None
    } else {
        let root = concept.map(|c| completion.seed_root(c));
        if let Some(individuals) = test.individuals {
            completion = completion.with_rules(
                rules,
                data_keys,
                individuals.count,
                individuals.existence_whys(),
            );
            // A run stopped here is reported by `complete`.
            let _ = load_individuals(&mut completion, individuals, &classes);
        }
        root
    };
    drop(t_setup);
    let t_complete = crate::prof::time(crate::prof::Phase::Complete);
    let satisfiable = completion.complete();
    drop(t_complete);
    // Handed on also by a run that was stopped.
    carried.disjunct_stats = completion.take_disjunct_stats();
    let satisfiable = satisfiable?;
    let t_into = crate::prof::time(crate::prof::Phase::IntoGraph);
    // The root of a test from a completed ABox, which a backtrack may have made again.
    let root = completion.reseeded_root().or(root);
    let (graph, branches) = completion.into_parts();
    drop(t_into);
    if let (Some(c), Some(key), Some(root)) = (caches.filter(|c| c.cache_model), key, root) {
        let _t = crate::prof::time(crate::prof::Phase::CachePut);
        if satisfiable {
            let node = CachedNode::from_graph(terms, &graph, root);
            c.cache.put(terms, key, node);
        } else {
            c.cache.put_sat(terms, &key, false);
        }
    }
    Ok((satisfiable, Some(graph), branches))
}

/// Intern the complement of every filler of an existential or number restriction: the choose
/// rule and the blocking conditions look for them in labels and, with the terms shared and
/// read-only during the test, cannot make them.
fn intern_complements(terms: &mut Terms) {
    if terms.number_restrictions().0 {
        terms.intern_filler_complements();
    }
}

/// What the test makes of the asserted individuals before the terms become read-only: their
/// class assertions in negation normal form, and the terms the nominal and guess rules need.
/// `load` is false when the individuals are in a graph already, which needs only the latter and
/// the classes the test adds.
fn prepare_individuals(
    terms: &mut Terms,
    roles: &RoleBox,
    individuals: Option<&Individuals<'_>>,
    load: bool,
) -> Vec<(IndividualId, TermId, DepSet)> {
    if terms.has_nominals() || individuals.is_some() {
        // The guess rule adds `min(m, r, C)` and `max(m, r, C)` to a nominal, and one
        // `min(1, s, Top)` and `max(1, s, Top)` for each inverse functional role.
        if terms.number_restrictions().0 {
            terms.intern_guess_terms();
        }
        for &s in roles.functional_roles() {
            terms.min(1, s, Terms::TOP);
            terms.max(1, s, Terms::TOP);
        }
    }
    let Some(individuals) = individuals else {
        return Vec::new();
    };
    let mut classes = Vec::new();
    if load {
        classes.extend(
            (individuals.absorbed.iter().enumerate()).map(|(i, &(a, class))| {
                let why = individuals.absorbed_why.get(i).cloned().unwrap_or_default();
                (a, class, why)
            }),
        );
        for (i, a) in individuals.assertions.iter().enumerate() {
            if let Assertion::Class { individual, class } = a {
                classes.push((*individual, terms.nnf(*class), individuals.assertion_why(i)));
            }
        }
    }
    for &(individual, class) in individuals.extra {
        classes.push((individual, terms.nnf(class), DepSet::empty()));
    }
    for i in 0..individuals.count {
        terms.nominal(IndividualId(i as u32));
    }
    classes
}

/// Make the asserted individuals nodes of the graph (Pellet `CompletionStrategy.initialize`
/// over the ABox): the ones asserted the same are merged, then differences, classes and roles
/// are added to the nodes that stand for them. `None` if the run was stopped part way: the
/// differences alone grow with the square of the individuals told apart.
fn load_individuals(
    c: &mut Completion<'_>,
    individuals: &Individuals<'_>,
    classes: &[(IndividualId, TermId, DepSet)],
) -> Option<()> {
    let mut ticker = Ticker::default();
    // Every step of every loop below looks up a node, so this is where the run is stopped.
    let mut node = |c: &mut Completion<'_>, i| {
        let (node, ds) = c.individual_representative(i);
        (!c.is_interrupted(node, &mut ticker)).then_some((node, ds))
    };
    // Each assertion depends on its own ontology axiom when tracing, on nothing otherwise.
    let why = |i: usize| DepSet::independent().union(&individuals.assertion_why(i));
    for i in 0..individuals.count {
        node(c, IndividualId(i as u32))?;
    }
    for (i, a) in individuals.assertions.iter().enumerate() {
        if let Assertion::Same(x, y) = a {
            let ((x, x_ds), (y, y_ds)) = (node(c, *x)?, node(c, *y)?);
            c.merge_to(x, y, why(i).union(&x_ds).union(&y_ds));
        }
    }
    for (i, a) in individuals.assertions.iter().enumerate() {
        match a {
            Assertion::Different(members) => {
                for (k, &x) in members.iter().enumerate() {
                    for &y in &members[k + 1..] {
                        let ((x, x_ds), (y, y_ds)) = (node(c, x)?, node(c, y)?);
                        c.graph_mut()
                            .set_different(x, y, why(i).union(&x_ds).union(&y_ds));
                    }
                }
            }
            Assertion::Role { role, from, to } => {
                let ((from, from_ds), (to, to_ds)) = (node(c, *from)?, node(c, *to)?);
                c.add_edge(from, *role, to, why(i).union(&from_ds).union(&to_ds));
            }
            Assertion::Data { role, from, value } => {
                let (from, from_ds) = node(c, *from)?;
                if let Some(literal) = c.valued_literal(*value, from) {
                    c.add_edge(from, *role, literal, why(i).union(&from_ds));
                }
            }
            Assertion::Class { .. } | Assertion::Same(..) => {}
        }
    }
    for (i, class, class_why) in classes {
        let (n, n_ds) = node(c, *i)?;
        c.add_type(
            n,
            *class,
            DepSet::independent().union(class_why).union(&n_ds),
        );
    }
    Some(())
}

#[cfg(test)]
mod trace_tests;

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use super::*;
    use crate::kb::abox::Assertions;
    use crate::kb::rbox::RoleAxioms;
    use crate::options::{Interruption, Options};
    use crate::tbox::Axiom;
    use crate::terms::{ClassId, IndividualId, RoleExpr, RoleId, Term};

    /// The expressivity that asks for the most careful blocking, right for any test.
    fn worst_case() -> Expressivity {
        Expressivity {
            inverse: true,
            cardinality_q: true,
            ..Default::default()
        }
    }

    const R: RoleExpr = RoleExpr::Named(RoleId(0));
    const S: RoleExpr = RoleExpr::Named(RoleId(1));
    const T: RoleExpr = RoleExpr::Named(RoleId(2));
    const U: RoleExpr = RoleExpr::Named(RoleId(3));
    const P: RoleExpr = RoleExpr::Named(RoleId(4));

    struct Fx {
        t: Terms,
        axioms: crate::tbox::Axioms,
    }

    impl Fx {
        fn new() -> Self {
            Fx {
                t: Terms::new(),
                axioms: Default::default(),
            }
        }
        fn c(&mut self, n: u32) -> TermId {
            self.t.class(ClassId(n))
        }
        fn sub(&mut self, a: TermId, b: TermId) {
            self.axioms.add(Axiom::SubClassOf { sub: a, sup: b });
        }
        fn sat(&mut self, c: TermId) -> Result<bool, Error> {
            self.sat_with(&RoleAxioms::default(), c)
        }
        fn sat_with(&mut self, role_axioms: &RoleAxioms, c: TermId) -> Result<bool, Error> {
            let (u, absorbed) = Unfolder::from_axioms(&mut self.t, &self.axioms, None);
            let ranges = absorbed.ranges;
            let roles = RoleBox::prepare(role_axioms, 5);
            let c = self.t.nnf(c);
            is_satisfiable(&worst_case(), &mut self.t, &u, &roles, &ranges, c)
        }
    }

    #[test]
    fn atoms_and_conjunctions_without_axioms() {
        let mut f = Fx::new();
        let (a, b) = (f.c(0), f.c(1));
        let not_a = f.t.not(a);
        let ab = f.t.and([a, b]);
        let a_not_a = f.t.and([a, not_a]);
        let (top, bottom) = (f.t.top(), f.t.bottom());
        assert_eq!(f.sat(a), Ok(true));
        assert_eq!(f.sat(ab), Ok(true));
        assert_eq!(f.sat(a_not_a), Ok(false));
        assert_eq!(f.sat(top), Ok(true));
        assert_eq!(f.sat(bottom), Ok(false));
        let not_ab = f.t.not(ab);
        assert_eq!(f.sat(not_ab), Ok(true), "not(A and B) is a disjunction");
    }

    #[test]
    fn unfolds_chains_and_depends_on_the_trigger() {
        let mut f = Fx::new();
        let (a, b, c, d) = (f.c(0), f.c(1), f.c(2), f.c(3));
        let not_c = f.t.not(c);
        f.sub(a, b);
        f.sub(b, not_c);
        let ac = f.t.and([a, c]);
        let ad = f.t.and([a, d]);
        assert_eq!(f.sat(a), Ok(true));
        assert_eq!(f.sat(ac), Ok(false));
        assert_eq!(f.sat(ad), Ok(true));
    }

    #[test]
    fn disjoint_classes_clash() {
        let mut f = Fx::new();
        let (a, b, c) = (f.c(0), f.c(1), f.c(2));
        f.axioms.add(Axiom::DisjointClasses(vec![a, b]));
        f.sub(c, a);
        let cb = f.t.and([c, b]);
        assert_eq!(f.sat(cb), Ok(false));
        // Disjointness of two names is cyclic (A in not B, B in not A), so the second
        // direction is a general axiom; absorption makes it a definition `B in not A`.
        assert_eq!(f.sat(c), Ok(true));
    }

    #[test]
    fn equivalence_unfolds_in_both_directions() {
        let mut f = Fx::new();
        let (a, b, c) = (f.c(0), f.c(1), f.c(2));
        let bc = f.t.and([b, c]);
        f.axioms.add(Axiom::EquivalentClasses(a, bc));
        let not_b = f.t.not(b);
        let a_not_b = f.t.and([a, not_b]);
        assert_eq!(f.sat(a_not_b), Ok(false));
        // not(A) unfolds to not(B) or not(C): both disjuncts clash with B and C.
        let not_a = f.t.not(a);
        let bc_not_a = f.t.and([b, c, not_a]);
        assert_eq!(f.sat(bc_not_a), Ok(false));
    }

    #[test]
    fn general_axioms_reach_every_node() {
        // Top subClassOf not(A) makes A unsatisfiable.
        let mut f = Fx::new();
        let a = f.c(0);
        let not_a = f.t.not(a);
        let top = f.t.top();
        f.sub(top, not_a);
        assert_eq!(f.sat(a), Ok(false));
    }

    #[test]
    fn existentials_and_universals() {
        let mut f = Fx::new();
        let (a, b) = (f.c(0), f.c(1));
        let not_a = f.t.not(a);
        let some_a = f.t.some(R, a);
        let all_not_a = f.t.all(R, not_a);
        let all_b = f.t.all(R, b);
        let all_s_not_a = f.t.all(S, not_a);
        let clash = f.t.and([some_a, all_not_a]);
        let fine = f.t.and([some_a, all_b]);
        let other_role = f.t.and([some_a, all_s_not_a]);
        assert_eq!(f.sat(clash), Ok(false));
        assert_eq!(f.sat(fine), Ok(true));
        assert_eq!(f.sat(other_role), Ok(true));
        // The universal two levels down: some(r, some(r, A)) with all(r, all(r, not A)).
        let deep = f.t.some(R, some_a);
        let all_all = f.t.all(R, all_not_a);
        let c = f.t.and([deep, all_all]);
        assert_eq!(f.sat(c), Ok(false));
    }

    #[test]
    fn sub_roles_domains_and_ranges() {
        let mut f = Fx::new();
        let (a, b) = (f.c(0), f.c(1));
        let not_b = f.t.not(b);
        let top = f.t.top();
        let (all_b, all_not_b) = (f.t.all(S, b), f.t.all(R, not_b));
        // r is below s, so a universal over s reaches an r-successor.
        let mut axioms = RoleAxioms::default();
        axioms.add(crate::kb::rbox::RoleAxiom::SubRole { sub: R, sup: S });
        axioms.add(crate::kb::rbox::RoleAxiom::Range {
            role: S,
            class: not_b,
        });
        let roles = RoleBox::prepare(&axioms, 3);
        let (u, absorbed) = Unfolder::from_axioms(&mut f.t, &Default::default(), None);
        let ranges = absorbed.ranges;
        let some_r = f.t.some(R, top);
        let with_range = f.t.and([some_r, all_b]);
        assert_eq!(
            is_satisfiable(&worst_case(), &mut f.t, &u, &roles, &ranges, with_range),
            Ok(false)
        );
        let plain = f.t.and([some_r, all_not_b]);
        assert_eq!(
            is_satisfiable(&worst_case(), &mut f.t, &u, &roles, &ranges, plain),
            Ok(true)
        );
        // A range from the TBox: Top subClassOf all(r, A).
        let all_a = f.t.all(R, a);
        f.sub(top, all_a);
        let (u, absorbed) = Unfolder::from_axioms(&mut f.t, &f.axioms, None);
        let ranges = absorbed.ranges;
        assert_eq!(ranges.len(), 1);
        let roles = RoleBox::prepare(&RoleAxioms::default(), 3);
        let not_a = f.t.not(a);
        let some_not_a = f.t.some(R, not_a);
        assert_eq!(
            is_satisfiable(&worst_case(), &mut f.t, &u, &roles, &ranges, some_not_a),
            Ok(false)
        );
    }

    #[test]
    fn inverse_roles_send_restrictions_back_up() {
        let mut f = Fx::new();
        let a = f.c(0);
        let not_a = f.t.not(a);
        let back = f.t.all(R.inverse(), not_a);
        let some = f.t.some(R, back);
        let clash = f.t.and([a, some]);
        assert_eq!(f.sat(clash), Ok(false), "A and some r. all r-. not A");
        let fine = f.t.and([not_a, some]);
        assert_eq!(f.sat(fine), Ok(true));
        // The edge is found from either end: the parent already is the r-successor needed.
        let some_inv = f.t.some(R.inverse(), a);
        let up = f.t.some(R, some_inv);
        assert_eq!(f.sat(up), Ok(true));
        // A cycle through an inverse still terminates: A needs an r-successor that is A, and
        // every A sends not-A back to its r-predecessors, so only the first A clashes.
        let some_a = f.t.some(R, a);
        f.sub(a, some_a);
        let all_back = f.t.all(R.inverse(), not_a);
        f.sub(a, all_back);
        assert_eq!(f.sat(a), Ok(false));
    }

    /// `gold-standard/sat-repros/pellet-inverse-unsat.ofn`: Pellet 2.4 calls C3 unsatisfiable, HermiT and
    /// this tableau do not. The model has two nodes, `x : C3, not C1, not C2, not C4` with an
    /// r-successor `y : not C1, not C2, not C4`: `x` is outside `all r. C4` and `y` outside
    /// `all r-. C1` (its predecessor `x` is not C1), so the disjointness holds; `y` has the
    /// predecessor `x : not C4`, and `all r. all r-. C4` holds at `y` since it has no successor.
    #[test]
    fn c3_of_the_pellet_inverse_repro_is_satisfiable() {
        let mut f = Fx::new();
        let (c1, c2, c3, c4) = (f.c(1), f.c(2), f.c(3), f.c(4));
        let back_c4 = f.t.all(S.inverse(), c4);
        let back_c1 = f.t.all(S.inverse(), c1);
        let not_back_c4 = f.t.not(back_c4);
        let fwd_back = f.t.all(S, back_c4);
        f.sub(not_back_c4, fwd_back);
        let fwd_c4 = f.t.all(S, c4);
        f.axioms.add(Axiom::DisjointClasses(vec![fwd_c4, back_c1]));
        let c2_c4 = f.t.and([c2, c4]);
        let not_c2_c4 = f.t.not(c2_c4);
        f.sub(c3, not_c2_c4);
        let c1_c4 = f.t.or([c1, c4]);
        let some = f.t.some(S, c1_c4);
        let c3_c1 = f.t.or([c3, c1]);
        let c1_and = f.t.and([c1, c3_c1]);
        f.sub(some, c1_and);
        f.axioms.add(Axiom::EquivalentClasses(c2, c4));
        assert_eq!(f.sat(c3), Ok(true));
    }

    #[test]
    fn transitive_roles_propagate_universal_restrictions() {
        let mut f = Fx::new();
        let a = f.c(0);
        let not_a = f.t.not(a);
        let some_a = f.t.some(R, a);
        let two_down = f.t.some(R, some_a);
        let all_not_a = f.t.all(R, not_a);
        let c = f.t.and([two_down, all_not_a]);
        assert_eq!(f.sat(c), Ok(true), "a plain role does not reach two steps");
        let mut transitive = RoleAxioms::default();
        transitive.add(crate::kb::rbox::RoleAxiom::Transitive(R));
        assert_eq!(f.sat_with(&transitive, c), Ok(false));
        // A transitive role below the one in the restriction counts, and so does its inverse.
        let all_s = f.t.all(S, not_a);
        let c = f.t.and([two_down, all_s]);
        let mut sub = RoleAxioms::default();
        sub.add(crate::kb::rbox::RoleAxiom::Transitive(R));
        sub.add(crate::kb::rbox::RoleAxiom::SubRole { sub: R, sup: S });
        assert_eq!(f.sat_with(&sub, c), Ok(false));
        let some_up_a = f.t.some(R.inverse(), a);
        let up = f.t.some(R.inverse(), some_up_a);
        let all_up = f.t.all(R.inverse(), not_a);
        let c = f.t.and([up, all_up]);
        assert_eq!(f.sat_with(&transitive, c), Ok(false));
    }

    fn axioms(list: impl IntoIterator<Item = crate::kb::rbox::RoleAxiom>) -> RoleAxioms {
        let mut a = RoleAxioms::default();
        list.into_iter().for_each(|x| a.add(x));
        a
    }

    #[test]
    fn self_restrictions_make_self_edges() {
        use crate::kb::rbox::RoleAxiom::{Asymmetric, Disjoint, Irreflexive, SubRole};
        let mut f = Fx::new();
        let a = f.c(0);
        let not_a = f.t.not(a);
        let (own_r, own_s) = (f.t.self_restriction(R), f.t.self_restriction(S));
        assert_eq!(f.sat(own_r), Ok(true));
        // The self edge is an edge: universal restrictions reach the node itself.
        let all_a = f.t.all(R, a);
        let c = f.t.and([own_r, all_a, not_a]);
        assert_eq!(f.sat(c), Ok(false));
        // A neighbour of itself counts for an existential restriction.
        let some_a = f.t.some(R, a);
        let c = f.t.and([own_r, a, some_a]);
        assert_eq!(f.sat(c), Ok(true));
        // `not self` against `self`, directly and through a sub-role.
        let not_own_r = f.t.not(own_r);
        let c = f.t.and([own_r, not_own_r]);
        assert_eq!(f.sat(c), Ok(false));
        let not_own_s = f.t.not(own_s);
        let c = f.t.and([own_r, not_own_s]);
        assert_eq!(f.sat(c), Ok(true), "unrelated roles");
        let below = axioms([SubRole { sub: R, sup: S }]);
        assert_eq!(
            f.sat_with(&below, c),
            Ok(false),
            "self(r), r <= s, not self(s)"
        );
        // Irreflexive, asymmetric and disjoint roles forbid it.
        assert_eq!(f.sat_with(&axioms([Irreflexive(R)]), own_r), Ok(false));
        assert_eq!(f.sat_with(&axioms([Irreflexive(S)]), own_r), Ok(true));
        assert_eq!(f.sat_with(&axioms([Asymmetric(R)]), own_r), Ok(false));
        assert_eq!(
            f.sat_with(&axioms([Asymmetric(R.inverse())]), own_r),
            Ok(false)
        );
        let both = f.t.and([own_r, own_s]);
        assert_eq!(f.sat_with(&axioms([Disjoint(R, S)]), both), Ok(false));
        assert_eq!(f.sat_with(&axioms([Disjoint(R, T)]), both), Ok(true));
        // Irreflexivity passes down to sub-roles.
        let down = axioms([SubRole { sub: S, sup: R }, Irreflexive(R)]);
        assert_eq!(f.sat_with(&down, own_s), Ok(false));
    }

    #[test]
    fn reflexive_roles_give_every_node_a_self_edge() {
        use crate::kb::rbox::RoleAxiom::{Irreflexive, Reflexive, SubRole};
        let mut f = Fx::new();
        let (a, top) = (f.c(0), f.t.top());
        let not_a = f.t.not(a);
        let reflexive = axioms([Reflexive(R)]);
        let (all_a, some_a) = (f.t.all(R, a), f.t.some(R, a));
        let c = f.t.and([all_a, not_a]);
        assert_eq!(f.sat(c), Ok(true));
        assert_eq!(f.sat_with(&reflexive, c), Ok(false));
        // Every node, not only the root: a successor over another role has one too.
        let all_s_all_a = f.t.all(S, all_a);
        let some_s_not_a = f.t.some(S, not_a);
        let c = f.t.and([all_s_all_a, some_s_not_a]);
        assert_eq!(f.sat(c), Ok(true));
        assert_eq!(f.sat_with(&reflexive, c), Ok(false));
        // A reflexive role meets its own existential and number restrictions by the self edge.
        let c = f.t.and([a, some_a]);
        assert_eq!(f.sat_with(&reflexive, c), Ok(true));
        let (some_not_a, max1) = (f.t.some(R, not_a), f.t.max(1, R, top));
        let c = f.t.and([a, some_not_a, max1]);
        assert_eq!(f.sat(c), Ok(true));
        assert_eq!(
            f.sat_with(&reflexive, c),
            Ok(false),
            "the self edge is the one neighbour, and it is not not-A"
        );
        let max1_a = f.t.max(1, R, a);
        let c = f.t.and([a, some_not_a, max1_a]);
        assert_eq!(f.sat_with(&reflexive, c), Ok(true));
        // Reflexive against irreflexive, also through a sub-role.
        assert_eq!(
            f.sat_with(&axioms([Reflexive(R), Irreflexive(R)]), a),
            Ok(false)
        );
        let clash = axioms([Reflexive(S), SubRole { sub: S, sup: R }, Irreflexive(R)]);
        assert_eq!(f.sat_with(&clash, a), Ok(false));
        // An inverse of a reflexive role is reflexive.
        let (all_up, not_a2) = (f.t.all(R.inverse(), a), not_a);
        let c = f.t.and([all_up, not_a2]);
        assert_eq!(f.sat_with(&reflexive, c), Ok(false));
    }

    #[test]
    fn asymmetric_and_disjoint_roles_clash_on_edges() {
        use crate::kb::rbox::RoleAxiom::{Asymmetric, Disjoint, EquivalentRoles, SubRole};
        let mut f = Fx::new();
        let (a, top) = (f.c(0), f.t.top());
        let not_a = f.t.not(a);
        // r is its own inverse and asymmetric: no r-edge can exist.
        let some_r = f.t.some(R, top);
        let symmetric = EquivalentRoles(R, R.inverse());
        assert_eq!(f.sat_with(&axioms([symmetric.clone()]), some_r), Ok(true));
        assert_eq!(
            f.sat_with(&axioms([symmetric, Asymmetric(R)]), some_r),
            Ok(false)
        );
        // An edge over a sub-role of both an asymmetric role and its inverse (TASK-139), and
        // back edges over two different sub-roles of an asymmetric role.
        let both = [
            Asymmetric(R),
            SubRole { sub: S, sup: R },
            SubRole {
                sub: S,
                sup: R.inverse(),
            },
        ];
        let some_s = f.t.some(S, top);
        assert_eq!(f.sat_with(&axioms(both[1..].to_vec()), some_s), Ok(true));
        assert_eq!(f.sat_with(&axioms(both), some_s), Ok(false));
        // r and s disjoint, both below t, t at most one: the r and s neighbours are one node.
        let sub_t = [SubRole { sub: R, sup: T }, SubRole { sub: S, sup: T }];
        let (some_r_a, some_s_not_a) = (f.t.some(R, a), f.t.some(S, not_a));
        let max1 = f.t.max(1, T, top);
        let c = f.t.and([some_r_a, some_s_not_a, max1]);
        assert_eq!(
            f.sat_with(&axioms(sub_t.clone()), c),
            Ok(false),
            "A and not A"
        );
        let (some_r, some_s) = (f.t.some(R, top), f.t.some(S, top));
        let c = f.t.and([some_r, some_s, max1]);
        assert_eq!(f.sat_with(&axioms(sub_t.clone()), c), Ok(true));
        let with_disjoint = axioms([sub_t[0].clone(), sub_t[1].clone(), Disjoint(R, S)]);
        assert_eq!(f.sat_with(&with_disjoint, c), Ok(false));
        // Disjointness passes down to the sub-roles of either side.
        let (some_u, some_p) = (f.t.some(U, top), f.t.some(P, top));
        let c = f.t.and([some_u, some_p, max1]);
        let low = axioms([
            SubRole { sub: U, sup: R },
            SubRole { sub: P, sup: S },
            SubRole { sub: U, sup: T },
            SubRole { sub: P, sup: T },
            Disjoint(R, S),
        ]);
        assert_eq!(f.sat_with(&low, c), Ok(false));
    }

    #[test]
    fn role_chains_propagate_universal_restrictions() {
        use crate::kb::rbox::RoleAxiom::{SubRole, SubRoleChain};
        let mut f = Fx::new();
        let a = f.c(0);
        let not_a = f.t.not(a);
        // r o s <= t: an A at the end of an r-then-s path is a T-neighbour.
        let some_s_a = f.t.some(S, a);
        let path = f.t.some(R, some_s_a);
        let all_t = f.t.all(T, not_a);
        let c = f.t.and([path, all_t]);
        let chain = axioms([SubRoleChain {
            chain: vec![R, S],
            sup: T,
        }]);
        assert_eq!(f.sat(c), Ok(true));
        assert_eq!(f.sat_with(&chain, c), Ok(false));
        // Three roles.
        let some_u_a = f.t.some(U, a);
        let some_s_u = f.t.some(S, some_u_a);
        let path3 = f.t.some(R, some_s_u);
        let c3 = f.t.and([path3, all_t]);
        let chain3 = axioms([SubRoleChain {
            chain: vec![R, S, U],
            sup: T,
        }]);
        assert_eq!(f.sat_with(&chain3, c3), Ok(false));
        assert_eq!(
            f.sat_with(&chain, c3),
            Ok(true),
            "r o s does not reach three steps"
        );
        // The inverse of a chain, s- o r- <= t-, seen from the end of the path.
        let some_r_up = f.t.some(R.inverse(), a);
        let up = f.t.some(S.inverse(), some_r_up);
        let all_up = f.t.all(T.inverse(), not_a);
        let c = f.t.and([up, all_up]);
        assert_eq!(f.sat_with(&chain, c), Ok(false));
        // A chain inside a chain, at its end: s o u <= p, r o p <= t. The restriction at the
        // end of the first step is `all(p, C)`, which has the chain `s o u` in turn.
        let nested = axioms([
            SubRoleChain {
                chain: vec![S, U],
                sup: P,
            },
            SubRoleChain {
                chain: vec![R, P],
                sup: T,
            },
        ]);
        assert_eq!(f.sat_with(&nested, c3), Ok(false));
        let c_short = f.t.and([path, all_t]);
        assert_eq!(f.sat_with(&nested, c_short), Ok(true));
        // (At its start, p o u <= t with r o s <= p, a path r s u is missed, as it is by Pellet:
        // only the chains of the role the restriction is over are looked at, one level deep.)
        // r o s <= r: universal restrictions over r go on over s (one step: like Pellet, a second
        // s after it is missed, as the restriction left on the neighbour is `all(s, C)`).
        let reach = axioms([SubRoleChain {
            chain: vec![R, S],
            sup: R,
        }]);
        let one_s = f.t.some(R, some_s_a);
        let all_r = f.t.all(R, not_a);
        let c = f.t.and([all_r, one_s]);
        assert_eq!(f.sat_with(&reach, c), Ok(false));
        assert_eq!(f.sat(c), Ok(true));
        // A sub-role of the chain's first role has the chain too.
        let below = axioms([
            SubRoleChain {
                chain: vec![R, S],
                sup: T,
            },
            SubRole { sub: U, sup: R },
        ]);
        let some_u_s_a = f.t.some(U, some_s_a);
        let c = f.t.and([some_u_s_a, all_t]);
        assert_eq!(f.sat_with(&below, c), Ok(false));
    }

    #[test]
    fn infinite_models_with_chains_and_reflexive_roles_terminate() {
        use crate::kb::rbox::RoleAxiom::{Reflexive, SubRoleChain, Transitive};
        let mut f = Fx::new();
        let (a, b) = (f.c(0), f.c(1));
        // B is below some r-successor in B: an infinite path, which blocking cuts.
        let some_r_b = f.t.some(R, b);
        f.sub(b, some_r_b);
        let ax = axioms([
            Reflexive(S),
            Transitive(R),
            SubRoleChain {
                chain: vec![R, S],
                sup: R,
            },
            SubRoleChain {
                chain: vec![S, R],
                sup: R,
            },
        ]);
        let all_a = f.t.all(R, a);
        let c = f.t.and([b, all_a]);
        assert_eq!(f.sat_with(&ax, c), Ok(true));
        let not_a = f.t.not(a);
        let some_not_a = f.t.some(R, not_a);
        let c = f.t.and([b, all_a, some_not_a]);
        assert_eq!(f.sat_with(&ax, c), Ok(false));
    }

    #[test]
    fn number_restrictions_count_and_merge_neighbours() {
        let mut f = Fx::new();
        let (a, top) = (f.c(0), f.t.top());
        let not_a = f.t.not(a);
        let (some_a, some_not_a) = (f.t.some(R, a), f.t.some(R, not_a));
        let (min3, min2) = (f.t.min(3, R, top), f.t.min(2, R, top));
        let (max1, max2) = (f.t.max(1, R, top), f.t.max(2, R, top));
        let two_kinds = f.t.and([some_a, some_not_a]);
        // One neighbour cannot be A and not A; two can.
        let c = f.t.and([two_kinds, max1]);
        assert_eq!(f.sat(c), Ok(false));
        let c = f.t.and([two_kinds, max2]);
        assert_eq!(f.sat(c), Ok(true));
        // Three different neighbours need room for three.
        let c = f.t.and([min3, max2]);
        assert_eq!(f.sat(c), Ok(false));
        let c = f.t.and([min2, max2]);
        assert_eq!(f.sat(c), Ok(true));
        // The same, qualified: two A neighbours against at most one.
        let (min2_a, max1_a) = (f.t.min(2, R, a), f.t.max(1, R, a));
        let c = f.t.and([min2_a, max1_a]);
        assert_eq!(f.sat(c), Ok(false));
        // Neighbours that are not different may merge, so the max rule has a choice: three
        // existentials fit under max 2 only if two of them are merged.
        let b = f.c(1);
        let some_b = f.t.some(R, b);
        let c = f.t.and([some_a, some_not_a, some_b, max2]);
        assert_eq!(f.sat(c), Ok(true));
    }

    #[test]
    fn functional_roles_allow_one_neighbour() {
        use crate::kb::rbox::RoleAxiom::Functional;
        let mut f = Fx::new();
        let (a, top) = (f.c(0), f.t.top());
        let not_a = f.t.not(a);
        let (some_a, some_not_a) = (f.t.some(R, a), f.t.some(R, not_a));
        let both = f.t.and([some_a, some_not_a]);
        let mut functional = RoleAxioms::default();
        functional.add(Functional(R));
        assert_eq!(f.sat(both), Ok(true));
        assert_eq!(f.sat_with(&functional, both), Ok(false));
        let min2 = f.t.min(2, R, top);
        assert_eq!(f.sat(min2), Ok(true));
        assert_eq!(f.sat_with(&functional, min2), Ok(false));
        // The inverse of an inverse-functional role: two r-predecessors need two nodes, which
        // `all r-` cannot do with an r-successor that is functional upwards.
        let mut inverse_functional = RoleAxioms::default();
        inverse_functional.add(Functional(R.inverse()));
        let up = f.t.some(R.inverse(), a);
        let up_not = f.t.some(R.inverse(), not_a);
        let two_up = f.t.and([up, up_not]);
        assert_eq!(f.sat_with(&inverse_functional, two_up), Ok(false));
        assert_eq!(f.sat_with(&functional, two_up), Ok(true));
    }

    #[test]
    fn a_functional_role_shares_its_neighbour_with_a_functional_super_role() {
        use crate::kb::rbox::RoleAxiom::{Functional, SubRole};
        // r <= s, s functional: an s-neighbour in A and an r-neighbour in not A are the same.
        let mut f = Fx::new();
        let a = f.c(0);
        let not_a = f.t.not(a);
        let (some_s_a, some_r_not_a) = (f.t.some(S, a), f.t.some(R, not_a));
        let both = f.t.and([some_s_a, some_r_not_a]);
        let mut axioms = RoleAxioms::default();
        axioms.add(SubRole { sub: R, sup: S });
        assert_eq!(f.sat_with(&axioms, both), Ok(true));
        axioms.add(Functional(S));
        assert_eq!(f.sat_with(&axioms, both), Ok(false));
        // The neighbour reused can be the parent, the root even, and the edge then goes from it.
        let mut up = RoleAxioms::default();
        up.add(SubRole {
            sub: S,
            sup: R.inverse(),
        });
        up.add(Functional(R.inverse()));
        let some_s_a = f.t.some(S, a);
        let some_r_some_s_a = f.t.some(R, some_s_a);
        assert_eq!(f.sat_with(&up, some_r_some_s_a), Ok(true));
        let c = f.t.and([some_r_some_s_a, not_a]);
        assert_eq!(f.sat_with(&up, c), Ok(false));
        // A new neighbour made by the min rule over a sub-role is merged into the one there is.
        let min_s_not_a = f.t.min(1, R, not_a);
        let c = f.t.and([some_s_a, min_s_not_a]);
        assert_eq!(f.sat_with(&axioms, c), Ok(false));
        // The same through the max rule, whichever order the neighbours arrive in.
        let some_r_a = f.t.some(R, a);
        let some_s_not_a = f.t.some(S, not_a);
        let both = f.t.and([some_r_a, some_s_not_a]);
        assert_eq!(f.sat_with(&axioms, both), Ok(false));
    }

    #[test]
    fn choose_rule_splits_the_neighbours_over_a_qualification() {
        // Three neighbours, at most one A and at most one not A: only possible if the choose
        // rule makes each of them one or the other, and then it cannot be done.
        let mut f = Fx::new();
        let (a, top) = (f.c(0), f.t.top());
        let not_a = f.t.not(a);
        let min3 = f.t.min(3, R, top);
        let (max_a, max_not_a) = (f.t.max(1, R, a), f.t.max(1, R, not_a));
        let c = f.t.and([min3, max_a, max_not_a]);
        assert_eq!(f.sat(c), Ok(false));
        let min2 = f.t.min(2, R, top);
        let c = f.t.and([min2, max_a, max_not_a]);
        assert_eq!(f.sat(c), Ok(true));
    }

    /// The core of random ontology shiq-037 of the TASK-69 cross-check. `D` has an s-successor
    /// `y` that is a `C`, so `y` has `max(0, r-)` unfolded; and an r-successor of an
    /// r-successor... that is a `C` too, which cannot be, but is a forward edge with a blocker
    /// whose `max(0, r-)` is satisfied only because its own predecessor is over `s`.
    #[test]
    fn a_forward_successor_is_not_blocked_by_a_node_whose_inverse_maximum_it_would_break() {
        let mut f = Fx::new();
        let (c, top) = (f.c(0), f.t.top());
        let no_r_predecessor = f.t.max(0, R.inverse(), top);
        f.sub(c, no_r_predecessor);
        let (some_s_c, some_r_c) = (f.t.some(S, c), f.t.some(R, c));
        let via_s_then_r = f.t.some(S, some_r_c);
        let d = f.t.and([some_s_c, via_s_then_r]);
        assert_eq!(f.sat(d), Ok(false));
        let just_s = f.t.some(S, c);
        assert_eq!(f.sat(just_s), Ok(true));
    }

    #[test]
    fn cyclic_axioms_terminate_by_blocking() {
        let mut f = Fx::new();
        let a = f.c(0);
        let some = f.t.some(R, a);
        f.sub(a, some);
        assert_eq!(f.sat(a), Ok(true));
        // Two levels before the loop closes: A needs r-B, B needs r-A.
        let mut g = Fx::new();
        let (a2, b2) = (g.c(0), g.c(1));
        let (some_b, some_a) = (g.t.some(R, b2), g.t.some(R, a2));
        g.sub(a2, some_b);
        g.sub(b2, some_a);
        assert_eq!(g.sat(a2), Ok(true));
        // And with a universal that makes the loop contradictory.
        let not_a = g.t.not(a2);
        let all_not_a = g.t.all(R, not_a);
        let all_all = g.t.all(R, all_not_a);
        g.sub(a2, all_all);
        assert_eq!(g.sat(a2), Ok(false));
    }

    #[test]
    fn backjumping_skips_irrelevant_choices() {
        // Thirty independent disjunctions, then an unsatisfiable core: chronological
        // backtracking would try 2^30 combinations.
        let mut f = Fx::new();
        let mut parts = Vec::new();
        for i in 0..30 {
            let (x, y) = (f.c(10 + 2 * i), f.c(11 + 2 * i));
            parts.push(f.t.or([x, y]));
        }
        let (a, b) = (f.c(0), f.c(1));
        let (not_a, not_b) = (f.t.not(a), f.t.not(b));
        for (p, q) in [(a, b), (a, not_b), (not_a, b), (not_a, not_b)] {
            parts.push(f.t.or([p, q]));
        }
        let core_and_noise = f.t.and(parts.clone());
        assert_eq!(f.sat(core_and_noise), Ok(false));
        parts.pop();
        let satisfiable = f.t.and(parts);
        assert_eq!(f.sat(satisfiable), Ok(true));
    }

    /// Random 3-SAT, every clause a disjunction at one node: backjumping, restores and the
    /// disjunct statistics must give the verdict of brute force.
    fn random_3sat(vars: u32, clauses: u32, instances: u64) -> (u32, u32) {
        let (mut sat, mut unsat) = (0, 0);
        for seed in 1..=instances {
            let mut state = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
            let mut next = |n: u32| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                (state % n as u64) as u32
            };
            let mut f = Fx::new();
            let mut clause_lits = Vec::new();
            let mut parts = Vec::new();
            for _ in 0..clauses {
                let lits: Vec<(u32, bool)> = (0..3).map(|_| (next(vars), next(2) == 0)).collect();
                let terms: Vec<TermId> = lits
                    .iter()
                    .map(|&(v, pos)| {
                        let c = f.c(v);
                        if pos {
                            c
                        } else {
                            f.t.not(c)
                        }
                    })
                    .collect();
                parts.push(f.t.or(terms));
                clause_lits.push(lits);
            }
            let formula = f.t.and(parts);
            let expected = (0..1u32 << vars).any(|m| {
                clause_lits
                    .iter()
                    .all(|c| c.iter().any(|&(v, pos)| (m >> v & 1 == 1) == pos))
            });
            assert_eq!(f.sat(formula), Ok(expected), "seed {seed}");
            if expected {
                sat += 1;
            } else {
                unsat += 1;
            }
        }
        (sat, unsat)
    }

    #[test]
    fn agrees_with_brute_force_on_random_3sat() {
        let (sat, unsat) = random_3sat(10, 43, 200);
        assert!(sat > 20 && unsat > 20, "{sat} satisfiable, {unsat} not");
    }

    /// Satisfiability of `c` with the individuals `assertions` (and the TBox of the fixture).
    fn sat_individuals(
        f: &mut Fx,
        role_axioms: &RoleAxioms,
        assertions: &[Assertion],
        concept: Option<TermId>,
    ) -> bool {
        let (u, absorbed) = Unfolder::from_axioms(&mut f.t, &f.axioms, None);
        let roles = RoleBox::prepare(role_axioms, 5);
        let mut abox = Assertions::default();
        for a in assertions {
            abox.add(a.clone());
        }
        let individuals = Individuals {
            count: 2,
            assertions: &abox,
            absorbed: &absorbed.individuals,
            absorbed_why: &[],
            extra: &[],
            rules: &[],
            data_keys: &[],
            origins: None,
        };
        let concept = concept.map(|c| f.t.nnf(c));
        let ex = worst_case();
        let test = Test {
            expressivity: &ex,
            unfolder: &u,
            roles: &roles,
            ranges: &absorbed.ranges,
            datatypes: &DatatypeReasoner::new(),
            concept,
            individuals: Some(&individuals),
        };
        run(&mut f.t, test, &mut Carried::default(), None, None).unwrap()
    }

    const A_: IndividualId = IndividualId(0);
    const B_: IndividualId = IndividualId(1);

    fn class_of(i: IndividualId, class: TermId) -> Assertion {
        Assertion::Class {
            individual: i,
            class,
        }
    }

    #[test]
    fn a_nominal_is_the_individual_it_names() {
        let mut f = Fx::new();
        let (a, b) = (f.c(0), f.c(1));
        let nom_a = f.t.nominal(A_);
        let nom_b = f.t.nominal(B_);
        let not_nom_a = f.t.not(nom_a);
        let none = RoleAxioms::default();
        // Alone, with no assertions, a nominal is just a node.
        let clash = f.t.and([nom_a, not_nom_a]);
        assert!(sat_individuals(&mut f, &none, &[], Some(nom_a)));
        assert!(!sat_individuals(&mut f, &none, &[], Some(clash)));
        // The node is merged into the individual, so it has what is asserted of it.
        f.axioms.add(Axiom::DisjointClasses(vec![a, b]));
        let nom_and_b = f.t.and([nom_a, b]);
        let assertion = [class_of(A_, a)];
        assert!(sat_individuals(&mut f, &none, &[], Some(nom_and_b)));
        assert!(!sat_individuals(&mut f, &none, &assertion, Some(nom_and_b)));
        // No unique name assumption: two nominals may name one individual unless told apart.
        let both = f.t.and([nom_a, nom_b]);
        assert!(sat_individuals(&mut f, &none, &[], Some(both)));
        let different = [Assertion::Different(vec![A_, B_])];
        assert!(!sat_individuals(&mut f, &none, &different, Some(both)));
        let same_and_different = [Assertion::Same(A_, B_), Assertion::Different(vec![A_, B_])];
        assert!(!sat_individuals(&mut f, &none, &same_and_different, None));
    }

    #[test]
    fn value_restrictions_reach_the_individual_and_what_is_asserted_of_it() {
        let mut f = Fx::new();
        let a = f.c(0);
        let not_a = f.t.not(a);
        let nom_a = f.t.nominal(A_);
        let nom_b = f.t.nominal(B_);
        let none = RoleAxioms::default();
        let has_a = f.t.some(R, nom_a);
        let has_b = f.t.some(R, nom_b);
        let all_not_a = f.t.all(R, not_a);
        let clash = f.t.and([has_a, all_not_a]);
        let assertion = [class_of(A_, a)];
        assert!(sat_individuals(&mut f, &none, &[], Some(clash)));
        assert!(!sat_individuals(&mut f, &none, &assertion, Some(clash)));
        // A functional role makes the two values one individual, which cannot then differ.
        let at_most_one = f.t.max(1, R, Terms::TOP);
        let two_values = f.t.and([has_a, has_b, at_most_one]);
        assert!(sat_individuals(&mut f, &none, &[], Some(two_values)));
        let different = [Assertion::Different(vec![A_, B_])];
        assert!(!sat_individuals(
            &mut f,
            &none,
            &different,
            Some(two_values)
        ));
    }

    /// A run whose time is up stops among the differences of the individuals, long before they
    /// are all in the graph (TASK-324).
    #[test]
    fn a_stopped_run_does_not_finish_loading_the_individuals() {
        const COUNT: usize = 200;
        let mut f = Fx::new();
        let (u, absorbed) = Unfolder::from_axioms(&mut f.t, &f.axioms, None);
        let roles = RoleBox::prepare(&RoleAxioms::default(), 5);
        let mut abox = Assertions::default();
        let members = (0..COUNT).map(|i| IndividualId(i as u32)).collect();
        abox.add(Assertion::Different(members));
        let individuals = Individuals {
            count: COUNT,
            assertions: &abox,
            absorbed: &[],
            absorbed_why: &[],
            extra: &[],
            rules: &[],
            data_keys: &[],
            origins: None,
        };
        let classes = prepare_individuals(&mut f.t, &roles, Some(&individuals), true);
        let control = Control::new(Options {
            timeout: Some(Duration::ZERO),
            ..Options::default()
        });
        let ex = worst_case();
        let mut completion =
            Completion::new(&ex, Graph::default(), &f.t, &u, &roles, &absorbed.ranges)
                .with_control(&control);
        let loaded = load_individuals(&mut completion, &individuals, &classes);
        assert_eq!(loaded, None);
        let graph = completion.graph();
        let differences: usize = graph.node_ids().map(|n| graph.differents(n).count()).sum();
        assert!(differences < 2 * Ticker::EVERY as usize, "{differences}");
        assert_eq!(
            completion.complete(),
            Err(Error::Interrupted(Interruption::TimedOut))
        );
    }

    #[test]
    fn role_assertions_and_sameness_make_the_individuals_one_graph() {
        let mut f = Fx::new();
        let (a, b) = (f.c(0), f.c(1));
        let not_b = f.t.not(b);
        let none = RoleAxioms::default();
        let all_b = f.t.all(R, b);
        f.sub(a, all_b);
        let edge = Assertion::Role {
            role: R,
            from: A_,
            to: B_,
        };
        let a_not_b = [class_of(A_, a), class_of(B_, not_b), edge.clone()];
        assert!(!sat_individuals(&mut f, &none, &a_not_b, None));
        let a_unrelated = [class_of(A_, a), class_of(B_, not_b)];
        assert!(sat_individuals(&mut f, &none, &a_unrelated, None));
        // The same individual is the successor of itself.
        let same = [
            class_of(A_, a),
            class_of(B_, not_b),
            Assertion::Same(A_, B_),
        ];
        assert!(sat_individuals(&mut f, &none, &same, None));
        let looped = [
            class_of(A_, a),
            class_of(B_, not_b),
            Assertion::Same(A_, B_),
            edge,
        ];
        assert!(!sat_individuals(&mut f, &none, &looped, None));
    }

    #[test]
    fn absorbed_nominal_axioms_type_the_individual() {
        // `{a} subClassOf A` puts A on a; `some(r, {a}) subClassOf B` puts all(r-, B) on a.
        let mut f = Fx::new();
        let (a, b) = (f.c(0), f.c(1));
        let not_a = f.t.not(a);
        let nom_a = f.t.nominal(A_);
        f.sub(nom_a, a);
        let none = RoleAxioms::default();
        let with_not_a = f.t.and([nom_a, not_a]);
        assert!(!sat_individuals(&mut f, &none, &[], Some(with_not_a)));
        let has_a = f.t.some(R, nom_a);
        f.sub(has_a, b);
        let not_b = f.t.not(b);
        let has_a_not_b = f.t.and([has_a, not_b]);
        assert!(!sat_individuals(&mut f, &none, &[], Some(has_a_not_b)));
        assert!(sat_individuals(&mut f, &none, &[], Some(has_a)));
    }

    #[test]
    fn two_blockable_predecessors_of_a_nominal_over_an_inverse_functional_role_are_one() {
        // Two s-successors that both have an r-edge to the nominal {a}.
        let mut f = Fx::new();
        let nom_a = f.t.nominal(A_);
        let has_a = f.t.some(R, nom_a);
        let two = f.t.min(2, S, has_a);
        let none = RoleAxioms::default();
        assert!(sat_individuals(&mut f, &none, &[], Some(two)));
        // If r is inverse functional, {a} has only one r-predecessor: the two are one node.
        let mut axioms = RoleAxioms::default();
        axioms.add(crate::kb::rbox::RoleAxiom::Functional(R.inverse()));
        assert!(!sat_individuals(&mut f, &axioms, &[], Some(two)));
    }

    /// A reference decision procedure for K (ALC without a TBox, any roles): the textbook
    /// recursion over a set of concepts, sharing nothing with the tableau code.
    fn k_sat(t: &Terms, mut todo: Vec<TermId>, lits: Vec<TermId>, modal: Vec<TermId>) -> bool {
        let (mut lits, mut modal) = (lits, modal);
        while let Some(c) = todo.pop() {
            match t.get(c) {
                Term::Top => {}
                Term::Bottom => return false,
                Term::Class(_) | Term::Not(_) => {
                    if lits.iter().any(|&l| t.find_not(l) == Some(c)) {
                        return false;
                    }
                    lits.push(c);
                }
                Term::And(ops) => todo.extend(ops.iter().copied()),
                Term::Or(ops) => {
                    return ops.iter().any(|&o| {
                        let mut more = todo.clone();
                        more.push(o);
                        k_sat(t, more, lits.clone(), modal.clone())
                    })
                }
                Term::Some(..) | Term::All(..) => modal.push(c),
                _ => unreachable!("not generated"),
            }
        }
        modal.iter().all(|&m| match *t.get(m) {
            Term::Some(r, filler) => {
                let mut successor = vec![filler];
                for &other in &modal {
                    if let Term::All(r2, g) = *t.get(other) {
                        if r2 == r {
                            successor.push(g);
                        }
                    }
                }
                k_sat(t, successor, Vec::new(), Vec::new())
            }
            _ => true,
        })
    }

    #[test]
    fn agrees_with_a_reference_on_random_alc_concepts() {
        let mut seed = 99u64;
        let mut next = move |n: u64| {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (seed >> 33) % n
        };
        fn random(f: &mut Fx, next: &mut impl FnMut(u64) -> u64, depth: u32) -> TermId {
            let kind = if depth == 0 { next(2) } else { next(8) };
            match kind {
                0 | 1 => f.c(next(2) as u32),
                2 => {
                    let c = random(f, next, depth - 1);
                    f.t.not(c)
                }
                3 | 4 => {
                    let (a, b) = (random(f, next, depth - 1), random(f, next, depth - 1));
                    if kind == 3 {
                        f.t.and([a, b])
                    } else {
                        f.t.or([a, b])
                    }
                }
                5 => {
                    let (a, b) = (random(f, next, depth - 1), random(f, next, depth - 1));
                    f.t.or([a, b])
                }
                _ => {
                    let c = random(f, next, depth - 1);
                    let role = if next(2) == 0 { R } else { S };
                    if kind == 6 {
                        f.t.some(role, c)
                    } else {
                        f.t.all(role, c)
                    }
                }
            }
        }
        let mut f = Fx::new();
        let (mut sat, mut unsat) = (0, 0);
        for _ in 0..3000 {
            let parts: Vec<_> = (0..3).map(|_| random(&mut f, &mut next, 3)).collect();
            let c = f.t.and(parts);
            let c = f.t.nnf(c);
            let expected = k_sat(&f.t, vec![c], Vec::new(), Vec::new());
            assert_eq!(f.sat(c), Ok(expected), "{:?}", f.t.get(c));
            if expected {
                sat += 1
            } else {
                unsat += 1
            }
        }
        assert!(sat > 300 && unsat > 300, "{sat} satisfiable, {unsat} not");
    }

    /// Whether the class `:C<n>` of the functional-syntax axioms is satisfiable.
    fn class_is_satisfiable(body: &str, n: usize) -> bool {
        use crate::kb::load::load;
        use crate::test_support::parse_ofn;

        let mut kb = load(&parse_ofn(body)).kb;
        let suffix = format!("#C{n}");
        let id = kb
            .classes()
            .find(|(_, iri)| iri.to_string().ends_with(&suffix))
            .map(|(id, _)| id)
            .expect("the class is declared");
        let term = kb.terms.class(id);
        kb.is_satisfiable(term).expect("inside SHIQ")
    }

    /// A node dropped as blocked can lose its blocker later (random ontology shiq-171, seed 777):
    /// HermiT calls `C3` unsatisfiable, Pellet 2.4 (which never looks at a dropped node again)
    /// satisfiable.
    #[test]
    fn work_left_at_a_node_dropped_as_blocked_is_found() {
        let body = "\
SubClassOf(ObjectAllValuesFrom(:r1 ObjectIntersectionOf(:C4 :C3)) ObjectSomeValuesFrom(ObjectInverseOf(:r1) ObjectIntersectionOf(:C1 :C0)))
EquivalentClasses(:C3 ObjectComplementOf(ObjectAllValuesFrom(:r0 :C2)))
InverseObjectProperties(:r0 :r1)
SubClassOf(ObjectComplementOf(ObjectExactCardinality(0 :r1)) ObjectMinCardinality(1 :r1 ObjectComplementOf(:C3)))
SubClassOf(ObjectMaxCardinality(0 :r1 ObjectExactCardinality(3 ObjectInverseOf(:r0))) ObjectIntersectionOf(ObjectSomeValuesFrom(ObjectInverseOf(:r1) :C4) :C4))";
        assert!(!class_is_satisfiable(body, 3));
    }

    /// The blocked flag of a node's parent can be stale once the parent has become blocked; the
    /// successors under it must not then grow without end (random ontology shi-142, seed 4242).
    #[test]
    fn successors_of_a_node_that_became_blocked_are_not_expanded() {
        let body = "\
SubClassOf(ObjectSomeValuesFrom(:r1 ObjectSomeValuesFrom(:r1 :C1)) ObjectAllValuesFrom(:r1 ObjectComplementOf(:C4)))
InverseObjectProperties(:r0 :r1)
SubClassOf(ObjectSomeValuesFrom(:r1 ObjectSomeValuesFrom(:r0 :C0)) ObjectSomeValuesFrom(ObjectInverseOf(:r1) ObjectUnionOf(:C0 :C1)))
DisjointClasses(ObjectSomeValuesFrom(:r1 :C1) :C2)";
        assert!([0, 1, 2, 4].iter().all(|&n| class_is_satisfiable(body, n)));
    }

    /// Cross-check against the EL classifier on EL ontologies, where it is the reference for
    /// which classes are unsatisfiable (it is itself checked against the gold standard by the
    /// conformance suite). The tableau must decide every class, and agree.
    #[test]
    fn agrees_with_the_el_classifier() {
        use crate::api::classify;
        use crate::kb::load::load;
        use crate::test_support::parse_ofn;

        let mut seed = 12345u64;
        let mut next = move |n: u64| {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (seed >> 33) % n
        };
        let (mut decided, mut unsat) = (0, 0);
        for round in 0..600 {
            let disjoint = round % 2 == 1;
            let mut body = String::new();
            for _ in 0..8 {
                // Definitions refer to lower numbers only, so none is cyclic (and unfoldable).
                let a = 1 + next(7);
                let (b, c) = (next(a), next(a));
                match next(3) {
                    0 => body += &format!("SubClassOf(:C{a} :C{b})\n"),
                    1 => body += &format!("SubClassOf(:C{a} ObjectIntersectionOf(:C{b} :C{c}))\n"),
                    _ if disjoint => body += &format!("DisjointClasses(:C{a} :C{b})\n"),
                    _ => {
                        body +=
                            &format!("EquivalentClasses(:C{a} ObjectIntersectionOf(:C{b} :C{c}))\n")
                    }
                }
            }
            let ontology = parse_ofn(&body);
            let hierarchy = classify(&ontology).unwrap();
            let mut kb = load(&ontology).kb;
            let classes: Vec<_> = kb.classes().map(|(id, iri)| (id, iri.clone())).collect();
            for (id, iri) in classes {
                let term = kb.terms.class(id);
                let expected = !hierarchy.is_unsatisfiable(&iri);
                let got = kb.is_satisfiable(term).expect("EL is inside ALC");
                assert_eq!(got, expected, "{iri:?} in\n{body}");
                decided += 1;
                unsat += usize::from(!got);
            }
        }
        assert!(
            decided > 500 && unsat > 20,
            "{decided} decided, {unsat} unsatisfiable"
        );
    }
}

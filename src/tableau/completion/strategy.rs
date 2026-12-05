//! The completion strategy: state shared by the rules and the main loop (Pellet
//! `CompletionStrategy` and `SROIQStrategy.complete`).
//!
//! [`Completion`] borrows the term arena, the TBox and the role box, owns the graph and the
//! stack of branches, and runs the rules until no node has work left or a clash cannot be undone.
//! The rules of SHIQ exist (unfolding, disjunction, some-values, min, max, choose, and
//! all-values inside `add_type` and `add_edge`), the self rule and the role characteristics
//! (TASK-20), and for nominals the nominal rule and the guess rule (TASK-19).

use rustc_hash::FxHashSet as HashSet;
use std::collections::VecDeque;

use crate::datatypes::DatatypeReasoner;
use crate::expressivity::Expressivity;
use crate::kb::rbox::RoleBox;
use crate::options::{Control, Interruption, Ticker};
use crate::reasoner::Unsupported;
use crate::tableau::blocking::Blocking;
use crate::tableau::branch::{Branch, DisjunctStats};
use crate::tableau::clash::Clash;
use crate::tableau::completion::caching::Caching;
use crate::tableau::completion::data;
use crate::tableau::completion::rule::{
    all_values, choose, disjunction, guess, max, min, nominal, role_properties, some_values, swrl,
    unfolding,
};
use crate::tableau::depset::DepSet;
use crate::tableau::graph::{Graph, Mark, NodeId, Restore};
use crate::tableau::label::Bucket;
use crate::tbox::tu::Range;
use crate::tbox::unfolder::Unfolder;
use crate::terms::{IndividualId, RoleExpr, Term, TermId, Terms};

/// The buckets that make `expand` go round again before the existential and minimum rules ...
const ATOMIC: [Bucket; 3] = [Bucket::Atom, Bucket::Or, Bucket::Nom];
/// ... and after the whole round (Pellet's loop condition in `expand`).
const CREATING: [Bucket; 5] = [
    Bucket::Atom,
    Bucket::Or,
    Bucket::Some,
    Bucket::Min,
    Bucket::Nom,
];
/// All the buckets a node can have work in (Pellet `parentNeedsExpanding`).
const PENDING: [Bucket; 6] = [
    Bucket::Atom,
    Bucket::Or,
    Bucket::Some,
    Bucket::Min,
    Bucket::Max,
    Bucket::Nom,
];

/// How often along a branch of the tree [`Completion::requeue_ancestor_if_needed`] looks past
/// the parent. Rarely, so that the search order stays Pellet's in shallow trees.
const ANCESTOR_CHECK_DEPTH: usize = 16;

/// A tableau rule applied to a node.
type Rule = for<'a, 'b> fn(&'a mut Completion<'b>, NodeId);

pub struct Completion<'a> {
    pub(super) graph: Graph,
    pub(super) terms: &'a Terms,
    pub(super) unfolder: &'a Unfolder,
    pub(super) roles: &'a RoleBox,
    /// Ranges absorbed from the TBox (`Top subClassOf all(r, C)`), beyond those of the role box.
    pub(super) ranges: &'a [Range],
    blocking: Blocking<'a>,
    branches: Vec<Branch>,
    /// Failure counts per disjunction, kept across backtracking (Pellet `disjBranchStats`).
    disjunct_stats: DisjunctStats,
    /// False if no term is a universal restriction with a step over the top role.
    pub(super) universals_over_top: bool,
    /// The nodes that may need rules applied, the next to expand first (Pellet
    /// `mayNeedExpanding`).
    pub(super) queue: VecDeque<NodeId>,
    /// The [`Graph::content_version`] after the last node expanded, and how many have been
    /// expanded since it last moved (see [`Completion::is_going_round`]).
    quiet: (u64, usize),
    /// The same for the sweeps for nodes with work (see [`Completion::note_sweep`]).
    quiet_sweeps: (u64, usize),
    /// Whether a merge is running, and the ones asked for meanwhile (Pellet `merging`,
    /// `mergeList`); see `merge.rs`.
    pub(super) merging: bool,
    pub(super) merge_list: VecDeque<(NodeId, NodeId, DepSet)>,
    /// The concept cache, when it is on (Pellet `USE_ADVANCED_CACHING`).
    pub(super) caching: Option<Caching<'a>>,
    /// The run to stop when it says so, and to count the work of.
    control: Option<&'a Control>,
    /// Whether the guess rule is on (Pellet adds it when the KB has a qualified number
    /// restriction; here also for an unqualified one, see `rule::guess`).
    guesses: bool,
    /// Whether some restriction is qualified, which also turns on the guess for `max(1, r, Top)`.
    guesses_qualified: bool,
    /// Fresh nominals are made only from nominals of a lower level than this (TASK-254): see
    /// [`Completion::may_make_nominal`].
    nominal_level_cap: u32,
    /// Whether the choose rule is on (Pellet adds it for qualified or data number restrictions;
    /// here also for any in the terms, see `new`).
    chooses: bool,
    /// The SWRL rules, and how many individuals they range over (see `rule::swrl`).
    pub(super) rules: Vec<swrl::CompiledRule>,
    pub(super) individual_count: usize,
    /// What each individual's existence depends on (the component that first named it); empty
    /// unless tracing. An instance of a rule at a binding needs the individuals bound to exist.
    pub(super) individual_why: Vec<DepSet>,
    /// The datatype reasoner, for the literal nodes (see `data`).
    pub(super) datatypes: &'a DatatypeReasoner,
    /// Whether the data cardinality rule is on (Pellet `USE_FULL_DATATYPE_REASONING` and a KB
    /// with data cardinalities, user defined datatypes or keys).
    pub(super) data_cardinality: bool,
    /// Why the datatype reasoner could not decide, which ends the run.
    pub(super) failure: Option<Unsupported>,
    /// The only nodes to expand first, when the graph is a completed ABox the test added to;
    /// the sweep for nodes with work finds the others the addition changed. Empty otherwise.
    start: Vec<NodeId>,
    /// The test started from a completed ABox that still has open branches (see
    /// [`Completion::from_completed_abox`]).
    reseed: Option<Reseed>,
}

/// What a test adds to the completed ABox it starts from.
pub enum Addition {
    /// A node of its own for a concept: a satisfiability test.
    Root(TermId),
    /// Classes, in negation normal form, of individuals: an instance check.
    Types(Vec<(IndividualId, TermId)>),
}

/// A test whose addition was made after the branches of the completed ABox it started from.
/// Backtracking into one of those branches restores a state without it, so it is made again.
struct Reseed {
    addition: Addition,
    /// How many branches are older than the addition: a backtrack to one of them drops it.
    branches: usize,
    /// The nodes it was last made at.
    nodes: Vec<NodeId>,
}

/// The level above which no fresh nominal is made (see [`Completion::may_make_nominal`]): the
/// number of maximum restrictions the tableau can meet, the functional roles included.
fn nominal_level_cap(terms: &Terms, roles: &RoleBox) -> u32 {
    (terms.max_count() + 2 * roles.role_count() + 1) as u32
}

impl<'a> Completion<'a> {
    /// A strategy over `graph`, whose concepts must be in negation normal form, for a KB of
    /// expressivity `expressivity`: it decides the blocking and whether the guess rule is on.
    pub fn new(
        expressivity: &Expressivity,
        graph: Graph,
        terms: &'a Terms,
        unfolder: &'a Unfolder,
        roles: &'a RoleBox,
        ranges: &'a [Range],
    ) -> Self {
        Completion {
            graph,
            terms,
            unfolder,
            roles,
            ranges,
            blocking: Blocking::for_expressivity(expressivity, terms, roles),
            branches: Vec::new(),
            disjunct_stats: DisjunctStats::default(),
            universals_over_top: true,
            queue: VecDeque::new(),
            quiet: (0, 0),
            quiet_sweeps: (0, 0),
            merging: false,
            merge_list: VecDeque::new(),
            caching: None,
            control: None,
            guesses: expressivity.cardinality_q || expressivity.cardinality,
            guesses_qualified: expressivity.cardinality_q,
            nominal_level_cap: nominal_level_cap(terms, roles),
            // Also whenever the arena has a qualified number restriction: `Expressivity` simplifies
            // some (`max(n, r, Bottom)`, which is `Top`) that the terms keep, and a max term the
            // choose rule does not see makes the tree grow for ever (TASK-246).
            chooses: expressivity.cardinality_q
                || expressivity.cardinality_d
                || terms.number_restrictions().1,
            rules: Vec::new(),
            individual_count: 0,
            individual_why: Vec::new(),
            datatypes: data::default_reasoner(),
            data_cardinality: expressivity.user_defined_datatype
                || expressivity.cardinality_d
                || expressivity.keys,
            failure: None,
            start: Vec::new(),
            reseed: None,
        }
    }

    /// Start from a completed ABox, which left `branches` open (the graph then keeps its undo
    /// trail), and make `addition` to it. The search goes on from where the ABox left it,
    /// expanding the nodes added to first, and a backtrack into one of its branches makes the
    /// addition again.
    pub fn from_completed_abox(mut self, branches: Vec<Branch>, addition: Addition) -> Self {
        if !branches.is_empty() {
            crate::prof::count(&crate::prof::OPEN_ABOX_TESTS, 1);
        }
        let open = branches.len();
        self.branches = branches;
        let nodes = self.make_addition(&addition);
        self.start = nodes.clone();
        self.reseed = Some(Reseed {
            addition,
            branches: open,
            nodes,
        });
        self
    }

    /// Make `addition` to the graph; the nodes it was made at.
    fn make_addition(&mut self, addition: &Addition) -> Vec<NodeId> {
        match addition {
            Addition::Root(concept) => vec![self.seed_root(*concept)],
            Addition::Types(types) => types
                .iter()
                .map(|&(individual, class)| {
                    let (node, merged) = self.individual_representative(individual);
                    self.add_type(node, class, DepSet::independent().union(&merged));
                    node
                })
                .collect(),
        }
    }

    /// The node that stands for `individual`, and the dependencies of the merges that made it
    /// so: what holds of the individual holds of the node because of them.
    pub fn individual_representative(&mut self, individual: IndividualId) -> (NodeId, DepSet) {
        let nominal = self
            .terms
            .find_nominal(individual)
            .expect("interned before the test");
        let node = self.individual_node(individual, nominal);
        let graph = &self.graph;
        (graph.same(node), graph.merge_dependency(node, true))
    }

    /// A node of its own for `concept`, as a concept test starts with.
    pub fn seed_root(&mut self, concept: TermId) -> NodeId {
        let root = self
            .graph
            .add_fresh_individual(self.terms, None, DepSet::independent());
        self.graph.set_concept_root(root, true);
        self.apply_universal_restrictions(root);
        // The individuals of a completed ABox may have universal restrictions over the top role.
        all_values::on_new_node(self, root);
        self.add_type(root, concept, DepSet::independent());
        root
    }

    /// The root of a concept test that started from a completed ABox; a backtrack into the
    /// ABox's branches may have made it again.
    pub fn reseeded_root(&self) -> Option<NodeId> {
        match &self.reseed {
            Some(Reseed {
                addition: Addition::Root(_),
                nodes,
                ..
            }) => nodes.first().copied(),
            _ => None,
        }
    }

    /// The branches left open, and the graph.
    pub fn into_parts(self) -> (Graph, Vec<Branch>) {
        (self.graph, self.branches)
    }

    /// Use `datatypes` for the literals.
    pub fn with_datatypes(mut self, datatypes: &'a DatatypeReasoner) -> Self {
        self.datatypes = datatypes;
        self
    }

    /// Start with the failure counts of the disjunctions that earlier tests left.
    pub fn with_disjunct_stats(mut self, stats: DisjunctStats) -> Self {
        self.disjunct_stats = stats;
        self
    }

    /// Say whether any universal restriction has a step over the top role (assumed so unless
    /// told otherwise).
    pub fn with_universals_over_top(mut self, universals_over_top: bool) -> Self {
        self.universals_over_top = universals_over_top;
        self
    }

    /// The failure counts of the disjunctions, to hand on to the next test.
    pub fn take_disjunct_stats(&mut self) -> DisjunctStats {
        std::mem::take(&mut self.disjunct_stats)
    }

    /// Stop when `control` says so (see [`Self::complete`]).
    pub fn with_control(mut self, control: &'a Control) -> Self {
        self.control = Some(control);
        self.data_cardinality &= control.options().full_datatype_reasoning;
        if control.options().order_blockers {
            self.blocking.order_blockers();
        }
        self
    }

    /// Apply `rules` to the `individuals` of the knowledge base whenever the nodes are saturated.
    pub fn with_rules(
        mut self,
        rules: Vec<swrl::CompiledRule>,
        individuals: usize,
        individual_why: Vec<DepSet>,
    ) -> Self {
        self.rules = rules;
        self.individual_count = individuals;
        self.individual_why = individual_why;
        self
    }

    /// Use `caching` to stop expanding nodes whose concept has a cached answer, and to cache the
    /// answers this test finds.
    pub fn with_caching(mut self, caching: Caching<'a>) -> Self {
        self.caching = Some(caching);
        self
    }

    /// Give a node the facts every node has (Pellet `applyUniversalRestrictions`): the self
    /// edge of each reflexive role. `Top` is added by the graph when the node is made.
    pub fn apply_universal_restrictions(&mut self, node: NodeId) {
        role_properties::apply_universal_restrictions(self, node);
    }

    /// Whether the choose rule is on.
    pub fn chooses(&self) -> bool {
        self.chooses
    }

    /// Whether the guess rule is on.
    pub fn guesses(&self) -> bool {
        self.guesses
    }

    /// Whether the guess rule also guesses for `max(1, r, Top)` (some restriction is qualified).
    pub fn guesses_qualified(&self) -> bool {
        self.guesses_qualified
    }

    pub fn graph(&self) -> &Graph {
        &self.graph
    }

    pub fn graph_mut(&mut self) -> &mut Graph {
        &mut self.graph
    }

    pub fn into_graph(self) -> Graph {
        self.graph
    }

    pub fn terms(&self) -> &'a Terms {
        self.terms
    }

    pub fn unfolder(&self) -> &'a Unfolder {
        self.unfolder
    }

    pub fn roles(&self) -> &'a RoleBox {
        self.roles
    }

    pub fn blocking(&self) -> Blocking<'a> {
        self.blocking
    }

    /// The open branches, oldest first; a branch's number is its index plus one.
    pub fn branches(&self) -> &[Branch] {
        &self.branches
    }

    pub(crate) fn branch_mut(&mut self, index: usize) -> &mut Branch {
        &mut self.branches[index]
    }

    /// Branch `index` and the disjunct statistics, borrowed together.
    pub(crate) fn branch_with_stats(&mut self, index: usize) -> (&mut Branch, &mut DisjunctStats) {
        (&mut self.branches[index], &mut self.disjunct_stats)
    }

    /// Open a branch, built from its number and the graph state before it, and try its first
    /// alternative. True if the graph is clash-free afterwards.
    pub fn open_branch(&mut self, build: impl FnOnce(u32, Mark) -> Branch) -> bool {
        crate::prof::count(&crate::prof::OR_BRANCHES, 1);
        let number = self.branches.len() as u32 + 1;
        let pending = self.queue.clone();
        self.branches
            .push(build(number, self.graph.mark()).with_pending(pending));
        self.try_branch(number as usize - 1)
    }

    /// For a rule with a long loop at `node`: every [`Ticker::EVERY`] steps ask whether the run
    /// is to stop. True if it is; the graph is then closed and [`Self::complete`] says why.
    pub(in crate::tableau) fn is_interrupted(&mut self, node: NodeId, ticker: &mut Ticker) -> bool {
        let Some(control) = self.control else {
            return false;
        };
        let Err(why) = ticker.tick(control) else {
            return false;
        };
        self.interrupt(node, why);
        true
    }

    /// Stop the run at `node` because of `why`: the graph is closed and [`Self::complete`] says
    /// so.
    pub(in crate::tableau) fn interrupt(&mut self, node: NodeId, why: Interruption) {
        self.failure = Some(why.into());
        self.graph
            .set_clash(Clash::unexplained(node, DepSet::independent()));
    }

    /// What says when to stop, if anything does.
    pub(in crate::tableau) fn control(&self) -> Option<&'a Control> {
        self.control
    }

    /// Whether the graph has a clash (Pellet `abox.isClosed`).
    pub fn is_closed(&self) -> bool {
        self.graph.clash().is_some()
    }

    /// Whether a rule at `x` has nothing more to do: the graph is closed, or what the rule
    /// itself did has merged or pruned `x` ([`Node::is_live`](crate::tableau::graph::Node::is_live)).
    pub(in crate::tableau) fn is_gone(&self, x: NodeId) -> bool {
        self.is_closed() || !self.graph.node(x).is_live()
    }

    /// Add `concept` to `node` (Pellet `CompletionStrategy.addType`), applying a universal
    /// restriction at once; ignored once closed.
    pub fn add_type(&mut self, node: NodeId, concept: TermId, ds: DepSet) {
        if self.is_closed() {
            return;
        }
        if self
            .graph
            .add_type(self.terms, self.roles, node, concept, ds)
        {
            self.on_new_type(node, concept);
            if self.graph.node(node).is_literal() {
                self.check_literal(node);
            }
        }
    }

    /// The rules that act on a concept when it arrives: all-values and the self rule, for each
    /// conjunct of a conjunction (which the graph has already split into the label).
    fn on_new_type(&mut self, node: NodeId, concept: TermId) {
        if let Term::And(conjuncts) = self.terms.get(concept) {
            for &conjunct in conjuncts.iter() {
                self.on_new_type(node, conjunct);
            }
        } else if self.graph.node(node).is_live() {
            // A self restriction among the earlier conjuncts can have merged the node away; the
            // node it went into got every concept of it, and these rules ran there.
            all_values::on_new_type(self, node, concept);
            self.apply_lazy_domains(node, concept);
            role_properties::on_new_type(self, node, concept);
        }
    }

    /// The node of the named individual `individual`, whose nominal is `nominal`; made, with the
    /// type `{individual}`, if no assertion mentioned it (Pellet adds every individual of the KB
    /// up front).
    pub fn individual_node(&mut self, individual: IndividualId, nominal: TermId) -> NodeId {
        if let Some(node) = self.graph.node_by_name(individual) {
            return node;
        }
        let node = self
            .graph
            .add_individual(self.terms, individual, DepSet::independent());
        self.apply_universal_restrictions(node);
        all_values::on_new_node(self, node);
        self.add_type(node, nominal, DepSet::independent());
        self.queue.push_back(node);
        node
    }

    /// Whether the guess rule and the functional max rule may make a nominal for `from`. The
    /// nominals they make are one level above `from`, and the SHOIQ tableau needs no level
    /// above the number of maximum restrictions: without the cap each such nominal has blockable
    /// neighbours of its own that ask for the next (Pellet has no cap, and runs out of memory
    /// on `gold-standard/sat-repros/funcinv-inverse-functional-nominal-chain.ofn`).
    pub fn may_make_nominal(&self, from: NodeId) -> bool {
        self.graph.node(from).nominal_level() < self.nominal_level_cap
    }

    /// A new nominal for the nodes the guess rule and the functional max rule make, one level
    /// above `from` (Pellet `createFreshIndividual(null, ds)` gives level 1 whatever the level of
    /// `from`).
    pub fn add_fresh_nominal(&mut self, from: NodeId, ds: DepSet) -> NodeId {
        let node = self.graph.add_fresh_individual(self.terms, None, ds);
        let level = self.graph.node(from).nominal_level().saturating_add(1);
        self.graph.set_nominal_level(node, level);
        self.apply_universal_restrictions(node);
        all_values::on_new_node(self, node);
        self.queue.push_back(node);
        node
    }

    /// A new successor-to-be of `parent` (Pellet `createFreshIndividual`).
    pub fn add_fresh_individual(&mut self, parent: NodeId, ds: DepSet) -> NodeId {
        let node = self
            .graph
            .add_fresh_individual(self.terms, Some(parent), ds);
        self.apply_universal_restrictions(node);
        all_values::on_new_node(self, node);
        node
    }

    /// Add the edge `from -role-> to` (Pellet `CompletionStrategy.addEdge`): the domain and
    /// range of the role and the universal restrictions that cover it are applied at once.
    pub fn add_edge(&mut self, from: NodeId, role: RoleExpr, to: NodeId, ds: DepSet) {
        if self.is_closed() {
            return;
        }
        if self
            .graph
            .add_edge(self.roles, from, role, to, ds.clone())
            .is_none()
        {
            return;
        }
        if !guess::on_new_edge(self, from, role, to, ds.clone()) {
            return;
        }
        self.apply_domain_range(from, role, to, &ds);
        if self.is_dead(from, to) {
            return;
        }
        self.apply_functionality(from, role, to);
        if self.is_dead(from, to) {
            return;
        }
        role_properties::apply_disjointness(self, from, role, to, &ds);
        all_values::on_new_edge(self, from, role, to, &ds);
        if self.is_dead(from, to) || !self.graph.node(to).is_individual() {
            return;
        }
        role_properties::on_new_edge(self, from, role, to, &ds);
        if !self.is_dead(from, to) {
            role_properties::apply_disjointness(self, to, role.inverse(), from, &ds);
        }
    }

    /// Whether the edge's ends have been merged away or the graph is closed.
    fn is_dead(&self, from: NodeId, to: NodeId) -> bool {
        self.is_closed() || self.graph.node(from).is_pruned() || self.graph.node(to).is_pruned()
    }

    /// A new edge may give a node more neighbours than a functional role or an unqualified
    /// `max(1, ..)` allows, at either end (Pellet `applyFunctionality`): merge them at once.
    fn apply_functionality(&mut self, from: NodeId, role: RoleExpr, to: NodeId) {
        for (x, r) in [(from, role), (to, role.inverse())] {
            // The merges at the first end can have merged the second away.
            if self.is_gone(x) {
                return;
            }
            if let Some(ds) = self.graph.node(x).at_most_one(self.terms, self.roles, r) {
                max::apply_functional(self, x, r, Terms::TOP, ds);
            }
        }
    }

    /// Domains go on the subject and ranges on the object, from the role box and from the TBox
    /// ranges, which cover an edge whose role is below theirs, seen from either end.
    fn apply_domain_range(&mut self, from: NodeId, role: RoleExpr, to: NodeId, ds: &DepSet) {
        // The role axioms behind a domain or range (a range is the domain of the inverse), and
        // the TBox axioms behind a range the unfolder absorbed.
        let roles = self.roles;
        let why = |r: RoleExpr, class: TermId| ds.union(&roles.why_domain(r, class));
        let mut types: Vec<(NodeId, TermId, DepSet)> = Vec::new();
        if crate::prof::is_on() {
            use crate::prof::{count_type, DOMAINS_APPLIED, DOMAINS_APPLIED_GUARDED};
            for &d in roles.eager_domains(role) {
                count_type(&DOMAINS_APPLIED, &DOMAINS_APPLIED_GUARDED, self.terms, d);
            }
        }
        types.extend(
            roles
                .eager_domains(role)
                .iter()
                .map(|&d| (from, d, why(role, d))),
        );
        types.extend(
            roles
                .eager_ranges(role)
                .iter()
                .map(|&r| (to, r, why(role.inverse(), r))),
        );
        for (i, &(range_role, class)) in self.ranges.iter().enumerate() {
            let (below, below_inverse) = (
                roles.is_sub_role_of(role, range_role),
                roles.is_sub_role_of(role.inverse(), range_role),
            );
            if below || below_inverse {
                let own = ds.union(&self.unfolder.range_why(i));
                if below {
                    types.push((to, class, own.union(&roles.why_sub(role, range_role))));
                }
                if below_inverse {
                    types.push((
                        from,
                        class,
                        own.union(&roles.why_sub(role.inverse(), range_role)),
                    ));
                }
            }
        }
        if roles.has_lazy_domains() {
            self.lazy_domains_along(from, role, to, ds, &mut types);
            self.lazy_domains_along(to, role.inverse(), from, ds, &mut types);
        }
        for (node, class, ds) in types {
            // An earlier type can merge either end away; what it was merged into got the edge.
            if self.graph.node(node).is_live() {
                self.add_type(node, class, ds);
            }
        }
    }

    /// The classes `subject` gets from the domains that wait for a filler, over the edge to
    /// `neighbour` (which `subject` sees as `role`): those whose filler `neighbour` is in.
    fn lazy_domains_along(
        &self,
        subject: NodeId,
        role: RoleExpr,
        neighbour: NodeId,
        edge_ds: &DepSet,
        out: &mut Vec<(NodeId, TermId, DepSet)>,
    ) {
        let label = self.graph.node(neighbour).label();
        for filler in label.types().filter(|&t| self.roles.is_lazy_filler(t)) {
            for &(then, domain) in self.roles.lazy_domains(role, filler) {
                let ds = edge_ds
                    .union(label.depends(filler).expect("in the label"))
                    .union(&self.roles.why_domain(role, domain));
                out.push((subject, then, ds));
            }
        }
    }

    /// Whether a lazy domain can fire from `x` or onto it, over an edge it has: a domain that
    /// waits for its filler needs the label of that neighbour to be complete, which a node left
    /// unexpanded because the cache knows its concept is not (it has none of what the concept
    /// entails but does not name).
    pub(super) fn lazy_domain_is_over_edge_of(&self, x: NodeId) -> bool {
        if !self.roles.has_lazy_domains() {
            return false;
        }
        self.graph
            .seen_by_neighbours(x)
            .any(|(_, _, role)| self.roles.has_lazy_domains_over(role))
    }

    /// `node` is now in the named class `filler`: each node with an edge to it that a lazy
    /// domain covers is in the class that domain gives ([`RoleBox::lazy_domains`]).
    pub(super) fn apply_lazy_domains(&mut self, node: NodeId, filler: TermId) {
        if !self.roles.is_lazy_filler(filler) {
            return;
        }
        let mut found = Vec::new();
        for (e, subject, role) in self.graph.seen_by_neighbours(node) {
            if !self.graph.node(subject).is_live() {
                continue;
            }
            for &(then, domain) in self.roles.lazy_domains(role, filler) {
                let ds = self
                    .graph
                    .edge(e)
                    .ds
                    .union(self.graph.node(node).depends(filler).expect("just added"))
                    .union(&self.roles.why_domain(role, domain));
                found.push((subject, then, ds));
            }
        }
        for (subject, then, ds) in found {
            if self.graph.node(subject).is_live() && self.graph.node(node).is_live() {
                self.add_type(subject, then, ds);
            }
        }
    }

    /// Run the rules to completion. True if a clash-free graph was built, false if every
    /// clash is unavoidable (Pellet `EmptySRIQStrategy.complete`). `Err` if the control stopped
    /// the run first, or something it met could not be decided.
    pub fn complete(&mut self) -> Result<bool, Unsupported> {
        let answer = self.search()?;
        // A refusal closes its branch, so a run that saw one has no answer, wherever it was seen
        // (loading, a branch being retried, a rule).
        match self.failure.take() {
            Some(failure) => Err(failure),
            None => Ok(answer),
        }
    }

    fn search(&mut self) -> Result<bool, Unsupported> {
        self.queue = if self.start.is_empty() {
            self.graph
                .node_ids()
                .filter(|&n| {
                    self.graph.node(n).is_individual() && self.graph.node(n).parent().is_none()
                })
                .collect()
        } else {
            self.start.iter().copied().collect()
        };
        // Loading the individuals can already have ended in a clash.
        if self.is_closed() {
            if !self.backtrack() {
                return Ok(false);
            }
            self.graph.clear_clash();
        }
        loop {
            while let Some(&x) = self.queue.front() {
                if let Some(control) = self.control {
                    control.node_expanding()?;
                }
                self.expand(x);
                if let Some(failure) = self.failure.take() {
                    return Err(failure);
                }
                if self.is_closed() {
                    if let Some(control) = self.control {
                        control.backtracked();
                    }
                    if !self.backtrack() {
                        return Ok(false);
                    }
                    self.graph.clear_clash();
                } else if self.blocking.is_dynamic() {
                    self.requeue_ancestor_if_needed(x);
                }
                if self.branches.is_empty() {
                    // Nothing can be restored to, so the undo records are dead weight.
                    self.graph.forget_history();
                }
            }
            // Pellet stops here, but a node dropped as blocked, or left behind by a requeued
            // parent, may have work after all (its blocker was itself blocked since).
            self.queue = self.nodes_with_work();
            if !self.queue.is_empty() {
                self.note_sweep();
            }
            if self.queue.is_empty() {
                data::recheck(self);
                if self.is_closed() {
                    if let Some(control) = self.control {
                        control.backtracked();
                    }
                    if !self.backtrack() {
                        return Ok(false);
                    }
                    self.graph.clear_clash();
                    continue;
                }
            }
            if self.queue.is_empty() && self.has_swrl_rules() {
                // The nodes are saturated: the rules may give them more to do (Pellet runs
                // them whenever a sweep changes nothing).
                if self.apply_swrl_rules() {
                    if self.is_closed() {
                        if let Some(control) = self.control {
                            control.backtracked();
                        }
                        if !self.backtrack() {
                            return Ok(false);
                        }
                        self.graph.clear_clash();
                    }
                    self.queue = self.nodes_with_work();
                    // What the rules did may need the rules again, after the nodes.
                    continue;
                }
            }
            if self.queue.is_empty() {
                self.cache_satisfiable_concepts();
                return Ok(true);
            }
        }
    }

    /// A sweep found nodes with work. If sweep after sweep does while nothing but blocked flags
    /// changes, the nodes are unblocked when swept and blocked again when expanded, for ever:
    /// [`Blocking::order_blockers`] ends that.
    fn note_sweep(&mut self) {
        if self.is_quiet_for_long(|c| &mut c.quiet_sweeps) {
            self.blocking.order_blockers();
            self.graph.outdate_blocking();
        }
    }

    /// The live, unblocked individuals that have something for a rule to do.
    fn nodes_with_work(&mut self) -> VecDeque<NodeId> {
        let mut nodes = VecDeque::new();
        for x in self.graph.node_ids().collect::<Vec<_>>() {
            let n = self.graph.node(x);
            if n.is_individual()
                && (self.can_apply(x, &PENDING) || guess::pending(self, x))
                && !self.is_dead_or_blocked(x)
                && !self.is_satisfiable_by_cache(x)
            {
                nodes.push_back(x);
            }
        }
        nodes
    }

    /// Whether some rule has a concept at `x` not yet looked at.
    fn can_apply(&self, x: NodeId, buckets: &[Bucket]) -> bool {
        buckets.iter().any(|&b| self.graph.node(x).can_apply(b))
    }

    /// Apply the rules in turn to `x`, the head of the queue; false if one ended in a clash, or
    /// merged `x` into another node (the nominal rule, a functional role), when `x` is dropped
    /// from the queue: the rules that follow are not for a pruned node.
    fn apply_rules(&mut self, rules: &[Rule], x: NodeId) -> bool {
        for rule in rules {
            rule(self, x);
            if self.is_closed() {
                return false;
            }
            let node = self.graph.node(x);
            if !node.is_live() {
                self.queue.pop_front();
                return false;
            }
        }
        true
    }

    /// Bring the head of the queue, `x`, to saturation and queue its successors (Pellet
    /// `EmptySRIQStrategy.expand`): unfolding and disjunction until they have nothing new, then
    /// the existential and minimum rules, then choose and max, round again while anything
    /// new came up. A node that is blocked, merged or pruned is dropped with its subtree.
    fn expand(&mut self, x: NodeId) {
        if self.expand_from_cache(x) {
            return;
        }
        loop {
            if self.is_dead_or_blocked(x) {
                self.queue.pop_front();
                return;
            }
            if !self.apply_rules(&[nominal::apply, guess::apply], x) {
                return;
            }
            if !self.apply_rules(&[unfolding::apply, disjunction::apply], x) {
                return;
            }
            if self.can_apply(x, &ATOMIC) {
                continue;
            }
            if self.blocking.is_dynamic() && self.is_dead_or_blocked(x) {
                self.queue.pop_front();
                return;
            }
            if !self.apply_rules(&[some_values::apply, min::apply], x) {
                return;
            }
            if self.can_apply(x, &ATOMIC) {
                continue;
            }
            if !self.apply_rules(&[choose::apply, max::apply, data::apply], x) {
                return;
            }
            if !self.can_apply(x, &CREATING) {
                break;
            }
        }
        self.queue.pop_front();
        if self.is_going_round() {
            return;
        }
        // Not the parent: an edge to it that is stored from `x` (an inverse role, merged nodes)
        // would queue it again and it would queue `x`, for ever (`sat-repros/slow-shoiq-4512*`).
        let parent = self.graph.node(x).parent();
        let successors: Vec<NodeId> = self
            .graph
            .node(x)
            .out_edges()
            .iter()
            .map(|&e| self.graph.edge(e).to)
            .filter(|&y| {
                y != x
                    && Some(y) != parent
                    && self.graph.node(y).is_individual()
                    && !self.graph.node(y).is_root()
            })
            .collect();
        self.queue.extend(successors);
    }

    /// Called as each node is done with: whether more nodes than the graph has were done with
    /// since anything in it but blocked flags last changed, so that the queue is feeding itself.
    /// Edges can lead back up the tree (merged nodes: `sat-repros/funcinv-queue-cycle-*.ofn`),
    /// and the nodes round such a cycle would queue each other for ever. Queueing no more lets
    /// the queue run out; [`Completion::nodes_with_work`] then finds any node left behind.
    fn is_going_round(&mut self) -> bool {
        self.is_quiet_for_long(|c| &mut c.quiet)
    }

    /// Count an event in the `(content version, count)` that `counter` picks: whether there
    /// have been more of them than the graph has nodes since its content last changed.
    fn is_quiet_for_long(&mut self, counter: fn(&mut Self) -> &mut (u64, usize)) -> bool {
        let (version, nodes) = (self.graph.content_version(), self.graph.len());
        let quiet = counter(self);
        if quiet.0 != version {
            *quiet = (version, 0);
        }
        quiet.1 += 1;
        quiet.1 > nodes
    }

    /// Whether `x` is merged, pruned or blocked, recording the blocked flag.
    pub(super) fn is_dead_or_blocked(&mut self, x: NodeId) -> bool {
        let n = self.graph.node(x);
        !n.is_live() || self.blocking.update(&mut self.graph, x)
    }

    /// With inverse roles a successor can add concepts to its parent: expand the parent again
    /// before its subtree (Pellet `parentNeedsExpanding`).
    ///
    /// A universal restriction can also send concepts past the parent, to any ancestor, which
    /// Pellet leaves until the queue is empty. A tree that grows for as long as the ancestor
    /// has not made them (`some(r, A)` there is what lets a node below be blocked) never
    /// empties it, so at every [`ANCESTOR_CHECK_DEPTH`]th level all the ancestors are looked
    /// at, and the highest with work is expanded again
    /// (`sat-repros/funcinv-ancestor-left-waiting.ofn`).
    fn requeue_ancestor_if_needed(&mut self, x: NodeId) {
        let ancestors = self.graph.ancestors(x);
        let depth = ancestors.clone().count();
        let reach = if depth % ANCESTOR_CHECK_DEPTH == 0 {
            depth
        } else {
            1
        };
        let waiting = ancestors
            .take(reach)
            .filter(|&a| self.can_apply(a, &PENDING))
            .last();
        if let Some(a) = waiting {
            let subtree = self.subtree(a);
            self.queue.retain(|n| !subtree.contains(n));
            self.queue.push_front(a);
        }
    }

    /// `x` and the nodes below it along out-edges (Pellet `getDescendants`).
    fn subtree(&self, x: NodeId) -> HashSet<NodeId> {
        let mut nodes = vec![x];
        let mut seen = HashSet::from_iter([x]);
        let mut i = 0;
        while i < nodes.len() {
            for &e in self.graph.node(nodes[i]).out_edges() {
                let y = self.graph.edge(e).to;
                if self.graph.node(y).is_individual()
                    && !self.graph.node(y).is_root()
                    && seen.insert(y)
                {
                    nodes.push(y);
                }
            }
            i += 1;
        }
        seen
    }

    /// Jump back to the latest branch the clash depends on and try its next alternative,
    /// dropping the branches after it, until some alternative is clash-free (Pellet
    /// `SROIQStrategy.backtrack`). False if the clash depends on no branch, so it is final.
    fn backtrack(&mut self) -> bool {
        loop {
            crate::prof::count(&crate::prof::BACKTRACKS, 1);
            let target = self
                .graph
                .clash()
                .expect("backtracking needs a clash")
                .backjump_target() as usize;
            if target == 0 {
                return false;
            }
            assert!(
                target <= self.branches.len(),
                "clash depends on a branch that does not exist"
            );
            self.branches.truncate(target);
            self.clear_merge_list();
            if self.retry_branch(target - 1) {
                self.queue = self.branches[target - 1].pending().clone();
                if let Some(mut reseed) = self.reseed.take_if(|r| target <= r.branches) {
                    // The branch is older than the addition: the restore dropped it.
                    crate::prof::count(&crate::prof::RESEEDS, 1);
                    reseed.nodes = self.make_addition(&reseed.addition);
                    // The branches up to this one are older than what is now added, the later
                    // ones (the ABox's are dropped) are newer.
                    reseed.branches = target;
                    for &node in reseed.nodes.iter().rev() {
                        self.queue.push_front(node);
                    }
                    self.reseed = Some(reseed);
                    if self.is_closed() {
                        continue;
                    }
                }
                return true;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A refusal while loading closes the graph without any branch: that is no answer
    /// (TASK-267: it was reported as unsatisfiable).
    #[test]
    fn a_refusal_before_the_first_rule_is_not_an_answer() {
        let terms = Terms::new();
        let roles = RoleBox::prepare(&Default::default(), 0);
        let unfolder = Unfolder::default();
        let mut c = Completion::new(
            &Expressivity::default(),
            Graph::new(),
            &terms,
            &unfolder,
            &roles,
            &[],
        );
        let root = c.seed_root(Terms::TOP);
        c.refuse(root, DepSet::independent(), "cannot tell".into());
        assert!(c.complete().is_err());
    }
}

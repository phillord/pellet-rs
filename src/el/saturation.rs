//! Queue-based saturation for EL (Pellet `SimplifiedELClassifier`).
//!
//! Every class expression that occurs in the TBox gets a concept. Each
//! asserted `sub SubClassOf sup` queues the pair of concepts, and processing
//! a queued pair `(sub, sup)` applies the completion rules:
//!
//! - the super classes of `sup` become super classes of `sub`;
//! - an intersection `sup` gives each conjunct, and `sup` being a conjunct
//!   of an intersection whose other conjuncts `sub` already has gives that
//!   intersection;
//! - an existential `sup = some(p, q)` gives the edge `sub -p-> q`;
//! - a new super class `sup` of `sub` gives every `p`-predecessor of `sub`
//!   the existential `some(r, sup)` for each super-role `r` of `p`;
//! - a new edge `pred -p-> succ` is also made to every super class of
//!   `succ`, gives `pred` the existentials over `succ` of the super-roles
//!   of `p`, and gives `pred` the domain of `p`.
//!
//! A reflexive role (asserted, a super-role of one, or entailed by a chain of them) gives every
//! concept the edge `c -r-> c` and puts its range on Top. Pellet's classifier only does the
//! range, and uses the domains and ranges asserted for the role itself, not for its super-roles;
//! pellet-rs deviates from it there, as the tableau, HermiT and Pellet's own tableau agree
//! (TASK-156).
//!
//! Anything that becomes a subclass of `Bottom` is unsatisfiable, and so is
//! every predecessor of it.
//!
//! When the roles include transitive roles or role chains (Pellet's `hasComplexRoles` misses
//! `r0 o r0 <= r1` with `r1 <= r0`, so [`RoleBox::has_role_compositions`] is used; TASK-249), a new edge is also composed with the edges around it,
//! through the [`RoleChainCache`], and successors are stored for that.
//! Nominals in class expressions are not EL in Pellet and are refused (see
//! [`super::classifier`]); an individual of the ABox is a nominal concept
//! that behaves as a named class, with the assertions as axioms about it.
//! Pellet's flags `PREPROCESS_DOMAINS` and
//! `MATERIALIZE_SUPER_PROPERTIES` are fixed to false there, so only that
//! behaviour is ported.
//!
//! Differences from Pellet, none visible in the result: `addSuccessor` uses
//! a work list rather than recursion, so deep role/subclass chains cannot
//! overflow the stack; the saturation is a function returning its result
//! rather than state kept in the classifier.

use std::collections::VecDeque;

use rustc_hash::FxHashMap as HashMap;

use super::concept::{ConceptId, Concepts, Shape};
use super::conjunctions::Conjunctions;
use super::role_chains::RoleChainCache;
use super::role_restrictions::RoleRestrictionCache;
use super::trace::{Edge, Tracer};
use crate::kb::rbox::RoleBox;
use crate::options::{Control, Interruption, Ticker};
use crate::reasoner::Unsupported;
use crate::tableau::depset::DepSet;
use crate::tbox::{Axiom, Axioms};
use crate::terms::{ClassId, RoleExpr, Term, TermId, Terms};

pub use crate::expressivity::NotEl;

/// Why saturation stopped without a result.
#[derive(Debug)]
pub enum ElError {
    /// The ontology is not EL.
    NotEl(NotEl),
    /// The run was stopped by the timeout, the interrupt or the monitor.
    Interrupted(Interruption),
}

impl From<NotEl> for ElError {
    fn from(e: NotEl) -> Self {
        ElError::NotEl(e)
    }
}

impl From<Interruption> for ElError {
    fn from(e: Interruption) -> Self {
        ElError::Interrupted(e)
    }
}

impl From<ElError> for Unsupported {
    fn from(e: ElError) -> Self {
        match e {
            ElError::NotEl(e) => Unsupported::new(e.0),
            ElError::Interrupted(why) => why.into(),
        }
    }
}

/// Queue pops between looks at the [`Control`] (and reports to its monitor), minus one (a mask).
const CHECK_EVERY_MASK: u64 = 1023;

/// The result of saturating: every concept with all its super classes.
#[derive(Debug)]
pub struct Saturation {
    pub concepts: Concepts,
    pub top: ConceptId,
    pub bottom: ConceptId,
    /// The axioms behind each fact, if the run was traced ([`saturate_traced`]).
    pub trace: Option<Tracer>,
}

impl Saturation {
    /// Whether `c` is a subclass of `Bottom`.
    pub fn is_unsatisfiable(&self, c: ConceptId) -> bool {
        self.concepts.has_super_class(c, self.bottom)
    }

    /// The axioms behind `sub SubClassOf sup`, which must hold, in a traced run.
    pub fn why_super(&self, sub: ConceptId, sup: ConceptId) -> DepSet {
        self.trace
            .as_ref()
            .map_or_else(DepSet::empty, |t| t.pair(sub, sup))
    }
}

/// Saturate the asserted `tbox` over the roles of `roles`. `classes` are the
/// named classes of the knowledge base; each gets a concept even if no axiom
/// mentions it.
pub fn saturate(
    terms: &mut Terms,
    tbox: &Axioms,
    roles: &RoleBox,
    classes: impl IntoIterator<Item = ClassId>,
    control: &Control,
) -> Result<Saturation, ElError> {
    run(terms, tbox, roles, classes, control, None)
}

/// [`saturate`], recording the axioms behind every fact in the result's [`Saturation::trace`].
/// `roles` should be traced ([`RoleBox::with_tracing`]) for the sub-role steps to be named.
pub fn saturate_traced(
    terms: &mut Terms,
    tbox: &Axioms,
    roles: &RoleBox,
    classes: impl IntoIterator<Item = ClassId>,
    control: &Control,
    tracer: Tracer,
) -> Result<Saturation, ElError> {
    run(terms, tbox, roles, classes, control, Some(tracer))
}

fn run(
    terms: &mut Terms,
    tbox: &Axioms,
    roles: &RoleBox,
    classes: impl IntoIterator<Item = ClassId>,
    control: &Control,
    trace: Option<Tracer>,
) -> Result<Saturation, ElError> {
    let restrictions = RoleRestrictionCache::new(terms, roles);
    let complex = roles.has_role_compositions();
    let mut concepts = Concepts::new();
    let top = concepts.intern(terms.top());
    let bottom = concepts.intern(terms.bottom());
    let mut c = Classifier {
        control,
        terms,
        roles,
        restrictions,
        chains: RoleChainCache::new(roles),
        complex,
        concepts,
        top,
        bottom,
        queue: VecDeque::new(),
        existentials: HashMap::default(),
        conjunctions: Conjunctions::default(),
        wholes: Vec::new(),
        scratch: Vec::new(),
        edge_work: Vec::new(),
        composed: Vec::new(),
        trace,
        ticker: Ticker::default(),
    };
    let t = crate::prof::time(crate::prof::Phase::ElSetup);
    c.control.check()?;
    c.create_concepts(tbox, classes)?;
    drop(t);
    let _t = crate::prof::time(crate::prof::Phase::ElQueue);
    c.process_queue()?;
    Ok(Saturation {
        concepts: c.concepts,
        top,
        bottom,
        trace: c.trace,
    })
}

struct Classifier<'a> {
    control: &'a Control,
    terms: &'a mut Terms,
    roles: &'a RoleBox,
    restrictions: RoleRestrictionCache,
    chains: RoleChainCache,
    /// Whether edges are composed (transitive roles or role chains exist).
    complex: bool,
    concepts: Concepts,
    top: ConceptId,
    bottom: ConceptId,
    /// Pairs `(sub, sup)` waiting for the completion rules.
    queue: VecDeque<(ConceptId, ConceptId)>,
    /// The concepts of the existentials `some(p, ..)` whose filler has the concept `q`, by `(p, q)`.
    /// Several terms can share a filler concept (a range rewrites a filler into an alias), so
    /// the concepts are kept, not rebuilt from the filler's term.
    existentials: HashMap<(RoleExpr, ConceptId), Vec<ConceptId>>,
    /// The intersections each concept is a conjunct of.
    conjunctions: Conjunctions,
    /// Scratch space for [`Conjunctions::completed`], kept to save allocating per pair.
    wholes: Vec<ConceptId>,
    /// Scratch space for the super classes passed on per pair.
    scratch: Vec<ConceptId>,
    /// Scratch space for the edges [`Classifier::add_successor`] works through.
    edge_work: Vec<Edge>,
    /// Scratch space for [`Classifier::composed_edges`].
    composed: Vec<Composed>,
    /// The axioms behind each fact, when tracing.
    trace: Option<Tracer>,
    /// Paces the looks at the control while setting up and while making edges.
    ticker: Ticker,
}

/// A composed edge and the two edges it is composed of.
type Composed = (Edge, Edge, Edge);

/// A fact that holds by the shape of the concepts alone.
fn structural(_: &Tracer) -> DepSet {
    DepSet::empty()
}

impl Classifier<'_> {
    // ---- Setting up concepts and the initial queue ----

    /// Count a step of the setup; every so many, tell the monitor the concepts made so far and
    /// look at the control.
    fn tick(&mut self) -> Result<(), Interruption> {
        if self.ticker.due() {
            self.control.el_progress(0, self.concepts.len())?;
        }
        Ok(())
    }

    fn create_concepts(
        &mut self,
        tbox: &Axioms,
        classes: impl IntoIterator<Item = ClassId>,
    ) -> Result<(), ElError> {
        // Top and Bottom already exist; give them their own rules.
        self.add_to_queue(self.bottom, self.top, structural);
        self.concepts.add_super_class(self.top, self.top);
        self.concepts.add_super_class(self.bottom, self.bottom);
        for class in classes {
            self.tick()?;
            let t = self.terms.class(class);
            self.create_concept(t)?;
        }
        for (i, axiom) in tbox.iter().enumerate() {
            self.tick()?;
            if let Some(t) = &mut self.trace {
                t.load_axiom(i);
            }
            self.process_axiom(axiom)?;
        }
        // Everything reflexive roles say about their range holds of Top.
        for &r in self.roles.entailed_reflexive_roles() {
            if let Some(range) = self.restrictions.range(RoleExpr::Named(r)) {
                self.axiom(self.terms.top(), range, Tracer::role_axioms)?;
            }
        }
        // Domains and ranges are looked up by term while saturating.
        let restricted: Vec<_> = self
            .restrictions
            .domains()
            .chain(self.restrictions.ranges())
            .map(|(_, t)| t)
            .collect();
        for t in restricted {
            self.tick()?;
            self.create_concept(t)?;
        }
        self.add_reflexive_edges()?;
        Ok(())
    }

    /// A reflexive role `r` relates every instance of a concept to itself, so each concept has
    /// the edge `c -r-> c`: the existentials over `c`, the domain of `r` and the role chains
    /// through `r` then apply as to any edge. Pellet's Java classifier only puts the range on
    /// Top (see above) and so misses these (TASK-156; the tableau and HermiT find them).
    fn add_reflexive_edges(&mut self) -> Result<(), Interruption> {
        let reflexive = self.roles.entailed_reflexive_roles();
        let concepts: Vec<_> = self.concepts.ids().filter(|&c| c != self.bottom).collect();
        for &r in reflexive {
            for &c in &concepts {
                self.tick()?;
                let why = self.tw(Tracer::role_axioms);
                self.add_successor(c, RoleExpr::Named(r), c, why)?;
            }
        }
        Ok(())
    }

    fn process_axiom(&mut self, axiom: &Axiom) -> Result<(), NotEl> {
        match axiom {
            Axiom::SubClassOf { sub, sup } => self.axiom(*sub, *sup, Tracer::asserted),
            Axiom::EquivalentClasses(a, b) => {
                self.axiom(*a, *b, Tracer::asserted)?;
                self.axiom(*b, *a, Tracer::asserted)
            }
            Axiom::DisjointClasses(cs) => {
                for (i, &a) in cs.iter().enumerate() {
                    for &b in &cs[i + 1..] {
                        let both = self.terms.and([a, b]);
                        self.axiom(both, self.terms.bottom(), Tracer::asserted)?;
                    }
                }
                Ok(())
            }
        }
    }

    /// Queue `sub SubClassOf sup`, creating the concepts it needs. `why` names its axioms.
    fn axiom(
        &mut self,
        sub: TermId,
        sup: TermId,
        why: impl FnOnce(&Tracer) -> DepSet,
    ) -> Result<(), NotEl> {
        let sub = self.create_concept(sub)?;
        let sup = self.create_concept(sup)?;
        self.add_to_queue(sub, sup, why);
        Ok(())
    }

    /// What `why` says of the axioms behind a fact, or the empty set when not tracing.
    fn tw(&self, why: impl FnOnce(&Tracer) -> DepSet) -> DepSet {
        self.trace.as_ref().map_or_else(DepSet::empty, why)
    }

    /// The concept for `t` and, first, for everything inside it.
    fn create_concept(&mut self, t: TermId) -> Result<ConceptId, NotEl> {
        if let Some(c) = self.concepts.find(t) {
            return Ok(c);
        }
        let term = self.terms.get(t).clone();
        let id = match term {
            Term::Top | Term::Bottom => unreachable!("created up front"),
            // The classifier only sees nominals that stand for individuals
            // (see `expressivity::el_expressivity`): they behave as named classes.
            Term::Class(_) | Term::Nominal(_) => self.concepts.intern(t),
            Term::And(operands) => {
                let id = self.concepts.intern(t);
                let mut conjuncts = Vec::with_capacity(operands.len());
                for &operand in operands.iter() {
                    let conjunct = self.create_concept(operand)?;
                    self.add_to_queue(id, conjunct, structural);
                    conjuncts.push(conjunct);
                }
                self.conjunctions.add(id, &conjuncts);
                self.concepts.set_conjuncts(id, &conjuncts);
                id
            }
            Term::Some(p, filler) => {
                if p.is_inverse() {
                    return Err(NotEl(format!("inverse role in restriction {term:?}")));
                }
                // The range of p is part of every filler: rewrite to that.
                if let Some(range) = self.restrictions.range(p) {
                    let ranged = self.terms.and([range, filler]);
                    if ranged != filler {
                        let rewritten = self.terms.some(p, ranged);
                        let id = self.create_concept(rewritten)?;
                        self.concepts.alias(t, id);
                        return Ok(id);
                    }
                }
                let id = self.concepts.intern(t);
                let succ = self.create_concept(filler)?;
                self.concepts.set_existential(id, p, succ);
                let same_filler = self.existentials.entry((p, succ)).or_default();
                if !same_filler.contains(&id) {
                    same_filler.push(id);
                }
                // Queue (id, id) so the edge id -p-> succ is made when the
                // pair is processed. Adding it here would miss inferences
                // through sub-roles. This is before id is its own super
                // class (below), so the queueing has an effect.
                self.add_to_queue(id, id, structural);
                id
            }
            _ => return Err(NotEl(format!("{term:?} is not an EL expression"))),
        };
        self.concepts.add_super_class(id, id);
        self.add_to_queue(id, self.top, structural);
        Ok(id)
    }

    // ---- Completion rules ----

    /// Run the rules until nothing is queued, looking at the control every few pops.
    fn process_queue(&mut self) -> Result<(), Interruption> {
        let mut pops = 0u64;
        while let Some((sub, sup)) = self.queue.pop_front() {
            crate::prof::count(&crate::prof::EL_PAIRS, 1);
            self.add_super_class(sub, sup)?;
            pops += 1;
            if pops & CHECK_EVERY_MASK == 0 {
                self.control.el_progress(pops, self.concepts.len())?;
            }
        }
        Ok(())
    }

    /// Record `sup` as a super class of `sub`, and queue it if new.
    fn add_to_queue(
        &mut self,
        sub: ConceptId,
        sup: ConceptId,
        why: impl FnOnce(&Tracer) -> DepSet,
    ) {
        if self.concepts.add_super_class(sub, sup) {
            if let Some(t) = &mut self.trace {
                let why = why(t);
                t.set_pair(sub, sup, why);
            }
            self.queue.push_back((sub, sup));
        }
    }

    /// Apply the rules for the new fact `sub` is a subclass of `sup`.
    fn add_super_class(&mut self, sub: ConceptId, sup: ConceptId) -> Result<(), Interruption> {
        if sup == self.bottom {
            let preds = self.all_predecessors(sub);
            for (pred, p) in preds {
                self.add_to_queue(pred, sup, |t| {
                    t.pair(sub, sup).union(&t.edge((pred, p, sub)))
                });
            }
            return Ok(());
        }

        // Passing on only the direct super classes of `sup` is enough: each
        // inherited one is then passed on by the pair that gave it. Passing
        // on all of them made a chain of n classes cost n^3.
        let mut supers = std::mem::take(&mut self.scratch);
        supers.extend(self.concepts.direct_super_classes(sup));
        for sup_of_sup in supers.drain(..) {
            crate::prof::count(&crate::prof::EL_INHERIT_TRIES, 1);
            if sup_of_sup != sup && self.concepts.add_inherited_super_class(sub, sup_of_sup) {
                crate::prof::count(&crate::prof::EL_INHERIT_NEW, 1);
                if let Some(t) = &mut self.trace {
                    let why = t.pair(sub, sup).union(&t.pair(sup, sup_of_sup));
                    t.set_pair(sub, sup_of_sup, why);
                }
                self.queue.push_back((sub, sup_of_sup));
            }
        }
        self.scratch = supers;

        match self.concepts.shape(sup) {
            Shape::And { start, len } => {
                for i in start..start + len {
                    let conjunct = self.concepts.conjunct(i);
                    self.add_to_queue(sub, conjunct, |t| t.pair(sub, sup));
                }
            }
            Shape::Some(p, succ) => {
                // The existential may be a rewritten one, whose filler carries the range of `p`.
                let mut why = self.tw(|t| t.pair(sub, sup));
                if self.trace.is_some() && self.restrictions.range(p).is_some() {
                    why = why.union(&self.tw(Tracer::role_axioms));
                }
                self.add_successor(sub, p, succ, why)?;
            }
            Shape::Other => {}
        }

        let mut wholes = std::mem::take(&mut self.wholes);
        self.conjunctions.completed(
            sup,
            |c| self.concepts.has_super_class(sub, c),
            self.concepts.super_classes(sub),
            self.concepts.super_class_count(sub),
            &mut wholes,
        );
        for whole in wholes.drain(..) {
            let why = self.conjuncts_why(sub, whole);
            self.add_to_queue(sub, whole, |_| why);
        }
        self.wholes = wholes;

        // Most concepts have few existentials over `sup`, but a hub concept
        // can have very many predecessors: only collect those when needed.
        let roles: Vec<_> = self.concepts.predecessor_roles(sub).collect();
        for p in roles {
            let somes = self.existentials_over(p, sup);
            if somes.is_empty() {
                continue;
            }
            let preds: Vec<_> = self.concepts.predecessors(sub, p).collect();
            for pred in preds {
                for &(r, some) in &somes {
                    let roles = self.roles;
                    self.add_to_queue(pred, some, |t| {
                        t.pair(sub, sup)
                            .union(&t.edge((pred, p, sub)))
                            .union(&roles.why_sub(p, r))
                    });
                }
            }
        }
        Ok(())
    }

    /// The existentials `some(r, ..)` over `sup` that have a concept, for every
    /// super-role `r` of `p`: what a `p`-predecessor of a `sup` gets.
    fn existentials_over(&self, p: RoleExpr, sup: ConceptId) -> Vec<(RoleExpr, ConceptId)> {
        self.roles
            .super_roles(p)
            .iter()
            .filter_map(|&r| Some((r, self.existentials.get(&(r, sup))?)))
            .flat_map(|(r, somes)| somes.iter().map(move |&some| (r, some)))
            .collect()
    }

    /// Make the edge `pred -p-> succ`, and what follows from a new edge.
    ///
    /// An edge is recorded when it is put on the work list, not when it is taken off, so no edge
    /// is on the list twice (a concept with hundreds of super classes gave each edge to each of
    /// them hundreds of times). The edges are the same; their consequences come in another order.
    ///
    /// One edge can compose into very many, so the control is looked at on the way.
    fn add_successor(
        &mut self,
        pred: ConceptId,
        p: RoleExpr,
        succ: ConceptId,
        why: DepSet,
    ) -> Result<(), Interruption> {
        if !self.concepts.add_successor(pred, p, succ) {
            return Ok(());
        }
        if let Some(t) = &mut self.trace {
            t.set_edge((pred, p, succ), why);
        }
        let mut work = std::mem::take(&mut self.edge_work);
        work.push((pred, p, succ));
        while let Some((pred, p, succ)) = work.pop() {
            self.ticker.tick(self.control)?;
            crate::prof::count(&crate::prof::EL_EDGE_NEW, 1);
            if succ == self.bottom {
                self.add_to_queue(pred, self.bottom, |t| t.edge((pred, p, succ)));
                continue;
            }
            // An edge to a concept is an edge to all its super classes.
            let start = work.len();
            self.concepts.add_edges_to_supers(pred, p, succ, &mut work);
            if let Some(t) = &mut self.trace {
                for &(pred, p, s) in &work[start..] {
                    let why = t.edge((pred, p, succ)).union(&t.pair(succ, s));
                    t.set_edge((pred, p, s), why);
                }
            }
            for (r, some) in self.existentials_over(p, succ) {
                let roles = self.roles;
                self.add_to_queue(pred, some, |t| {
                    t.edge((pred, p, succ)).union(&roles.why_sub(p, r))
                });
            }
            if let Some(domain) = self.restrictions.domain(p) {
                let domain = self.known(domain);
                self.add_to_queue(pred, domain, |t| {
                    t.edge((pred, p, succ)).union(&t.role_axioms())
                });
            }
            // Individuals have no existential to carry a range, so it is
            // applied to them directly.
            if let Some(range) = self.restrictions.range(p) {
                if matches!(self.terms.get(self.concepts.term(succ)), Term::Nominal(_)) {
                    let range = self.known(range);
                    self.add_to_queue(succ, range, |t| {
                        t.edge((pred, p, succ)).union(&t.role_axioms())
                    });
                }
            }
            if self.complex {
                let mut composed = std::mem::take(&mut self.composed);
                self.composed_edges(pred, p, succ, &mut composed);
                for ((pp, sup, ss), first, second) in composed.drain(..) {
                    let ss = self.with_range(sup, ss);
                    if self.concepts.add_successor(pp, sup, ss) {
                        if let Some(t) = &mut self.trace {
                            let why = t.edge(first).union(&t.edge(second)).union(&t.role_axioms());
                            t.set_edge((pp, sup, ss), why);
                        }
                        work.push((pp, sup, ss));
                    }
                }
                self.composed = composed;
            }
        }
        self.edge_work = work;
        Ok(())
    }

    /// The target of an edge over `p` that was not made by an existential: the existential's
    /// filler carries the range of `p` (see `create_concept`), but an edge composed from a role
    /// chain or transitivity has a filler that is some other concept, so the target becomes that
    /// concept conjoined with the range (TASK-169; el-708).
    fn with_range(&mut self, p: RoleExpr, succ: ConceptId) -> ConceptId {
        let Some(range) = self.restrictions.range(p) else {
            return succ;
        };
        // Nominals get the range directly (see `add_successor`).
        let succ_term = self.concepts.term(succ);
        if matches!(self.terms.get(succ_term), Term::Nominal(_))
            || self.concepts.has_super_class(succ, self.known(range))
        {
            return succ;
        }
        let ranged = self.terms.and([range, succ_term]);
        self.create_concept(ranged)
            .expect("a conjunction of EL concepts is EL")
    }

    /// Push onto `edges` those that the new edge `pred -p-> succ` gives by composition
    /// with the edges into `pred` and out of `succ`, each with the two edges it is composed of.
    ///
    /// Edges that exist already are left out: in a transitive chain nearly all do (n^3 candidates
    /// for n^2 edges), so they are dropped here, a set at a time where the sets are bitsets. Not
    /// so for a role with a range, whose composed edges end elsewhere ([`Classifier::with_range`]).
    /// Nor in a traced run: trying an edge again can grow the hash set it is in, which changes
    /// the set's order and so which justification an explanation finds.
    fn composed_edges(
        &self,
        pred: ConceptId,
        p: RoleExpr,
        succ: ConceptId,
        edges: &mut Vec<Composed>,
    ) {
        let concepts = &self.concepts;
        let keep_all = |r| self.trace.is_some() || self.restrictions.range(r).is_some();
        for before in concepts.predecessor_roles(pred) {
            for sup in self.chains.super_roles(before, p) {
                let push = |pp| edges.push(((pp, sup, succ), (pp, before, pred), (pred, p, succ)));
                if keep_all(sup) {
                    concepts.predecessors(pred, before).for_each(push);
                } else {
                    concepts.predecessors_without_edge(pred, before, sup, succ, push);
                }
            }
        }
        for after in concepts.successor_roles(succ) {
            for sup in self.chains.super_roles(p, after) {
                let push = |ss| edges.push(((pred, sup, ss), (pred, p, succ), (succ, after, ss)));
                if keep_all(sup) {
                    concepts.successors(succ, after).for_each(push);
                } else {
                    concepts.successors_without_edge(succ, after, pred, sup, push);
                }
            }
        }
    }

    // ---- Helpers ----

    /// The concept for a term that has been created.
    fn known(&self, t: TermId) -> ConceptId {
        self.concepts
            .find(t)
            .expect("every sub-term of a concept has a concept")
    }

    fn all_predecessors(&self, c: ConceptId) -> Vec<(ConceptId, RoleExpr)> {
        self.concepts
            .predecessor_roles(c)
            .flat_map(|p| self.concepts.predecessors(c, p).map(move |pred| (pred, p)))
            .collect()
    }

    /// The axioms behind `sub SubClassOf whole` for an intersection `whole` that `sub` has every
    /// conjunct of.
    fn conjuncts_why(&self, sub: ConceptId, whole: ConceptId) -> DepSet {
        let Some(t) = &self.trace else {
            return DepSet::empty();
        };
        let Shape::And { start, len } = self.concepts.shape(whole) else {
            return DepSet::empty();
        };
        (start..start + len).fold(DepSet::empty(), |why, i| {
            why.union(&t.pair(sub, self.concepts.conjunct(i)))
        })
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;
    use crate::kb::load::load;
    use crate::reasoner::{Classification, OWL_THING};
    use crate::test_support::parse_ofn;

    /// Saturate an ontology given in functional syntax and read the result
    /// as the gold standard would report it (classes and subsumption only).
    fn classify(body: &str) -> Result<Classification, NotEl> {
        let ontology = parse_ofn(body);
        let mut kb = load(&ontology).kb;
        let roles = kb.prepare_roles();
        let classes: Vec<_> = kb.classes().map(|(c, iri)| (c, iri.to_string())).collect();
        let sat = saturate(
            &mut kb.terms,
            &kb.tbox,
            &roles,
            classes.iter().map(|(c, _)| *c),
            &Control::default(),
        )
        .map_err(|e| match e {
            ElError::NotEl(not_el) => not_el,
            ElError::Interrupted(why) => panic!("nothing interrupts this run: {why}"),
        })?;
        let mut concept = |c: ClassId| {
            let t = kb.terms.class(c);
            sat.concepts.find(t).unwrap()
        };
        let mut out = Classification {
            consistent: true,
            ..Classification::default()
        };
        for (a, a_iri) in &classes {
            let ca = concept(*a);
            if sat.is_unsatisfiable(ca) {
                out.unsat.insert(a_iri.clone());
                continue;
            }
            out.subs.insert((a_iri.clone(), OWL_THING.to_string()));
            for (b, b_iri) in &classes {
                if a != b && sat.concepts.has_super_class(ca, concept(*b)) {
                    out.subs.insert((a_iri.clone(), b_iri.clone()));
                }
            }
        }
        Ok(out)
    }

    fn supers(body: &str, class: &str) -> BTreeSet<String> {
        let c = classify(body).unwrap();
        let name = format!("http://example.org/t#{class}");
        c.subs
            .iter()
            .filter(|(s, t)| *s == name && t != OWL_THING)
            .map(|(_, t)| t.rsplit('#').next().unwrap().to_string())
            .collect()
    }

    fn names(xs: &[&str]) -> BTreeSet<String> {
        xs.iter().map(|s| s.to_string()).collect()
    }

    fn unsat(body: &str) -> BTreeSet<String> {
        let c = classify(body).unwrap();
        c.unsat
            .iter()
            .map(|t| t.rsplit('#').next().unwrap().to_string())
            .collect()
    }

    #[test]
    fn matches_the_gold_standard_samples() {
        for (ofn_text, tsv) in [
            (
                include_str!("../../gold-standard/samples/small.ofn"),
                include_str!("../../gold-standard/samples/small.tsv"),
            ),
            (
                include_str!("../../gold-standard/samples/unsat.ofn"),
                include_str!("../../gold-standard/samples/unsat.tsv"),
            ),
        ] {
            // classify() adds its own prefix and ontology header.
            let body: String = ofn_text
                .lines()
                .filter(|l| !l.starts_with("Prefix(") && !l.starts_with("Ontology(") && *l != ")")
                .collect::<Vec<_>>()
                .join("\n");
            let expected = Classification::from_tsv(tsv).unwrap();
            let got = classify(&body).unwrap();
            // The samples use other namespaces; compare by local name.
            let local = |c: &Classification| {
                let l = |s: &String| s.rsplit(['#', '/']).next().unwrap().to_string();
                (
                    c.unsat.iter().map(l).collect::<BTreeSet<_>>(),
                    c.subs
                        .iter()
                        .map(|(a, b)| (l(a), l(b)))
                        .collect::<BTreeSet<_>>(),
                )
            };
            assert_eq!(local(&got), local(&expected));
        }
    }

    #[test]
    fn subclass_chain_and_equivalence() {
        let body = "SubClassOf(:A :B) SubClassOf(:B :C) EquivalentClasses(:C :D)";
        assert_eq!(supers(body, "A"), names(&["B", "C", "D"]));
        assert_eq!(supers(body, "D"), names(&["C"]));
        assert_eq!(supers(body, "C"), names(&["D"]));
    }

    /// A chain of n classes once cost n^3 (1000 classes took 19 s in a debug
    /// build); it is now quadratic only in the size of the result. The bound
    /// is far above the run time (about 1 s) and below what n^3 would take.
    #[test]
    fn a_long_subclass_chain_saturates_quickly() {
        let n = 1500;
        let body: String = (1..n)
            .map(|i| format!("SubClassOf(:C{} :C{i}) ", i - 1))
            .collect();
        let ontology = parse_ofn(&body);
        let mut kb = load(&ontology).kb;
        let roles = kb.prepare_roles();
        let classes: Vec<_> = kb.classes().map(|(c, _)| c).collect();
        let start = std::time::Instant::now();
        let sat = saturate(
            &mut kb.terms,
            &kb.tbox,
            &roles,
            classes.iter().copied(),
            &Control::default(),
        )
        .unwrap();
        assert!(start.elapsed().as_secs() < 20, "took {:?}", start.elapsed());
        let named: Vec<_> = kb.classes().map(|(c, iri)| (c, iri.to_string())).collect();
        let [first, last] = [0, n - 1].map(|i| {
            let (class, _) = named
                .iter()
                .find(|(_, iri)| iri.ends_with(&format!("#C{i}")))
                .unwrap();
            sat.concepts.find(kb.terms.class(*class)).unwrap()
        });
        assert!(sat.concepts.has_super_class(first, last));
        assert!(!sat.concepts.has_super_class(last, first));
        // Itself, Top and every class after it.
        assert_eq!(sat.concepts.super_classes(first).count(), n + 1);
    }

    #[test]
    fn conjunction_in_both_directions() {
        let body = "SubClassOf(:A :B) SubClassOf(:A :C) \
                    SubClassOf(ObjectIntersectionOf(:B :C) :D) SubClassOf(:E :B)";
        assert_eq!(supers(body, "A"), names(&["B", "C", "D"]));
        assert_eq!(supers(body, "E"), names(&["B"]));
        let body = "SubClassOf(:A ObjectIntersectionOf(:B :C))";
        assert_eq!(supers(body, "A"), names(&["B", "C"]));
    }

    #[test]
    fn existentials_are_inherited_and_matched() {
        // A has an r-successor in B, which is a Y, so A is an X.
        let body = "SubClassOf(:A ObjectSomeValuesFrom(:r :B)) SubClassOf(:B :Y) \
                    EquivalentClasses(:X ObjectSomeValuesFrom(:r :Y))";
        assert_eq!(supers(body, "A"), names(&["X"]));
        assert_eq!(supers(body, "B"), names(&["Y"]));
    }

    #[test]
    fn existentials_follow_the_role_hierarchy() {
        let body = "SubObjectPropertyOf(:s :r) SubClassOf(:A ObjectSomeValuesFrom(:s :B)) \
                    EquivalentClasses(:X ObjectSomeValuesFrom(:r :B)) \
                    EquivalentClasses(:Z ObjectSomeValuesFrom(:s :B))";
        assert_eq!(supers(body, "A"), names(&["X", "Z"]));
        assert_eq!(supers(body, "Z"), names(&["X"]));
        assert!(supers(body, "X").is_empty());
    }

    #[test]
    fn domain_and_range_apply() {
        let body = "ObjectPropertyDomain(:r :D) ObjectPropertyRange(:r :R) \
                    SubClassOf(:A ObjectSomeValuesFrom(:r :B)) \
                    EquivalentClasses(:X ObjectSomeValuesFrom(:r :R))";
        // The domain makes A a D, and the range makes its filler an R.
        assert_eq!(supers(body, "A"), names(&["D", "X"]));
    }

    #[test]
    fn existential_over_a_filler_rewritten_by_a_range() {
        // The range of q rewrites the filler some(q, C) into some(q, B and C); A still gets
        // the existential over it that the axiom names (this once panicked).
        let body = "ObjectPropertyRange(:q :B) \
                    SubClassOf(:A ObjectSomeValuesFrom(:p ObjectSomeValuesFrom(:q :C))) \
                    SubClassOf(ObjectSomeValuesFrom(:p ObjectSomeValuesFrom(:q \
                        ObjectIntersectionOf(:B :C))) :D)";
        assert_eq!(supers(body, "A"), names(&["D"]));
    }

    #[test]
    fn bottom_flows_back_along_edges() {
        let body = "DisjointClasses(:B :C) SubClassOf(:D :B) SubClassOf(:D :C) \
                    SubClassOf(:A ObjectSomeValuesFrom(:r :D)) SubClassOf(:E :A) \
                    SubClassOf(:F ObjectSomeValuesFrom(:r :B))";
        assert_eq!(unsat(body), names(&["A", "D", "E"]));
        assert!(supers(body, "F").is_empty());
    }

    #[test]
    fn reflexive_role_puts_its_range_on_top() {
        let body = "ReflexiveObjectProperty(:r) ObjectPropertyRange(:r :R) SubClassOf(:A :B)";
        assert_eq!(supers(body, "A"), names(&["B", "R"]));
    }

    #[test]
    fn reflexive_role_gives_every_concept_a_self_edge() {
        // Every A relates to itself by r, so is in the domain, and has an r-successor in A.
        let body = "ReflexiveObjectProperty(:r) ObjectPropertyDomain(:r :D) \
                    EquivalentClasses(:X ObjectSomeValuesFrom(:r :A)) SubClassOf(:A :B)";
        assert_eq!(supers(body, "A"), names(&["B", "D", "X"]));
        // The other classes have it too, but over themselves.
        assert_eq!(supers(body, "B"), names(&["D"]));
    }

    #[test]
    fn super_roles_and_chains_of_reflexive_roles_are_reflexive() {
        // s is above the reflexive r, and t above r o r: both have the range R and, over
        // themselves, the existentials.
        let body = "ReflexiveObjectProperty(:r) SubObjectPropertyOf(:r :s) \
                    SubObjectPropertyOf(ObjectPropertyChain(:r :r) :t) \
                    ObjectPropertyRange(:s :R) ObjectPropertyDomain(:t :D) \
                    EquivalentClasses(:X ObjectSomeValuesFrom(:t :A)) SubClassOf(:A :B)";
        assert_eq!(supers(body, "A"), names(&["B", "D", "R", "X"]));
        // But a chain with an ordinary role is not reflexive.
        let body =
            "ReflexiveObjectProperty(:r) SubObjectPropertyOf(ObjectPropertyChain(:r :q) :t) \
                    ObjectPropertyDomain(:t :D) SubClassOf(:A :B)";
        assert_eq!(supers(body, "A"), names(&["B"]));
    }

    #[test]
    fn domain_and_range_of_a_super_role_apply() {
        // Pellet's EL classifier only looks at the domain and range of the role itself.
        let body =
            "SubObjectPropertyOf(:r :s) ObjectPropertyDomain(:s :D) ObjectPropertyRange(:s :R) \
                    SubClassOf(:A ObjectSomeValuesFrom(:r :B)) \
                    SubClassOf(ObjectSomeValuesFrom(:r ObjectIntersectionOf(:B :R)) :E)";
        assert_eq!(supers(body, "A"), names(&["D", "E"]));
    }

    #[test]
    fn transitive_role_composes_edges() {
        // A -r-> B -r-> C and r transitive: A has an r-successor in C.
        let body = "TransitiveObjectProperty(:r) \
                    SubClassOf(:A ObjectSomeValuesFrom(:r :B)) \
                    SubClassOf(:B ObjectSomeValuesFrom(:r :C)) \
                    EquivalentClasses(:X ObjectSomeValuesFrom(:r :C))";
        assert_eq!(supers(body, "A"), names(&["X"]));
        assert_eq!(supers(body, "B"), names(&["X"]));
        assert!(supers(body, "C").is_empty());
        // Without transitivity only B has an r-successor in C.
        let body = body.replace("TransitiveObjectProperty(:r)", "");
        assert!(supers(&body, "A").is_empty());
        assert_eq!(supers(&body, "B"), names(&["X"]));
    }

    #[test]
    fn a_role_chain_of_a_role_with_itself_is_transitivity() {
        // W3C chain2trans1: `r o r <= r` is stated as a chain, not as TransitiveObjectProperty.
        let body = "SubObjectPropertyOf(ObjectPropertyChain(:r :r) :r) \
                    SubClassOf(:A ObjectSomeValuesFrom(:r :B)) \
                    SubClassOf(:B ObjectSomeValuesFrom(:r :C)) \
                    EquivalentClasses(:X ObjectSomeValuesFrom(:r :C))";
        assert_eq!(supers(body, "A"), names(&["X"]));
    }

    #[test]
    fn role_chain_composes_edges() {
        let body = "SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t) \
                    SubClassOf(:A ObjectSomeValuesFrom(:r :B)) \
                    SubClassOf(:B ObjectSomeValuesFrom(:s :C)) \
                    EquivalentClasses(:X ObjectSomeValuesFrom(:t :C))";
        assert_eq!(supers(body, "A"), names(&["X"]));
        assert!(supers(body, "B").is_empty());
    }

    #[test]
    fn long_chain_and_sub_roles_of_the_chain_roles() {
        // r2 <= r, so r2 o s o u <= t applies through the anonymous roles.
        let body = "SubObjectPropertyOf(:r2 :r) \
                    SubObjectPropertyOf(ObjectPropertyChain(:r :s :u) :t) \
                    SubClassOf(:A ObjectSomeValuesFrom(:r2 ObjectIntersectionOf(:B ObjectSomeValuesFrom(:s ObjectSomeValuesFrom(:u :D))))) \
                    EquivalentClasses(:X ObjectSomeValuesFrom(:t :D))";
        assert_eq!(supers(body, "A"), names(&["X"]));
    }

    #[test]
    fn composed_edge_gives_the_domain_of_its_role() {
        // The composed edge A -t-> C gives A the domain Z, which clashes with Y.
        let body = "SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t) \
                    ObjectPropertyDomain(:t :Z) DisjointClasses(:Z :Y) \
                    SubClassOf(:A ObjectSomeValuesFrom(:r :B)) \
                    SubClassOf(:B ObjectSomeValuesFrom(:s :C)) \
                    SubClassOf(:A :Y) SubClassOf(:B :Y)";
        assert_eq!(unsat(body), names(&["A"]));
    }

    #[test]
    fn non_el_expressions_are_refused() {
        let err = classify("SubClassOf(:A ObjectUnionOf(:B :C))").unwrap_err();
        assert!(err.0.contains("not an EL expression"), "{err:?}");
        let err = classify("SubClassOf(:A ObjectSomeValuesFrom(ObjectInverseOf(:r) :B))");
        assert!(err.unwrap_err().0.contains("inverse"));
    }
}

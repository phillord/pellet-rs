//! Unstable, not part of the public API: it may change in any release (see the crate docs).
//!
//! Knowledge base, ABox and RBox (Pellet `org.mindswap.pellet`).
//!
//! The knowledge base owns the term arena, the interned names and the
//! asserted axioms. Names are interned into the `u32` ids of [`crate::terms`],
//! so everything downstream is independent of the IRI representation `A`.
//! [`load`] fills it from a horned-owl ontology.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::hash::Hash;
use std::sync::Arc;

use horned_owl::model::{ComponentKind, ForIRI, Individual, IRI};

use crate::datatypes::DatatypeReasoner;
use crate::expressivity::{self, Expressivity};
use crate::kb::load::LoadWarning;
use crate::options::{Control, Options};
use crate::rules::Rules;
use crate::tableau::cache::{self, ConceptCache, Safety};
use crate::tableau::depset::DepSet;
use crate::tableau::graph::Graph;
use crate::tableau::session::{self, Caches, Individuals, Test};
use crate::taxonomy::Bool;
use crate::tbox::tu::Range;
use crate::tbox::unfolder::Unfolder;
use crate::tbox::{Axiom, Axioms};
use crate::terms::{ClassId, IndividualId, Literal, RoleExpr, RoleId, TermId, Terms};
use crate::Error;
use abox::{AboxStamp, Assertion, Assertions};
use rbox::{RoleAxiom, RoleAxioms, RoleBox};

pub mod abox;
mod chain_implied;
mod inverses;
pub mod lazy;
pub mod load;
mod model;
mod partition;
pub mod rbox;
mod role_box;
pub mod stats;
pub mod trace;

/// Which component of the loaded ontology each axiom of the knowledge base came from (the
/// source of the ids a tracing run names, see [`Options::tracing`]). The component is its
/// position in [`load::source_order`]; an entry per axiom of the lists of the same name, so
/// one component that loads as several axioms (`EquivalentObjectProperties`, a chain, a
/// disjoint list) appears several times. An axiom added by hand has no entry and is
/// untraced.
#[derive(Clone, Debug, Default)]
pub struct Origins {
    pub tbox: Vec<u32>,
    pub rbox: Vec<u32>,
    pub abox: Vec<u32>,
    pub rules: Vec<u32>,
    /// The first component to mention each individual: a rule instance for it needs the
    /// individual to exist.
    pub individuals: Vec<u32>,
}

impl Origins {
    /// The set naming the component axiom `index` of `list` came from, or the untraced marker.
    pub(crate) fn why(list: &[u32], index: usize) -> DepSet {
        DepSet::axiom(list.get(index).copied().unwrap_or(DepSet::UNTRACED))
    }

    /// `list`'s sets, one per axiom of the first `count`.
    pub(crate) fn whys(list: &[u32], count: usize) -> Vec<DepSet> {
        (0..count).map(|i| Self::why(list, i)).collect()
    }
}

pub const TOP_OBJECT_PROPERTY: &str = "http://www.w3.org/2002/07/owl#topObjectProperty";
pub const BOTTOM_OBJECT_PROPERTY: &str = "http://www.w3.org/2002/07/owl#bottomObjectProperty";
pub const TOP_DATA_PROPERTY: &str = "http://www.w3.org/2002/07/owl#topDataProperty";
pub const BOTTOM_DATA_PROPERTY: &str = "http://www.w3.org/2002/07/owl#bottomDataProperty";

/// Hands out dense `u32` ids to keys, in first-seen order.
#[derive(Debug)]
struct Interner<K> {
    keys: Vec<K>,
    index: HashMap<K, u32>,
}

impl<K> Default for Interner<K> {
    fn default() -> Self {
        Interner {
            keys: Vec::new(),
            index: HashMap::new(),
        }
    }
}

impl<K: Clone + Eq + Hash> Interner<K> {
    fn intern(&mut self, key: &K) -> u32 {
        if let Some(&id) = self.index.get(key) {
            return id;
        }
        let id = u32::try_from(self.keys.len()).expect("more than u32::MAX names");
        self.keys.push(key.clone());
        self.index.insert(key.clone(), id);
        id
    }
}

/// Knowledge base, generic over the IRI representation of the source ontology.
#[derive(Debug)]
pub struct KnowledgeBase<A: ForIRI> {
    pub terms: Terms,
    pub tbox: Axioms,
    pub rbox: RoleAxioms,
    pub abox: Assertions,
    /// The DL-safe SWRL rules.
    pub rules: Rules,
    /// Whether a class expression (not an assertion) mentions an individual,
    /// as `ObjectOneOf` or `ObjectHasValue` do. Neither is EL.
    pub has_nominal_expressions: bool,
    /// The ontology has a `SubAnnotationPropertyOf`. Pellet adds it to the role hierarchy, which
    /// shows only in the expressivity (`H`); the reasoning ignores it.
    pub has_annotation_hierarchy: bool,
    /// The roles that stand for data properties (loaded as roles over unconstrained literals).
    /// Only the expressivity checker tells them from object roles.
    pub data_roles: BTreeSet<RoleId>,
    /// The roles declared as data properties. Unlike [`Self::data_roles`] a declaration alone
    /// leaves the expressivity unchanged (see `kb::load`); it only types the role for the
    /// property taxonomy.
    pub declared_data_roles: BTreeSet<RoleId>,
    /// The datatypes of the ontology: the ones the reasoner knows and the ids the data range
    /// terms use. Data ranges other than `rdfs:Literal` are decided by it (TASK-70).
    pub datatypes: DatatypeReasoner,
    /// Whether the ontology says anything about the values of a data property: a data
    /// restriction (also over `rdfs:Literal`) or a data assertion. Without that, data properties
    /// only have a hierarchy, domains and ranges, which no class or individual depends on, so
    /// the EL classifier can ignore them (Pellet sends any data property to the tableau, which
    /// gives the same answers more slowly).
    pub has_data_restrictions: bool,
    /// Whether `owl:topObjectProperty` is used other than as a super-property: in a class
    /// expression, a domain, a range, a characteristic or as a sub-property. Its edges are
    /// implicit (every node is a top-neighbour of every other), which the concept caches do not
    /// cover, so they are off then. Only as a super-property it never matters.
    pub top_in_use: bool,
    /// Where each axiom came from, for a tracing run.
    pub origins: Origins,
    /// The options of the run, with its clock and counters. [`Options::caching`] says whether
    /// satisfiability and subsumption tests use the concept caches and pseudo-models (Pellet
    /// `USE_CACHING` and `USE_ADVANCED_CACHING`). They change no satisfiability answer, only
    /// how fast it comes, and (as in Pellet) what [`Self::is_subclass_of`] says about a
    /// subsumption when the cached models decide it. On by default; off when the ontology has
    /// nominals, which the caches do not cover.
    pub(crate) control: Control,
    /// How many terms the loaded ontology has; those after them come from queries. `None` for a
    /// knowledge base put together by hand, whose terms all count as its own.
    pub(crate) loaded_terms: Option<usize>,
    /// The literals that only the loader's listing of the values of finite ranges (for a
    /// `HasKey`) made: the ontology does not mention them.
    pub(crate) made_literals: HashSet<Literal>,
    classes: Interner<IRI<A>>,
    roles: Interner<IRI<A>>,
    individuals: Interner<Individual<A>>,
    pub(crate) prepared: Option<Prepared>,
    /// How many axioms that can be lazy rules make them so (see
    /// [`KnowledgeBase::LAZY_DOMAINS_MIN`]).
    pub lazy_domains_min: usize,
    /// Whether the domains and ranges of chain-implied edges are added as general axioms. Off
    /// (environment variable `PELLET_NO_CHAIN_IMPLIED`) the answers can be incomplete: it is for
    /// measuring what the axioms cost (TASK-237).
    pub chain_implied: bool,
    /// Whether the tableau leaves out the inverse axioms no constraint observes (see the
    /// `inverses` module), which changes no answer. Off with the environment variable
    /// `PELLET_KEEP_INVERSES` (for comparing the two), and once a query observes one.
    pub drop_inverses: bool,
    /// Whether the chain-implied axioms for chains that no edges can walk are left out (see the
    /// `chain_implied` module), which changes no answer. Off once a query needs one.
    narrow_chain_implied: bool,
}

/// What the tableau needs besides the terms, built from the axioms once per KB state.
#[derive(Debug)]
pub(crate) struct Prepared {
    /// Number of TBox and role axioms this was built from.
    stamp: [usize; 5],
    /// [`KnowledgeBase::blocking_flags`] when built.
    blocking_flags: (bool, bool),
    pub(crate) unfolder: Unfolder,
    pub(crate) roles: RoleBox,
    pub(crate) ranges: Vec<Range>,
    /// Classes of individuals absorbed from general axioms with a nominal on the left.
    pub(crate) absorbed: Vec<(IndividualId, TermId)>,
    /// The axioms behind each of `absorbed` (empty sets unless tracing).
    absorbed_why: Vec<DepSet>,
    /// What each test hands on to the next: how many terms are closed under transitivity for
    /// `roles`, and the failure counts of the disjunctions.
    carried: session::Carried,
    /// What the tests have found out about concepts (Pellet `ABox.cache`), lost with the rest of
    /// this when an axiom is added.
    cache: ConceptCache,
    /// Expressivity of the KB, computed when a test first needs it.
    expressivity: Option<Expressivity>,
    /// The roles the left out inverse axioms would add pairs to, empty if none is left out.
    pub(crate) grown: BTreeSet<RoleId>,
    /// [`chain_implied::Implied::dormant`].
    dormant: BTreeSet<RoleId>,
    /// The ABox that `grown` and `dormant` were found for: more assertions can change them.
    built_for: AboxStamp,
    /// A model of the ABox, once asked for (see [`model::AboxModel`]).
    abox_model: Option<(AboxStamp, Option<Arc<model::AboxModel>>)>,
    /// What [`KnowledgeBase::unlinked_abox`] found.
    unlinked: Option<Arc<UnlinkedAbox>>,
    /// The clash of a test of the ABox that found it inconsistent. Assertions added later
    /// cannot undo that (new TBox or role axioms make a new preparation).
    inconsistency: Option<DepSet>,
}

/// An ABox whose individuals are unrelated, and whether it is consistent.
#[derive(Debug)]
struct UnlinkedAbox {
    /// Number of assertions this was built from. A new individual with none asserted changes
    /// nothing here.
    assertions: usize,
    /// The classes asserted of each individual that has some.
    classes: BTreeMap<u32, Vec<TermId>>,
    /// Whether `Top` and each individual's classes are satisfiable.
    consistent: bool,
}

impl<A: ForIRI> Default for KnowledgeBase<A> {
    fn default() -> Self {
        Self::new()
    }
}

impl<A: ForIRI> KnowledgeBase<A> {
    pub fn new() -> Self {
        Self {
            terms: Terms::new(),
            tbox: Axioms::default(),
            rbox: RoleAxioms::default(),
            abox: Assertions::default(),
            rules: Rules::default(),
            has_nominal_expressions: false,
            has_annotation_hierarchy: false,
            data_roles: BTreeSet::new(),
            declared_data_roles: BTreeSet::new(),
            datatypes: DatatypeReasoner::new(),
            has_data_restrictions: false,
            top_in_use: false,
            origins: Origins::default(),
            control: Control::default(),
            loaded_terms: None,
            made_literals: HashSet::new(),
            classes: Interner::default(),
            roles: Interner::default(),
            individuals: Interner::default(),
            prepared: None,
            lazy_domains_min: Self::LAZY_DOMAINS_MIN,
            chain_implied: std::env::var_os("PELLET_NO_CHAIN_IMPLIED").is_none(),
            drop_inverses: std::env::var_os("PELLET_KEEP_INVERSES").is_none(),
            narrow_chain_implied: true,
        }
    }

    /// From how many absorbed domains and unfolded disjunctions with `or(all(r, not X), Y)`
    /// (with `X` a named class) on, they wait for `X` as lazy rules ([`lazy::LazyRules`]) instead
    /// of being disjunctions on every node (TASK-188, TASK-276). Fewer are cheap, and the
    /// disjunction prunes a search earlier: a random unsatisfiable ontology of 11 axioms took 5
    /// million backtracks instead of none.
    /// [`Self::lazy_domains_min`] overrides it (the random cross-checks of the lazy domains
    /// run with 1).
    pub const LAZY_DOMAINS_MIN: usize = 100;

    /// Use `options` from now on, and start the clock of [`Options::timeout`].
    pub fn set_options(&mut self, options: Options) {
        // What was prepared (and the concepts cached) may not suit the new options.
        self.prepared = None;
        self.control = Control::new(options);
    }

    /// Start the clock of [`Options::timeout`] and zero the counters for a new query, keeping
    /// what is prepared (unlike [`Self::set_options`]).
    pub fn restart_clock(&self) {
        self.control.start();
    }

    /// The size of the ABox as it stands.
    pub(crate) fn abox_stamp(&self) -> AboxStamp {
        AboxStamp {
            individuals: self.individual_count(),
            assertions: self.abox.len(),
        }
    }

    /// How many axioms of each list there are: tbox, rbox, abox, usable rules.
    pub(crate) fn axiom_counts(&self) -> [usize; 4] {
        [
            self.tbox.len(),
            self.rbox.len(),
            self.abox.len(),
            self.rules.usable().len(),
        ]
    }

    /// Note that the axioms added since `before` came from the ontology component `source`.
    pub(crate) fn record_origins(&mut self, before: [usize; 4], source: u32) {
        let now = self.axiom_counts();
        let lists = [
            &mut self.origins.tbox,
            &mut self.origins.rbox,
            &mut self.origins.abox,
            &mut self.origins.rules,
        ];
        for ((list, was), now) in lists.into_iter().zip(before).zip(now) {
            list.resize(was, DepSet::UNTRACED);
            list.resize(now, source);
        }
        let individuals = self.individual_count();
        self.origins.individuals.resize(individuals, source);
    }

    /// Whether this run names the axioms behind what it concludes ([`Options::tracing`]).
    pub fn tracing(&self) -> bool {
        self.control.options().tracing
    }

    /// The options, clock and progress counters of the run.
    pub fn control(&self) -> &Control {
        &self.control
    }

    /// The terms of the named classes, in the order of [`classes`](Self::classes).
    pub fn class_terms(&mut self) -> Vec<TermId> {
        let ids: Vec<_> = self.classes().map(|(c, _)| c).collect();
        ids.into_iter().map(|c| self.terms.class(c)).collect()
    }

    /// Id of the named class `iri`, registering it if new. `owl:Thing` and
    /// `owl:Nothing` are not classes here; the loader maps them to `Top` and
    /// `Bottom`.
    pub fn class(&mut self, iri: &IRI<A>) -> ClassId {
        ClassId(self.classes.intern(iri))
    }

    pub fn role(&mut self, iri: &IRI<A>) -> RoleId {
        RoleId(self.roles.intern(iri))
    }

    pub fn individual(&mut self, i: &Individual<A>) -> IndividualId {
        IndividualId(self.individuals.intern(i))
    }

    /// Named classes in registration order.
    pub fn classes(&self) -> impl Iterator<Item = (ClassId, &IRI<A>)> {
        (0..).map(ClassId).zip(&self.classes.keys)
    }

    pub fn class_iri(&self, c: ClassId) -> &IRI<A> {
        &self.classes.keys[c.0 as usize]
    }

    /// Named roles in registration order.
    pub fn roles(&self) -> impl Iterator<Item = (RoleId, &IRI<A>)> {
        (0..).map(RoleId).zip(&self.roles.keys)
    }

    /// Is `r` a data property: declared as one, or used as one by an axiom?
    pub fn is_data_role(&self, r: RoleId) -> bool {
        self.data_roles.contains(&r) || self.declared_data_roles.contains(&r)
    }

    /// The data properties: those an axiom uses as one and those only declared.
    pub fn all_data_roles(&self) -> BTreeSet<RoleId> {
        self.data_roles
            .union(&self.declared_data_roles)
            .copied()
            .collect()
    }

    /// The named role with this IRI, if the ontology mentions it.
    pub fn role_named(&self, iri: &str) -> Option<RoleId> {
        self.roles()
            .find(|(_, i)| i.as_ref() == iri)
            .map(|(r, _)| r)
    }

    pub fn role_count(&self) -> usize {
        self.roles.keys.len()
    }

    /// Role closure over the asserted role axioms (Pellet `rbox.prepare()`),
    /// plus what Pellet's `RBox` says of the built-in object properties
    /// (see [`Self::built_in_role_axioms`]).
    pub fn prepare_roles(&self) -> RoleBox {
        self.prepare_role_box(&self.built_in_role_axioms())
    }

    /// [`Self::prepare_roles`] that answers the `why_*` queries, each role axiom named by its
    /// ontology component (see [`Origins`]); built-in axioms are named by nothing.
    pub fn prepare_roles_traced(&self) -> RoleBox {
        let axioms = self.built_in_role_axioms();
        let mut why = Origins::whys(&self.origins.rbox, self.rbox.len());
        why.resize(axioms.len(), DepSet::empty());
        self.prepare_roles().with_tracing(&axioms, why)
    }

    /// The asserted role axioms with those Pellet's `RBox` gives the built-in
    /// roles when they occur: `owl:topObjectProperty` is reflexive and above
    /// every role; `owl:bottomObjectProperty` is below every role and has
    /// range `Nothing`, so it has no edges. (Pellet also makes the top role
    /// transitive, but its EL classifier ignores that unless the ontology has
    /// complex roles of its own, and the EL classifier declines the top role
    /// in restrictions, where it would matter.)
    fn built_in_role_axioms(&self) -> RoleAxioms {
        let mut axioms = self.rbox.clone();
        let top = self.role_named(TOP_OBJECT_PROPERTY).map(RoleExpr::Named);
        let bottom = self.role_named(BOTTOM_OBJECT_PROPERTY).map(RoleExpr::Named);
        for (r, _) in self.roles() {
            let r = RoleExpr::Named(r);
            if let Some(top) = top.filter(|&t| t != r) {
                axioms.add(RoleAxiom::SubRole { sub: r, sup: top });
            }
            if let Some(bottom) = bottom.filter(|&b| b != r) {
                axioms.add(RoleAxiom::SubRole {
                    sub: bottom,
                    sup: r,
                });
            }
        }
        // `owl:bottomDataProperty` is below every data property and relates nothing.
        if let Some(bottom) = self.role_named(BOTTOM_DATA_PROPERTY) {
            for r in &self.all_data_roles() {
                if *r != bottom {
                    axioms.add(RoleAxiom::SubRole {
                        sub: RoleExpr::Named(bottom),
                        sup: RoleExpr::Named(*r),
                    });
                }
            }
            let class = self.terms.bottom();
            axioms.add(RoleAxiom::Range {
                role: RoleExpr::Named(bottom),
                class,
            });
        }
        if let Some(top) = top {
            axioms.add(RoleAxiom::Reflexive(top));
        }
        if let Some(role) = bottom {
            let class = self.terms.bottom();
            axioms.add(RoleAxiom::Range { role, class });
        }
        self.without_forced_simple_chains(axioms)
    }

    /// `axioms` with the transitivity and chain axioms of a role Pellet forces to be simple
    /// replaced by [`RoleAxiom::Ignored`], so the ids of the others hold
    /// (`PelletVisitor.verify`, `RBox.ignoreTransitivity`, which warns "Ignoring transitivity
    /// and/or complex subproperty axioms"): see [`Self::forced_simple_roles`].
    fn without_forced_simple_chains(&self, axioms: RoleAxioms) -> RoleAxioms {
        let is_chain =
            |a: &RoleAxiom| matches!(a, RoleAxiom::Transitive(_) | RoleAxiom::SubRoleChain { .. });
        if !axioms.iter().any(is_chain) {
            return axioms;
        }
        let forced = self.forced_simple_roles(&axioms);
        let mut kept = RoleAxioms::default();
        for a in axioms.iter() {
            let dropped = match a {
                RoleAxiom::Transitive(r) => forced.contains(&r.role()),
                RoleAxiom::SubRoleChain { sup, .. } => forced.contains(&sup.role()),
                _ => false,
            };
            kept.add(if dropped {
                RoleAxiom::Ignored
            } else {
                a.clone()
            });
        }
        kept
    }

    /// The object roles Pellet forces to be simple: those of number restrictions and
    /// `ObjectHasSelf` and of functional, inverse-functional, irreflexive, asymmetric and disjoint
    /// axioms (`PelletVisitor.addSimpleProperty`), and every sub-role of one
    /// (`RBox.prepare`, second pass). `axioms` gives the sub-role hierarchy. As in Pellet, only
    /// the restrictions of the ontology count, not those of a query.
    pub fn forced_simple_roles(&self, axioms: &RoleAxioms) -> BTreeSet<RoleId> {
        let loaded = self.loaded_terms.unwrap_or(self.terms.len());
        let mut forced: BTreeSet<RoleId> = self.terms.restricted_roles(loaded).collect();
        for axiom in axioms.iter() {
            match axiom {
                RoleAxiom::Functional(r) | RoleAxiom::Irreflexive(r) | RoleAxiom::Asymmetric(r) => {
                    forced.insert(r.role());
                }
                RoleAxiom::Disjoint(r, s) => forced.extend([r.role(), s.role()]),
                _ => {}
            }
        }
        forced.retain(|r| !self.data_roles.contains(r));
        let roles = RoleBox::prepare(axioms, self.role_count());
        let subs: Vec<RoleId> = forced
            .iter()
            .flat_map(|&r| roles.sub_roles(RoleExpr::Named(r)).iter().map(|s| s.role()))
            .collect();
        forced.extend(subs);
        forced
    }

    /// Whether some restriction is over an inverse role, and whether there is a number
    /// restriction: with both (double blocking) there are no lazy domains.
    fn blocking_flags(&self) -> (bool, bool) {
        (
            self.terms.has_inverse_roles(),
            self.terms.number_restrictions().0,
        )
    }

    /// The unfolding TBox and role box for the axioms as they stand, built once and reused until
    /// the axiom counts or the roles change (all only grow; a query can name a new role, which
    /// may be a data role).
    pub(crate) fn ensure_prepared(&mut self) {
        let stamp = [
            self.tbox.len(),
            self.rbox.len(),
            self.role_count(),
            self.data_roles.len(),
            self.rules.usable().len(),
        ];
        // A query can also bring the first inverse role or number restriction, with which the
        // lazy rules are not safe.
        let flags = self.blocking_flags();
        let abox = self.abox_stamp();
        let stale = |p: &Prepared| {
            p.stamp != stamp
                || !p.roles.lazy_rules().is_empty() && p.blocking_flags != flags
                || !(p.grown.is_empty() && p.dormant.is_empty()) && p.built_for != abox
        };
        if self.prepared.as_ref().is_none_or(stale) {
            let tracing = self.tracing();
            let mut role_axioms = self.built_in_role_axioms();
            let (mut universals, mut grown) = (Vec::new(), BTreeSet::new());
            if self.drop_inverses && !tracing {
                if let Some(rewrite) = self.without_unobserved_inverses(&role_axioms) {
                    role_axioms = rewrite.role_axioms;
                    universals = rewrite.universals;
                    grown = rewrite.grown;
                }
            }
            if crate::prof::is_on() {
                eprintln!("roles grown by left out inverse axioms: {}", grown.len());
            }
            // Role absorption (Pellet `TgBox.absorbRole`): a general axiom `some(r, ..) and rest
            // subClassOf Nothing` becomes a domain of `r`, applied to every edge below `r`,
            // unless `r` has a complex sub-role.
            let simple = self.prepare_role_box(&role_axioms);
            let simple_role = |r| !simple.has_complex_sub_role(r);
            // The domains and ranges of chain-implied edges, as general axioms (see
            // `chain_implied`). Each rests on role axioms only, so a trace names all of them.
            let implied = if self.chain_implied {
                self.chain_implied_axioms(&simple)
            } else {
                Default::default()
            };
            if crate::prof::is_on() {
                eprintln!("chain-implied axioms: {}", implied.axioms.len());
            }
            let mut with_implied = None;
            let mut why = Origins::whys(
                &self.origins.tbox,
                if tracing { self.tbox.len() } else { 0 },
            );
            let added: Vec<_> = implied.axioms.into_iter().chain(universals).collect();
            if !added.is_empty() {
                let mut tbox = self.tbox.clone();
                let all_role_axioms = (0..self.rbox.len()).fold(DepSet::empty(), |all, i| {
                    all.union(&Origins::why(&self.origins.rbox, i))
                });
                for (sub, sup) in added {
                    tbox.add(Axiom::SubClassOf { sub, sup });
                    if tracing {
                        why.push(all_role_axioms.clone());
                    }
                }
                with_implied = Some(tbox);
            }
            let tbox = with_implied.as_ref().unwrap_or(&self.tbox);
            let (unfolder, absorbed) = if tracing {
                Unfolder::from_traced_axioms(&mut self.terms, tbox, &why, Some(&simple_role))
            } else {
                Unfolder::from_axioms(&mut self.terms, tbox, Some(&simple_role))
            };
            let roles = self.role_box(role_axioms, !grown.is_empty(), &unfolder, &absorbed);
            self.prepared = Some(Prepared {
                stamp,
                blocking_flags: self.blocking_flags(),
                unfolder,
                roles,
                ranges: absorbed.ranges,
                absorbed: absorbed.individuals,
                absorbed_why: absorbed.individual_why,
                carried: Default::default(),
                cache: ConceptCache::default(),
                expressivity: None,
                abox_model: None,
                unlinked: None,
                inconsistency: None,
                grown,
                dormant: implied.dormant,
                built_for: self.abox_stamp(),
            });
        }
    }

    /// Before a query that holds each of `classes` of some node (`positive`) or denies it:
    /// prepare the knowledge base again if it needs an inverse axiom or a chain-implied axiom
    /// that was left out. The knowledge base must be prepared.
    fn prepare_for_query(&mut self, classes: &[(TermId, bool)]) {
        let Some(p) = self.prepared.as_ref() else {
            return;
        };
        let inverses = self.reads_negatively(classes, &p.grown);
        let chains = classes
            .iter()
            .any(|&(c, _)| self.terms.restricts_any(c, &p.dormant));
        if inverses || chains {
            self.drop_inverses &= !inverses;
            self.narrow_chain_implied &= !chains;
            self.prepared = None;
            self.ensure_prepared();
        }
    }

    /// Is the class expression `c` satisfiable with respect to the TBox and role box? The
    /// unfolding TBox and role box are built on the first call and kept, and with
    /// [`Options::caching`] so is what the tests find out about concepts (Pellet
    /// `KnowledgeBase.isSatisfiable`). `Err` for what the tableau has no rules for yet (see
    /// [`session::is_satisfiable`]). Axioms the loader skipped with a warning are not part of
    /// the KB, so the answer holds for the loaded part.
    pub fn is_satisfiable(&mut self, c: TermId) -> Result<bool, Error> {
        self.satisfiable(c, true)
    }

    /// [`Self::is_satisfiable`]; `cache_model` is whether to look the concept up in the cache
    /// and cache its pseudo-model (Pellet `ABox.isSatisfiable(c, cacheModel)`).
    fn satisfiable(&mut self, c: TermId, cache_model: bool) -> Result<bool, Error> {
        self.satisfiable_with_clash(c, cache_model)
            .map(|(satisfiable, _)| satisfiable)
    }

    /// [`Self::satisfiable`], and for an unsatisfiable `c` the dependency set of the clash that
    /// ended the test (see [`session::run_with_clash`]).
    fn satisfiable_with_clash(
        &mut self,
        c: TermId,
        cache_model: bool,
    ) -> Result<(bool, Option<DepSet>), Error> {
        let _total = crate::prof::time(crate::prof::Phase::SatTotal);
        let t_prep = crate::prof::time(crate::prof::Phase::KbPrep);
        self.check_rules_supported()?;
        self.ensure_prepared();
        let c = self.terms.nnf(c);
        self.prepare_for_query(&[(c, true)]);
        if c != self.terms.top() && self.tbox_has_no_model()? {
            return Ok((false, None));
        }
        drop(t_prep);
        let t_ex = crate::prof::time(crate::prof::Phase::Expressivity);
        let ex = self.expressivity_for(Some(c));
        drop(t_ex);
        let safety = self.cache_safety(&ex);
        // A test that may meet a nominal in `c` starts from the ABox too.
        let from_abox = self.abox_constrains_classes() || ex.has_nominal();
        // Such a test of an inconsistent ABox would only search for the clash again.
        if from_abox {
            if let Some(clash) = self.known_inconsistency() {
                return Ok((false, Some(clash)));
            }
        }
        let extra = from_abox.then_some(&[][..]);
        self.with_test(
            &ex,
            Some(c),
            extra,
            |terms, test, carried, cache, control| {
                let caches = safety.map(|safety| Caches {
                    cache,
                    safety,
                    cache_model,
                });
                session::run_with_clash(terms, test, carried, caches, Some(control))
            },
        )
    }

    /// Whether the individuals can constrain a class expression that names none, so that a test
    /// of one starts from the ABox and individuals asserted nothing about each other are not
    /// checked on their own. A nominal in the knowledge base names an individual (Pellet
    /// `ABox.isConsistent`: `expr.hasNominal()`). `owl:topObjectProperty` reaches them all
    /// from anywhere ([`Self::top_in_use`], set by a query that uses it too; Pellet does not
    /// look). Without either, a model of the ABox and one of the class put side by side are a
    /// model of both.
    pub(crate) fn abox_constrains_classes(&self) -> bool {
        self.has_nominal_expressions || self.top_in_use && self.individual_count() > 0
    }

    /// `run` a test of `concept` against what is prepared. With `extra`, the test has the
    /// individuals of the ABox, and the class assertions of `extra` added to it.
    fn with_test<T>(
        &mut self,
        expressivity: &Expressivity,
        concept: Option<TermId>,
        extra: Option<&[(IndividualId, TermId)]>,
        run: impl FnOnce(&mut Terms, Test<'_>, &mut session::Carried, &mut ConceptCache, &Control) -> T,
    ) -> T {
        let p = self.prepared.as_mut().expect("prepared KB");
        let individuals = extra.map(|extra| Individuals {
            count: self.individuals.keys.len(),
            assertions: &self.abox,
            absorbed: &p.absorbed,
            absorbed_why: &p.absorbed_why,
            extra,
            rules: self.rules.usable(),
            data_keys: self.rules.data_keys(),
            origins: self.control.options().tracing.then_some(&self.origins),
        });
        let test = Test {
            expressivity,
            unfolder: &p.unfolder,
            roles: &p.roles,
            ranges: &p.ranges,
            datatypes: &self.datatypes,
            concept,
            individuals: individuals.as_ref(),
        };
        run(
            &mut self.terms,
            test,
            &mut p.carried,
            &mut p.cache,
            &self.control,
        )
    }

    /// Whether the TBox has no model (`Top` is unsatisfiable), so that every concept is. Only
    /// asked when the caches are in use: the cache takes the negation of an unsatisfiable concept
    /// to be `Top`, which holds only if `Top` is satisfiable, so a TBox without a model must be
    /// found before any other concept is tested (Pellet's `KnowledgeBase.isSatisfiable` starts
    /// with `ensureConsistency`).
    fn tbox_has_no_model(&mut self) -> Result<bool, Error> {
        if !self.caches_usable() {
            return Ok(false);
        }
        let top = self.terms.top();
        let known = {
            let p = self.prepared.as_mut().expect("prepared KB");
            p.cache.get_sat(&cache::key_of(&self.terms, top))
        };
        match known {
            Some(sat) => Ok(!sat),
            None => self.satisfiable(top, true).map(|sat| !sat),
        }
    }

    /// The rules Pellet ignores too (a `SameIndividual` atom in the body, a head variable not in
    /// the body), as warnings. The knowledge base answers without them, as Pellet does.
    pub fn ignored_rule_warnings(&self) -> Vec<LoadWarning> {
        rule_warnings("rule ignored", self.rules.ignored())
    }

    /// [`Self::ignored_rule_warnings`] and a warning for each part of a data key left out for
    /// its size ([`crate::rules::Rules::incomplete`]), without which an answer may miss something.
    pub fn rule_warnings(&self) -> Vec<LoadWarning> {
        let mut warnings = self.ignored_rule_warnings();
        warnings.extend(rule_warnings("incomplete", self.rules.incomplete()));
        warnings
    }

    /// `Err` if a rule was declined at load time (an atom Pellet supports and the port does not):
    /// an answer would ignore it.
    fn check_rules_supported(&self) -> Result<(), Error> {
        match self.rules.unsupported().first() {
            Some(why) => Err(Error::unsupported(format!("SWRL rule declined: {why}"))),
            None => Ok(()),
        }
    }

    /// Whether the caches may be used. Not when tracing (a cached answer has no axioms behind
    /// it). Not with nominals (the models ignore them; Pellet's
    /// `checkNominalEdges` is not ported), and not when `owl:topObjectProperty` is used in an
    /// axiom beyond being a super-property: `all(top, C)` reaches nodes a cached answer was not
    /// made for (Pellet's caches go wrong there, with `Caching inconsistent results` errors and
    /// timeouts on random ontologies with the top role).
    fn caches_usable(&self) -> bool {
        let options = self.control.options();
        options.caching && !options.tracing && !self.has_nominal_expressions && !self.top_in_use
    }

    /// Does `Top` unfold to anything (general axioms left after absorption)? The KB must be
    /// prepared.
    pub(crate) fn unfolds_top(&self) -> bool {
        let p = self.prepared.as_ref().expect("prepared KB");
        p.unfolder
            .unfold(&self.terms, self.terms.top())
            .next()
            .is_some()
    }

    /// The expressivity of the KB (computed once per preparation), with `c` taken into account
    /// for a test of that concept (Pellet `getExpressivityWith`). The KB must be prepared.
    pub(crate) fn expressivity_for(&mut self, c: Option<TermId>) -> Expressivity {
        if self
            .prepared
            .as_ref()
            .is_some_and(|p| p.expressivity.is_none())
        {
            let ex = expressivity::expressivity(self);
            self.prepared.as_mut().expect("prepared").expressivity = Some(ex);
        }
        let ex = self
            .prepared
            .as_ref()
            .and_then(|p| p.expressivity.as_ref())
            .expect("computed");
        match c {
            Some(c) => ex.with_term(self, c),
            None => ex.clone(),
        }
    }

    /// How safe it is to use the caches for a test of `c`, or `None` if they are off.
    fn cache_safety(&self, ex: &Expressivity) -> Option<Safety> {
        if !self.caches_usable() || ex.has_nominal() {
            return None;
        }
        Some(Safety::new(ex, &self.prepared.as_ref()?.roles))
    }

    /// Does the TBox entail `sub subClassOf sup`, that is, is `sub and not(sup)` unsatisfiable?
    /// As in Pellet (`ABox.isSubClassOf`) the cached models of `sub` and `not(sup)` answer first
    /// if they can, and the tableau is the fallback.
    pub fn is_subclass_of(&mut self, sub: TermId, sup: TermId) -> Result<bool, Error> {
        self.ensure_prepared();
        let (sub, sup) = (self.terms.nnf(sub), self.terms.nnf(sup));
        if sub == sup {
            return Ok(true);
        }
        self.prepare_for_query(&[(sub, true), (sup, false)]);
        // A TBox without a model: the cache has taken whole concepts for `Top`, so it must not
        // answer (Pellet's `isSubClassOf` starts with `ensureConsistency`; here everything holds).
        if self.tbox_has_no_model()? {
            return Ok(true);
        }
        if let Some(known) = self.known_subclass_of(sub, sup) {
            return Ok(known);
        }
        let not_sup = self.terms.not(sup);
        let test = self.terms.and([sub, not_sup]);
        self.satisfiable(test, false).map(|sat| !sat)
    }

    /// Whether the concept cache alone settles `sub subClassOf sup` (Pellet `isKnownSubClassOf`).
    fn known_subclass_of(&mut self, sub: TermId, sup: TermId) -> Option<bool> {
        if !self.caches_usable() {
            return None;
        }
        let not_sup = self.terms.complement(sup);
        let p = self.prepared.as_mut()?;
        let env = cache::Env {
            terms: &self.terms,
            roles: &p.roles,
            unfolder: &p.unfolder,
        };
        match cache::is_known_subclass_of(&p.cache, env, sub, sup, Some(not_sup)) {
            Bool::True => Some(true),
            Bool::False => Some(false),
            Bool::Unknown => None,
        }
    }

    /// Is the ontology consistent? With only class assertions (and `DifferentIndividuals`) the
    /// individuals are unrelated, so the ontology is consistent exactly when the TBox is and the
    /// classes asserted of each individual are jointly satisfiable. Role assertions,
    /// `SameIndividual`, nominals and `owl:topObjectProperty` tie the individuals together, so
    /// then the tableau starts from all of them.
    pub fn is_consistent(&mut self) -> Result<bool, Error> {
        self.is_consistent_with(&[])
    }

    /// Whether a consistency check with the classes `asserted` added needs the tableau over the whole
    /// ABox, and not a satisfiability check for each individual.
    fn needs_abox_tableau(&self, asserted: &[TermId]) -> bool {
        // A nominal in the assertion ties its individual to the one it names.
        self.abox.links_individuals()
            || self.tracing()
            || self.abox_constrains_classes()
            || asserted.iter().any(|&c| self.terms.mentions_nominal(c))
            || !self.rules.usable().is_empty()
    }

    /// [`Self::is_consistent`] with the class assertions `extra` added.
    fn is_consistent_with(&mut self, extra: &[(IndividualId, TermId)]) -> Result<bool, Error> {
        self.check_rules_supported()?;
        let extra: Vec<_> = extra.iter().map(|&(i, c)| (i, self.terms.nnf(c))).collect();
        if !extra.is_empty() {
            self.ensure_prepared();
            let held: Vec<_> = extra.iter().map(|&(_, c)| (c, true)).collect();
            self.prepare_for_query(&held);
        }
        if self.needs_abox_tableau(&extra.iter().map(|&(_, c)| c).collect::<Vec<_>>()) {
            return self.is_consistent_tableau(&extra);
        }
        let unlinked = self.unlinked_abox()?;
        if !unlinked.consistent {
            return Ok(false);
        }
        // Only the individuals of `extra` can lose their model by it.
        let mut types: BTreeMap<u32, Vec<TermId>> = BTreeMap::new();
        for (individual, class) in extra {
            types
                .entry(individual.0)
                .or_insert_with(|| {
                    let asserted = unlinked.classes.get(&individual.0);
                    asserted.cloned().unwrap_or_default()
                })
                .push(class);
        }
        self.all_satisfiable(types.into_values())
    }

    /// Whether the conjunction of each of `classes` is satisfiable, taken in turn.
    fn all_satisfiable(
        &mut self,
        classes: impl IntoIterator<Item = Vec<TermId>>,
    ) -> Result<bool, Error> {
        for classes in classes {
            let conjunction = self.terms.and(classes);
            if !self.is_satisfiable(conjunction)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// [`UnlinkedAbox`] for the axioms as they stand, checked once for what is prepared: a test
    /// of one individual must not cost a test of every one.
    fn unlinked_abox(&mut self) -> Result<Arc<UnlinkedAbox>, Error> {
        self.ensure_prepared();
        let assertions = self.abox.len();
        let known = self.prepared.as_ref().and_then(|p| p.unlinked.as_ref());
        if let Some(known) = known.filter(|u| u.assertions == assertions) {
            return Ok(known.clone());
        }
        // Ordered, so the order of the checks does not depend on hashing.
        let mut classes: BTreeMap<u32, Vec<TermId>> = BTreeMap::new();
        for a in self.abox.iter() {
            if let Assertion::Class { individual, class } = a {
                classes.entry(individual.0).or_default().push(*class);
            }
        }
        let top = self.terms.top();
        let consistent =
            self.is_satisfiable(top)? && self.all_satisfiable(classes.values().cloned())?;
        let unlinked = Arc::new(UnlinkedAbox {
            assertions,
            classes,
            consistent,
        });
        if let Some(p) = self.prepared.as_mut() {
            p.unlinked = Some(unlinked.clone());
        }
        Ok(unlinked)
    }

    /// The consistency check by the tableau, starting from every asserted individual.
    fn is_consistent_tableau(&mut self, extra: &[(IndividualId, TermId)]) -> Result<bool, Error> {
        // With more asserted an inconsistent ABox stays so.
        self.ensure_prepared();
        if self.known_inconsistency().is_some() {
            return Ok(false);
        }
        self.abox_tableau(extra).map(|(consistent, _)| consistent)
    }

    /// The clash of the inconsistent ABox, if a test has found it so since the KB was prepared.
    pub(crate) fn known_inconsistency(&self) -> Option<DepSet> {
        self.prepared.as_ref()?.inconsistency.clone()
    }

    /// [`Self::is_consistent_tableau`], and the completed graph.
    fn abox_tableau(
        &mut self,
        extra: &[(IndividualId, TermId)],
    ) -> Result<(bool, Option<Graph>), Error> {
        let (consistent, graph) = self.with_abox_test(extra, |terms, test, carried, control| {
            session::run_graph(terms, test, carried, None, Some(control))
        })?;
        if !consistent && extra.is_empty() {
            let clash = graph.as_ref().and_then(|g| g.clash());
            let clash = clash.map(|c| c.ds.clone());
            if let Some(p) = self.prepared.as_mut() {
                p.inconsistency = clash;
            }
        }
        Ok((consistent, graph))
    }

    /// A clash-free completed graph of the ABox, none if it is inconsistent; the later tests
    /// start from it (see [`session::completed_abox`]).
    fn completed_abox(&mut self) -> Result<Option<Graph>, Error> {
        self.with_abox_test(&[], |terms, test, carried, control| {
            session::completed_abox(terms, test, carried, Some(control))
        })
    }

    /// `run` the consistency test of the ABox with `extra` added.
    fn with_abox_test<T>(
        &mut self,
        extra: &[(IndividualId, TermId)],
        run: impl FnOnce(&mut Terms, Test<'_>, &mut session::Carried, &Control) -> T,
    ) -> T {
        let _timer = crate::prof::time(crate::prof::Phase::AboxRun);
        self.ensure_prepared();
        let ex = self.expressivity_for(extra.first().map(|&(_, c)| c));
        self.with_test(
            &ex,
            None,
            Some(extra),
            |terms, test, carried, _, control| run(terms, test, carried, control),
        )
    }

    /// Does the ontology entail the TBox axiom `axiom`? As in Pellet an inconsistent ontology
    /// entails everything; otherwise each `sub subClassOf sup` is the unsatisfiability of
    /// `sub and not(sup)`, and `DisjointClasses` that of each pair's conjunction.
    pub fn is_entailed(&mut self, axiom: &Axiom) -> Result<bool, Error> {
        if !self.is_consistent()? {
            return Ok(true);
        }
        match axiom {
            Axiom::SubClassOf { sub, sup } => self.is_subclass_of(*sub, *sup),
            Axiom::EquivalentClasses(a, b) => {
                Ok(self.is_subclass_of(*a, *b)? && self.is_subclass_of(*b, *a)?)
            }
            Axiom::DisjointClasses(classes) => {
                for (i, &a) in classes.iter().enumerate() {
                    for &b in &classes[i + 1..] {
                        let both = self.terms.and([a, b]);
                        if self.is_satisfiable(both)? {
                            return Ok(false);
                        }
                    }
                }
                Ok(true)
            }
        }
    }

    /// Does the ontology entail the class assertion `individual : class`? That is, is the
    /// ontology with `not(class)` asserted of the individual inconsistent (so an inconsistent
    /// ontology entails every assertion). `Err` where [`Self::is_consistent`] is.
    pub fn is_instance_of(
        &mut self,
        individual: IndividualId,
        class: TermId,
    ) -> Result<bool, Error> {
        if let Some(known) = self.known_instance_of(individual, class)? {
            return Ok(known);
        }
        let not_class = self.terms.not(class);
        self.is_consistent_with(&[(individual, not_class)])
            .map(|consistent| !consistent)
    }

    /// Does the ontology entail `a SameIndividual b`? That is `a : {b}`, so it holds when `b` is
    /// forced by cardinalities or nominals, not only when asserted. Everything is entailed by an
    /// inconsistent ontology.
    pub fn is_same_individual(&mut self, a: IndividualId, b: IndividualId) -> Result<bool, Error> {
        let nominal = self.terms.nominal(b);
        self.is_instance_of(a, nominal)
    }

    /// Does the ontology entail `DifferentIndividuals(a b)`, that is `a : not {b}`?
    pub fn is_different_individual(
        &mut self,
        a: IndividualId,
        b: IndividualId,
    ) -> Result<bool, Error> {
        let nominal = self.terms.nominal(b);
        let not_b = self.terms.not(nominal);
        self.is_instance_of(a, not_b)
    }

    /// Does the ontology entail the object property assertion `role(from, to)`? That is
    /// `from : some(role, {to})`, so sub-properties, inverses, chains, transitivity and
    /// functionality all count.
    pub fn has_property_value(
        &mut self,
        role: RoleExpr,
        from: IndividualId,
        to: IndividualId,
    ) -> Result<bool, Error> {
        let nominal = self.terms.nominal(to);
        let some = self.terms.some(role, nominal);
        self.is_instance_of(from, some)
    }

    /// The individuals among `candidates` for which `test` holds, stopping early when the run
    /// is stopped. Each test is a tableau run over the whole ABox.
    fn filter_individuals(
        &mut self,
        candidates: impl IntoIterator<Item = IndividualId>,
        mut test: impl FnMut(&mut Self, IndividualId) -> Result<bool, Error>,
    ) -> Result<Vec<IndividualId>, Error> {
        let mut found = Vec::new();
        for i in candidates {
            self.control.check()?;
            if test(self, i)? {
                found.push(i);
            }
        }
        Ok(found)
    }

    /// The individuals (named and anonymous) that are instances of `class` (Pellet
    /// `KnowledgeBase.getInstances(c, false)`): every individual `i` with `i : class` entailed.
    /// Where each test is a tableau run over the ABox, sets of candidates are tested at once.
    pub fn instances(&mut self, class: TermId) -> Result<Vec<IndividualId>, Error> {
        let all = self.individual_ids();
        if self.partition_pays(class) {
            return self.partition_instances(&all, class);
        }
        self.filter_individuals(all, |kb, i| kb.is_instance_of(i, class))
    }

    /// The individuals `to` with `role(from, to)` entailed (Pellet `getPropertyValues`).
    pub fn property_values(
        &mut self,
        role: RoleExpr,
        from: IndividualId,
    ) -> Result<Vec<IndividualId>, Error> {
        let all = self.individual_ids();
        self.partition_property_values(role, from, &all)
    }

    /// The literals `v` with `role(from, v)` entailed for the data property `role` (Pellet
    /// `getDataPropertyValues`): the values the ontology mentions, each checked as
    /// `from : DataHasValue(role, v)`, so sub-properties and class axioms count as well as
    /// assertions. A value no literal of the ontology spells (one a range forces, say) is not
    /// listed, as Pellet lists only the literal nodes of its completed ABox.
    pub fn data_property_values(
        &mut self,
        role: RoleExpr,
        from: IndividualId,
    ) -> Result<Vec<Literal>, Error> {
        let mut found = Vec::new();
        for literal in self.terms.data_literals() {
            self.control.check()?;
            if self.made_literals.contains(&literal) {
                continue;
            }
            let has = self.terms.data_has_value(role, literal.clone());
            if self.is_instance_of(from, has)? {
                found.push(literal);
            }
        }
        Ok(found)
    }

    /// The individuals other than `a` entailed to be the same as it (Pellet `getSames`).
    pub fn same_individuals(&mut self, a: IndividualId) -> Result<Vec<IndividualId>, Error> {
        let others = self.individuals_but(a);
        self.partition_sames(a, &others)
    }

    /// The individuals entailed to be different from `a`.
    pub fn different_individuals(&mut self, a: IndividualId) -> Result<Vec<IndividualId>, Error> {
        let others = self.individuals_but(a);
        self.partition_differents(a, &others)
    }

    fn individual_ids(&self) -> Vec<IndividualId> {
        (0..self.individual_count() as u32)
            .map(IndividualId)
            .collect()
    }

    fn individuals_but(&self, a: IndividualId) -> Vec<IndividualId> {
        let mut all = self.individual_ids();
        all.retain(|&b| b != a);
        all
    }

    /// Individuals in registration order, named and anonymous.
    pub fn individuals(&self) -> impl Iterator<Item = (IndividualId, &Individual<A>)> {
        (0..).map(IndividualId).zip(&self.individuals.keys)
    }

    pub fn individual_count(&self) -> usize {
        self.individuals.keys.len()
    }
}

/// A warning for each reason, `what` happened to a rule first.
fn rule_warnings(what: &str, reasons: &[String]) -> Vec<LoadWarning> {
    reasons
        .iter()
        .map(|why| LoadWarning {
            kind: ComponentKind::Rule,
            message: format!("{what}: {why}"),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::reasoner::Ontology;
    use crate::tbox::Axiom;
    use horned_owl::io::ofn;
    use horned_owl::model::{ArcStr, Build, RcStr};

    #[test]
    fn builds_with_arcstr() {
        let _kb: KnowledgeBase<ArcStr> = KnowledgeBase::new();
    }

    #[test]
    fn interning_is_stable_and_separate_per_kind() {
        let b = Build::<ArcStr>::new();
        let mut kb = KnowledgeBase::new();
        let a = b.iri("http://e.org/a");
        let c1 = kb.class(&a);
        assert_eq!(c1, kb.class(&a));
        let c2 = kb.class(&b.iri("http://e.org/b"));
        assert_ne!(c1, c2);
        assert_eq!(kb.role(&a), RoleId(0));
        assert_eq!(kb.class_iri(c2), &b.iri("http://e.org/b"));
        let names: Vec<_> = kb.classes().map(|(c, _)| c).collect();
        assert_eq!(names, vec![c1, c2]);
        assert_eq!(kb.role_count(), 1);
        assert_eq!(kb.individual_count(), 0);
    }

    /// A KB with classes `A`, `B`, `C` and the axiom `A subClassOf B`.
    /// What is kept of an unlinked ABox is for its assertions as they are, and an instance test
    /// adds to the classes of the individual it asks about, not to those of the others.
    #[test]
    fn an_unlinked_abox_is_checked_again_when_it_grows() {
        let (mut kb, [a, b, c]) = abc();
        let build = Build::<ArcStr>::new();
        let [i, j] = ["i", "j"]
            .map(|n| kb.individual(&Individual::Named(build.named_individual(format!("e:{n}")))));
        kb.abox.add(Assertion::Class {
            individual: i,
            class: a,
        });
        assert!(kb.is_consistent().unwrap());
        assert!(kb.is_instance_of(i, b).unwrap());
        assert!(!kb.is_instance_of(j, b).unwrap());
        let not_b = kb.terms.not(b);
        let c_or_not_b = kb.terms.or([c, not_b]);
        assert!(!kb.is_instance_of(i, c).unwrap());
        kb.abox.add(Assertion::Class {
            individual: i,
            class: c_or_not_b,
        });
        assert!(kb.is_instance_of(i, c).unwrap());
        kb.abox.add(Assertion::Class {
            individual: i,
            class: not_b,
        });
        assert!(!kb.is_consistent().unwrap());
        assert!(kb.is_instance_of(j, c).unwrap());
    }

    fn abc() -> (KnowledgeBase<ArcStr>, [TermId; 3]) {
        let b = Build::<ArcStr>::new();
        let mut kb = KnowledgeBase::new();
        let [a, bb, c] = ["A", "B", "C"].map(|n| {
            let id = kb.class(&b.iri(format!("http://e.org/{n}")));
            kb.terms.class(id)
        });
        kb.tbox.add(Axiom::SubClassOf { sub: a, sup: bb });
        (kb, [a, bb, c])
    }

    /// Role absorption (TASK-116, done with TASK-127): `some(r, B) subClassOf C` becomes a
    /// domain of `r` in the role box, unless `r` has a complex sub-role (Pellet `absorbRole`).
    #[test]
    fn role_domains_are_absorbed_unless_the_role_has_a_complex_sub_role() {
        let (mut kb, [_, b, c]) = abc();
        let r = RoleExpr::Named(kb.role(&Build::<ArcStr>::new().iri("http://e.org/r")));
        let s = RoleExpr::Named(kb.role(&Build::<ArcStr>::new().iri("http://e.org/s")));
        let some_b = kb.terms.some(r, b);
        kb.tbox.add(Axiom::SubClassOf {
            sub: some_b,
            sup: c,
        });
        kb.ensure_prepared();
        let prepared = kb.prepared.as_ref().expect("prepared");
        assert_eq!(prepared.roles.domains(r).len(), 1);
        assert_eq!(prepared.unfolder.general_len(), 0);

        kb.rbox.add(RoleAxiom::SubRoleChain {
            chain: vec![s, s, s],
            sup: r,
        });
        kb.ensure_prepared();
        let prepared = kb.prepared.as_ref().expect("prepared");
        assert!(prepared.roles.domains(r).is_empty());
        assert_eq!(prepared.unfolder.general_len(), 1);
    }

    /// Without [`KnowledgeBase::chain_implied`] the domain of `s` does not reach the ends of
    /// the chain `r o r <= s` (TASK-237 times what the switch costs).
    #[test]
    fn chain_implied_axioms_can_be_switched_off() {
        let (mut kb, [a, b, c]) = abc();
        let r = RoleExpr::Named(kb.role(&Build::<ArcStr>::new().iri("http://e.org/r")));
        let s = RoleExpr::Named(kb.role(&Build::<ArcStr>::new().iri("http://e.org/s")));
        kb.rbox.add(RoleAxiom::SubRoleChain {
            chain: vec![r, r],
            sup: s,
        });
        kb.rbox.add(RoleAxiom::Domain { role: s, class: c });
        let r_b = kb.terms.some(r, b);
        let r_r_b = kb.terms.some(r, r_b);
        kb.tbox.add(Axiom::SubClassOf { sub: a, sup: r_r_b });
        assert_eq!(kb.is_subclass_of(a, c), Ok(true));
        kb.chain_implied = false;
        kb.prepared = None;
        assert_eq!(kb.is_subclass_of(a, c), Ok(false));
    }

    /// A chain-implied axiom is left out while its chain can have no edges (TASK-308), and comes
    /// back when a query or a new assertion brings them.
    #[test]
    fn chain_implied_axioms_wait_for_edges() {
        let build = Build::<ArcStr>::new();
        for by_query in [true, false] {
            let (mut kb, [a, b, c]) = abc();
            let r = RoleExpr::Named(kb.role(&build.iri("http://e.org/r")));
            let s = RoleExpr::Named(kb.role(&build.iri("http://e.org/s")));
            kb.rbox.add(RoleAxiom::SubRoleChain {
                chain: vec![r, r],
                sup: s,
            });
            kb.rbox.add(RoleAxiom::Domain { role: s, class: c });
            assert_eq!(kb.is_subclass_of(a, b), Ok(true));
            let left_out =
                |kb: &KnowledgeBase<ArcStr>| !kb.prepared.as_ref().unwrap().dormant.is_empty();
            assert!(left_out(&kb));
            if by_query {
                let r_b = kb.terms.some(r, b);
                let r_r_b = kb.terms.some(r, r_b);
                assert_eq!(kb.is_subclass_of(r_r_b, c), Ok(true));
            } else {
                let [i, j, k] = ["i", "j", "k"].map(|n| {
                    let name = build.named_individual(format!("e:{n}"));
                    kb.individual(&Individual::Named(name))
                });
                for (from, to) in [(i, j), (j, k)] {
                    kb.abox.add(Assertion::Role { role: r, from, to });
                }
                assert_eq!(kb.is_instance_of(i, c), Ok(true));
            }
            assert!(!left_out(&kb));
        }
    }

    /// A rule that has a body role atom over a role with no edges never fires, so its head role
    /// does not keep a chain-implied axiom (TASK-372); an edge for that role makes it fire.
    #[test]
    fn chain_implied_axioms_ignore_rules_that_cannot_fire() {
        use crate::rules::{Arg, Atom, Rule};
        let build = Build::<ArcStr>::new();
        for with_edge in [false, true] {
            let (mut kb, [a, b, c]) = abc();
            let [r, s, p] = ["r", "s", "p"]
                .map(|n| RoleExpr::Named(kb.role(&build.iri(format!("http://e.org/{n}")))));
            kb.rbox.add(RoleAxiom::SubRoleChain {
                chain: vec![r, r],
                sup: s,
            });
            kb.rbox.add(RoleAxiom::Domain { role: s, class: c });
            let [i, j] = ["i", "j"].map(|n| {
                let name = build.named_individual(format!("e:{n}"));
                kb.individual(&Individual::Named(name))
            });
            let (x, y) = (Arg::Var(0), Arg::Var(1));
            kb.rules.add(Rule {
                body: vec![Atom::Role {
                    role: p,
                    from: x,
                    to: y,
                }],
                head: vec![Atom::Role {
                    role: r,
                    from: x,
                    to: y,
                }],
                vars: 2,
            });
            if with_edge {
                kb.abox.add(Assertion::Role {
                    role: p,
                    from: i,
                    to: j,
                });
            }
            assert_eq!(kb.is_subclass_of(a, b), Ok(true));
            let left_out = !kb.prepared.as_ref().unwrap().dormant.is_empty();
            assert_eq!(left_out, !with_edge);
        }
    }

    /// A domain `some(r, B) subClassOf C` waits for `B` to arrive at a neighbour instead of going
    /// on every node with an `r` edge (TASK-188), unless `B` has an equivalence definition, whose
    /// truth the label does not tell.
    #[test]
    fn a_domain_of_a_primitive_filler_is_lazy() {
        let (mut kb, [_, b, c]) = abc();
        let r = RoleExpr::Named(kb.role(&Build::<ArcStr>::new().iri("http://e.org/r")));
        let some_b = kb.terms.some(r, b);
        kb.tbox.add(Axiom::SubClassOf {
            sub: some_b,
            sup: c,
        });
        // Too few to be lazy.
        kb.ensure_prepared();
        let roles = &kb.prepared.as_ref().expect("prepared").roles;
        assert!(roles.lazy_rules().is_empty());
        assert_eq!(roles.eager_domains(r), roles.domains(r));
        kb.lazy_domains_min = 1;
        kb.prepared = None;
        kb.ensure_prepared();
        let roles = &kb.prepared.as_ref().expect("prepared").roles;
        assert_eq!(roles.domains(r).len(), 1);
        assert!(roles.eager_domains(r).is_empty());
        let markers = roles.lazy_rules().gives(r, b).to_vec();
        assert_eq!(markers.len(), 1);
        let waiting = roles.lazy_rules().waiting(markers[0]);
        assert_eq!(
            (waiting.len(), waiting[0].when, waiting[0].then),
            (1, None, c)
        );

        // `B` is now defined: the domain applies to every node with an `r` edge.
        let d = kb.terms.not(c);
        kb.tbox.add(Axiom::EquivalentClasses(b, d));
        kb.ensure_prepared();
        let roles = &kb.prepared.as_ref().expect("prepared").roles;
        assert!(roles.lazy_rules().is_empty());
        assert_eq!(roles.eager_domains(r), roles.domains(r));
    }

    /// The lazy domains are built for the terms there are; a query that brings the first inverse
    /// role to a KB with number restrictions has them rebuilt as the disjunctions.
    #[test]
    fn a_query_with_an_inverse_role_and_numbers_drops_the_lazy_domains() {
        let (mut kb, [a, b, c]) = abc();
        let r = RoleExpr::Named(kb.role(&Build::<ArcStr>::new().iri("http://e.org/r")));
        kb.lazy_domains_min = 1;
        let some_b = kb.terms.some(r, b);
        let two = kb.terms.min(2, r, b);
        kb.tbox.add(Axiom::SubClassOf {
            sub: some_b,
            sup: c,
        });
        kb.tbox.add(Axiom::SubClassOf { sub: a, sup: two });
        kb.ensure_prepared();
        let lazy = |kb: &KnowledgeBase<ArcStr>| {
            let prepared = kb.prepared.as_ref().expect("prepared");
            !prepared.roles.lazy_rules().is_empty()
        };
        assert!(lazy(&kb));
        kb.terms.some(r.inverse(), a);
        kb.ensure_prepared();
        assert!(!lazy(&kb));
    }

    /// What the lazy domain gives: a node with an `r` successor in `B` (which the label shows
    /// only after the unfolding of the successor's class), and what it must not: one whose
    /// successor is in an unrelated class, in a class that is a superclass of `B` only, or that
    /// has no successor.
    #[test]
    fn a_lazy_domain_fires_when_its_filler_arrives() {
        let b = Build::<ArcStr>::new();
        let mut kb = KnowledgeBase::new();
        kb.lazy_domains_min = 1;
        let [a, a2, a3, b1, b0, c, x] = ["A", "A2", "A3", "B1", "B0", "C", "X"].map(|n| {
            let id = kb.class(&b.iri(format!("http://e.org/{n}")));
            kb.terms.class(id)
        });
        let r = RoleExpr::Named(kb.role(&b.iri("http://e.org/r")));
        let some = |kb: &mut KnowledgeBase<ArcStr>, c| kb.terms.some(r, c);
        // some(r, B0) subClassOf C; B1 subClassOf B0; A subClassOf some(r, B1);
        // A2 subClassOf some(r, B0) is the filler itself; A3 subClassOf some(r, X); B0 subClassOf X.
        let (some_b0, some_b1, some_x) = (some(&mut kb, b0), some(&mut kb, b1), some(&mut kb, x));
        for (sub, sup) in [
            (some_b0, c),
            (b1, b0),
            (a, some_b1),
            (a2, some_b0),
            (a3, some_x),
            (b0, x),
        ] {
            kb.tbox.add(Axiom::SubClassOf { sub, sup });
        }
        // The successor's `B0` is not in its label when the edge is made.
        assert_eq!(kb.is_subclass_of(a, c), Ok(true));
        assert_eq!(kb.is_subclass_of(a2, c), Ok(true));
        // `X` is above `B0`, not below it.
        assert_eq!(kb.is_subclass_of(a3, c), Ok(false));
        assert_eq!(kb.is_subclass_of(c, a), Ok(false));
    }

    /// A guarded disjunction unfolded from a name (`A and some(r, X) subClassOf C`) waits for a
    /// neighbour in `X` (TASK-276), here at the end of a path of a transitive sub-role `t` of
    /// `r`: edges below `t` and below its sub-role `s` make the path, an edge below `r` alone
    /// does not extend it.
    #[test]
    fn a_lazy_unfolding_fires_along_a_transitive_sub_role() {
        let b = Build::<ArcStr>::new();
        let mut kb = KnowledgeBase::new();
        kb.lazy_domains_min = 1;
        let [a, c, x, y, z, w, p, q] = ["A", "C", "X", "Y", "Z", "W", "P", "Q"].map(|n| {
            let id = kb.class(&b.iri(format!("http://e.org/{n}")));
            kb.terms.class(id)
        });
        let [r, t, s] =
            ["r", "t", "s"].map(|n| RoleExpr::Named(kb.role(&b.iri(format!("http://e.org/{n}")))));
        kb.rbox.add(RoleAxiom::SubRole { sub: t, sup: r });
        kb.rbox.add(RoleAxiom::SubRole { sub: s, sup: t });
        kb.rbox.add(RoleAxiom::Transitive(t));
        let some_x = kb.terms.some(r, x);
        let sub = kb.terms.and([a, some_x]);
        kb.tbox.add(Axiom::SubClassOf { sub, sup: c });
        // Y, Z and W are below A: their successors reach X over s then t, over t then r,
        // and over r then t.
        for (class, first, second, middle) in [(y, s, t, p), (z, t, r, q)] {
            let end = kb.terms.some(second, x);
            let via = kb.terms.some(first, middle);
            kb.tbox.add(Axiom::SubClassOf {
                sub: middle,
                sup: end,
            });
            kb.tbox.add(Axiom::SubClassOf { sub: class, sup: a });
            kb.tbox.add(Axiom::SubClassOf {
                sub: class,
                sup: via,
            });
        }
        let end = kb.terms.some(t, x);
        let via = kb.terms.some(r, end);
        kb.tbox.add(Axiom::SubClassOf { sub: w, sup: a });
        kb.tbox.add(Axiom::SubClassOf { sub: w, sup: via });
        kb.ensure_prepared();
        let roles = &kb.prepared.as_ref().expect("prepared").roles;
        assert!(roles.lazy_rules().replaced(a).is_some());
        for (class, subsumed) in [(y, true), (z, false), (w, false), (a, false)] {
            assert_eq!(kb.is_subclass_of(class, c), Ok(subsumed));
        }
        // Without `A` the marker gives nothing.
        let via = kb.terms.some(t, x);
        assert_eq!(kb.is_subclass_of(via, c), Ok(false));
        let both = kb.terms.and([a, via]);
        assert_eq!(kb.is_subclass_of(both, c), Ok(true));
    }

    /// A KB over the classes and roles named in `axioms` (functional syntax), with lazy rules
    /// whenever there are any.
    fn lazy_kb(axioms: &str) -> KnowledgeBase<RcStr> {
        let text = format!(
            "Prefix(:=<http://e.org/>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
             Ontology(<http://e.org/o>\n{axioms}\n)\n"
        );
        let (ontology, _): (Ontology, _) =
            ofn::reader::read(&mut text.as_bytes(), Default::default()).expect("parses");
        let loaded = load::load(&ontology);
        assert!(loaded.warnings.is_empty());
        let mut kb = loaded.kb;
        kb.lazy_domains_min = 1;
        kb
    }

    fn satisfiable_in(kb: &mut KnowledgeBase<RcStr>, name: &str) -> bool {
        let id = kb.class(&Build::<RcStr>::new().iri(format!("http://e.org/{name}")));
        let class = kb.terms.class(id);
        kb.is_satisfiable(class).expect("supported")
    }

    /// The cached models of two names do not merge when the merged node would fire a rule: its
    /// condition at one root and its marker at the other, or at a neighbour of one root, which
    /// gets the marker from a class of the other (TASK-276). `A` has a successor over `q`, which
    /// nothing waits on, in both names, whose models are made first.
    #[test]
    fn cached_models_that_would_fire_a_lazy_rule_do_not_merge() {
        // The marker and the condition at the two roots.
        let mut kb = lazy_kb(
            "SubClassOf(:A ObjectSomeValuesFrom(:q ObjectIntersectionOf(:P :Q)))
             SubClassOf(:P :B) SubClassOf(:Q ObjectSomeValuesFrom(:r :X))
             SubClassOf(ObjectIntersectionOf(:B ObjectSomeValuesFrom(:r :X)) :Z) SubClassOf(:Z owl:Nothing)",
        );
        assert!(satisfiable_in(&mut kb, "P") && satisfiable_in(&mut kb, "Q"));
        assert!(!satisfiable_in(&mut kb, "A"));
        // The successor of `P` waits for what `Q` makes the merged node.
        let mut kb = lazy_kb(
            "SubClassOf(:A ObjectSomeValuesFrom(:q ObjectIntersectionOf(:P :Q)))
             SubClassOf(:P ObjectSomeValuesFrom(:s :B)) SubClassOf(:Q :X)
             InverseObjectProperties(:s :r)
             SubClassOf(ObjectIntersectionOf(:B ObjectSomeValuesFrom(:r :X)) :Z) SubClassOf(:Z owl:Nothing)",
        );
        assert!(satisfiable_in(&mut kb, "P") && satisfiable_in(&mut kb, "Q"));
        assert!(!satisfiable_in(&mut kb, "A"));
    }

    /// A node is not blocked by one whose label would give its parent a marker it lacks
    /// (TASK-276): the successor in `A` of the `B` node is in `X` only once unfolded, and a node
    /// in `A` elsewhere in the tree, unfolded already, would block it before that.
    #[test]
    fn a_blocker_does_not_hide_a_marker() {
        // The `A` node elsewhere is not a child of the root, which blocks no other node's child,
        // and with ordered blockers it is expanded before the younger one is looked at.
        let axioms = "SubClassOf(:C ObjectSomeValuesFrom(:q :D)) SubClassOf(:D ObjectSomeValuesFrom(:s :A))
             SubClassOf(:C ObjectSomeValuesFrom(:t ObjectIntersectionOf(:B ObjectSomeValuesFrom(:r :A))))
             SubClassOf(:A :X)
             SubClassOf(ObjectIntersectionOf(:B ObjectSomeValuesFrom(:r :X)) :Z) SubClassOf(:Z owl:Nothing)";
        let mut kb = lazy_kb(axioms);
        kb.set_options(Options {
            caching: false,
            order_blockers: true,
            ..Default::default()
        });
        assert!(!satisfiable_in(&mut kb, "C"));
    }

    #[test]
    fn subclass_follows_the_axioms() {
        let (mut kb, [a, b, c]) = abc();
        assert_eq!(kb.is_subclass_of(a, b), Ok(true));
        assert_eq!(kb.is_subclass_of(b, a), Ok(false));
        assert_eq!(kb.is_subclass_of(a, c), Ok(false));
    }

    /// The prepared TBox is rebuilt when axioms are added after a query.
    #[test]
    fn entailment_of_tbox_axioms() {
        let (mut kb, [a, b, c]) = abc();
        let sub = |sub, sup| Axiom::SubClassOf { sub, sup };
        assert_eq!(kb.is_entailed(&sub(a, b)), Ok(true));
        assert_eq!(kb.is_entailed(&sub(b, a)), Ok(false));
        assert_eq!(kb.is_entailed(&Axiom::EquivalentClasses(a, b)), Ok(false));
        assert_eq!(kb.is_entailed(&Axiom::EquivalentClasses(a, a)), Ok(true));
        assert_eq!(
            kb.is_entailed(&Axiom::DisjointClasses(vec![a, c])),
            Ok(false)
        );
        kb.tbox.add(Axiom::DisjointClasses(vec![b, c]));
        // A is below B, so it is disjoint from C too.
        assert_eq!(
            kb.is_entailed(&Axiom::DisjointClasses(vec![a, c])),
            Ok(true)
        );
        assert_eq!(
            kb.is_entailed(&Axiom::DisjointClasses(vec![a, b])),
            Ok(false)
        );
        // An inconsistent ontology entails everything.
        let top = kb.terms.top();
        kb.tbox.add(Axiom::SubClassOf { sub: top, sup: c });
        kb.tbox.add(Axiom::SubClassOf { sub: top, sup: b });
        assert_eq!(kb.is_entailed(&sub(c, a)), Ok(true));
    }

    #[test]
    fn entailment_of_class_assertions() {
        let (mut kb, [a, b, c]) = abc();
        let ind = |kb: &mut KnowledgeBase<ArcStr>, n: &str| {
            kb.individual(&Individual::Named(
                Build::<ArcStr>::new().named_individual(format!("http://e.org/{n}")),
            ))
        };
        let (i, j) = (ind(&mut kb, "i"), ind(&mut kb, "j"));
        kb.abox.add(Assertion::Class {
            individual: i,
            class: a,
        });
        assert_eq!(kb.is_instance_of(i, a), Ok(true));
        assert_eq!(kb.is_instance_of(i, b), Ok(true));
        assert_eq!(kb.is_instance_of(i, c), Ok(false));
        // Another individual, and one the ontology does not mention, only have the TBox.
        assert_eq!(kb.is_instance_of(j, b), Ok(false));
        let top = kb.terms.top();
        assert_eq!(kb.is_instance_of(j, top), Ok(true));
        // The assertions of unrelated individuals do not interact; a clash makes everything follow.
        kb.tbox.add(Axiom::DisjointClasses(vec![b, c]));
        assert_eq!(kb.is_instance_of(j, c), Ok(false));
        kb.abox.add(Assertion::Class {
            individual: i,
            class: c,
        });
        assert_eq!(kb.is_instance_of(j, a), Ok(true));
        // Role assertions tie the individuals together, so the tableau decides it: `r` has the
        // domain `A`, so whoever has an `r` successor is an `A`.
        let (mut kb, [a, ..]) = abc();
        let r = kb.role(&Build::<ArcStr>::new().iri("http://e.org/r"));
        let (i, j) = (ind(&mut kb, "i"), ind(&mut kb, "j"));
        kb.abox.add(Assertion::Role {
            role: RoleExpr::Named(r),
            from: i,
            to: j,
        });
        assert_eq!(kb.is_instance_of(i, a), Ok(false));
        kb.rbox.add(RoleAxiom::Domain {
            role: RoleExpr::Named(r),
            class: a,
        });
        assert_eq!(kb.is_instance_of(i, a), Ok(true));
        assert_eq!(kb.is_instance_of(j, a), Ok(false));
    }

    #[test]
    fn a_nominal_in_the_tested_concept_starts_from_the_abox() {
        // The KB has no nominal expression of its own; the tested concept does (as Pellet's
        // `isConsistent` takes `expr.hasNominal()` with the concept in it).
        let (mut kb, [a, ..]) = abc();
        let i = kb.individual(&Individual::Named(
            Build::<ArcStr>::new().named_individual("http://e.org/i"),
        ));
        kb.abox.add(Assertion::Class {
            individual: i,
            class: a,
        });
        assert!(!kb.has_nominal_expressions);
        let (nominal, not_a) = (kb.terms.nominal(i), kb.terms.not(a));
        let test = kb.terms.and([nominal, not_a]);
        assert_eq!(kb.is_satisfiable(test), Ok(false));
    }

    #[test]
    fn axioms_added_after_a_query_are_used() {
        let (mut kb, [a, b, c]) = abc();
        assert_eq!(kb.is_satisfiable(a), Ok(true));
        kb.tbox.add(Axiom::DisjointClasses(vec![b, c]));
        kb.tbox.add(Axiom::SubClassOf { sub: a, sup: c });
        assert_eq!(kb.is_satisfiable(a), Ok(false));
        assert_eq!(kb.is_satisfiable(b), Ok(true));
    }
}

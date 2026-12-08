//! The public reasoning API on horned-owl ontologies.
//!
//! [`classify`] is the stateless batch entry point: it takes any horned-owl
//! [`Ontology`] and returns a [`ClassHierarchy`] to query. [`PelletReasoner`] is
//! the stateful form: it owns an ontology, accepts axiom changes and
//! classifies again on demand.
//!
//! EL ontologies are classified with the EL classifier (Pellet's choice for EL), the rest
//! with the tableau (top-down search, [`crate::taxonomy::cd`]). Input neither handles (nominals,
//! datatypes, individuals outside EL, ...) is declined with [`Unsupported`], never answered
//! wrongly. Everything is generic over horned-owl's [`ForIRI`].

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use horned_owl::model::{
    AnnotatedComponent, Build, ClassExpression, ComponentKind, DataProperty, ForIRI, Individual,
    Kinded, Literal as OwlLiteral, ObjectPropertyExpression, IRI,
};
use horned_owl::model::{MutableOntology, Ontology};
use horned_owl::ontology::set::SetOntology;

use crate::datatypes::DERIVED_INTEGERS;
use crate::datatypes::{RDF_PLAIN_LITERAL, XSD_STRING};
use crate::el::classifier::{self, Classified, Types};
use crate::explanation::{explain, explain_all, Entailment, Explanations, Justification};
use crate::expressivity::{self, Expressivity};
use crate::kb::abox::Identities;
use crate::kb::load::{class_term, coverage, load, load_kb, Coverage, LoadWarning, Loaded};
use crate::kb::KnowledgeBase;
use crate::options::Options;
use crate::properties::PropertyHierarchy;
use crate::reasoner::{Classification, Unsupported, OWL_NOTHING, OWL_THING};
use crate::taxonomy::realise::realise;
use crate::taxonomy::{cd, printer, NodeId, Taxonomy};
use crate::terms::{IndividualId, Literal, RoleExpr, TermId};

/// The expressivity of `ontology` (Pellet's `KnowledgeBase.getExpressivity`), and the axioms
/// the loader left out, which the flags do not cover.
pub fn expressivity<A: ForIRI, O: Ontology<A>>(ontology: &O) -> (Expressivity, Vec<LoadWarning>) {
    let Loaded { mut kb, warnings } = load(ontology);
    // The expressivity is of the axioms as written.
    kb.drop_inverses = false;
    (expressivity::expressivity(&mut kb), warnings)
}

/// What the reasoner does with the axioms of an ontology, per kind of component.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AxiomReport {
    /// Components translated into the knowledge base, by kind.
    pub loaded: BTreeMap<ComponentKind, usize>,
    /// Components skipped on purpose (annotations, imports, ...), by kind, with the reason.
    pub ignored: BTreeMap<ComponentKind, (usize, &'static str)>,
    /// What the loader could not translate (or part of it), one per occurrence. Any of
    /// these makes [`classify`] decline the ontology.
    pub unsupported: Vec<LoadWarning>,
    /// Warnings that do not stop an answer, as [`ClassHierarchy::warnings`].
    pub warnings: Vec<LoadWarning>,
}

/// Which components of `ontology` are loaded, ignored or unsupported ([`AxiomReport`]).
pub fn axiom_report<A: ForIRI, O: Ontology<A>>(ontology: &O) -> AxiomReport {
    let Loaded { kb, warnings } = load(ontology);
    let mut report = AxiomReport {
        unsupported: warnings,
        warnings: kb.rule_warnings(),
        ..Default::default()
    };
    for ac in ontology.iter() {
        let kind = ac.component.kind();
        match coverage(kind) {
            Coverage::Ignored(why) => report.ignored.entry(kind).or_insert((0, why)).0 += 1,
            Coverage::Loaded => {
                *report.loaded.entry(kind).or_default() += 1;
            }
        }
    }
    report
}

/// Classify `ontology`: the named classes arranged by entailed subsumption.
///
/// Returns [`Unsupported`] if the ontology has an axiom the reasoner has no rules for.
pub fn classify<A: ForIRI, O: Ontology<A>>(ontology: &O) -> Result<ClassHierarchy<A>, Unsupported> {
    classify_with(ontology, Options::default())
}

/// [`classify`] with `options`.
pub fn classify_with<A: ForIRI, O: Ontology<A>>(
    ontology: &O,
    options: Options,
) -> Result<ClassHierarchy<A>, Unsupported> {
    classify_kb(ontology, options).map(|(_, hierarchy)| hierarchy)
}

/// Classify `ontology` and also give the property hierarchies (object and data property
/// taxonomies, inverses, and the entailed domains and ranges). The domains and ranges cost
/// subsumption tests for every property, so this is separate from [`classify`].
pub fn classify_properties<A: ForIRI, O: Ontology<A>>(
    ontology: &O,
) -> Result<(ClassHierarchy<A>, PropertyHierarchy<A>), Unsupported> {
    classify_properties_with(ontology, Options::default())
}

/// [`classify_properties`] with `options`.
pub fn classify_properties_with<A: ForIRI, O: Ontology<A>>(
    ontology: &O,
    options: Options,
) -> Result<(ClassHierarchy<A>, PropertyHierarchy<A>), Unsupported> {
    let (mut kb, classes) = classify_kb(ontology, options)?;
    let properties = PropertyHierarchy::new(&mut kb, &classes)?;
    Ok((classes, properties))
}

/// Load and classify, keeping the knowledge base.
fn classify_kb<A: ForIRI, O: Ontology<A>>(
    ontology: &O,
    options: Options,
) -> Result<(KnowledgeBase<A>, ClassHierarchy<A>), Unsupported> {
    let mut kb = load_kb(ontology, &options)?;
    kb.control().check()?;
    let classified = if classifier::is_el(&kb) {
        let classified = classifier::classify(&mut kb)?;
        kb.control().check()?;
        classified
    } else {
        match cd::classify(&mut kb)? {
            Some(taxonomy) => {
                let types = realise(&mut kb, &taxonomy)?;
                Classified::Taxonomy(taxonomy, types)
            }
            None => Classified::Inconsistent,
        }
    };

    let build = Build::<A>::new();
    let thing = build.iri(OWL_THING);
    let nothing = build.iri(OWL_NOTHING);
    let mut terms = HashMap::from([
        (thing.clone(), kb.terms.top()),
        (nothing.clone(), kb.terms.bottom()),
    ]);
    let class_ids: Vec<_> = kb.classes().map(|(c, i)| (c, i.clone())).collect();
    for (c, iri) in class_ids {
        terms.insert(iri, kb.terms.class(c));
    }
    let names = terms.iter().map(|(i, &t)| (t, i.clone())).collect();
    let (taxonomy, types) = match classified {
        Classified::Inconsistent => (None, Types::new()),
        Classified::Taxonomy(t, types) => (Some(t), types),
    };
    let individuals = kb
        .individuals()
        .filter_map(|(id, i)| match i {
            Individual::Named(iri) => Some((iri.0.clone(), id)),
            Individual::Anonymous(_) => None,
        })
        .collect();
    let hierarchy = ClassHierarchy {
        taxonomy,
        individuals,
        types,
        identities: Identities::new(&kb.abox, kb.individual_count()),
        terms,
        names,
        thing,
        nothing,
        warnings: kb.rule_warnings(),
    };
    Ok((kb, hierarchy))
}

/// The classification of an ontology: its named classes and their entailed
/// subsumption relations.
///
/// `owl:Thing` and `owl:Nothing` are always classes of the hierarchy. If the
/// ontology is inconsistent everything is entailed: [`is_subclass_of`]
/// holds for every pair, and the set queries return every other class.
///
/// [`is_subclass_of`]: ClassHierarchy::is_subclass_of
#[derive(Debug)]
pub struct ClassHierarchy<A: ForIRI> {
    /// `None` when the ontology is inconsistent.
    pub(crate) taxonomy: Option<Taxonomy<TermId>>,
    terms: HashMap<IRI<A>, TermId>,
    pub(crate) names: HashMap<TermId, IRI<A>>,
    /// The named individuals; anonymous ones are not reported.
    individuals: HashMap<IRI<A>, IndividualId>,
    /// Every individual's named classes, empty if inconsistent.
    types: Types,
    identities: Identities,
    thing: IRI<A>,
    nothing: IRI<A>,
    warnings: Vec<LoadWarning>,
}

impl<A: ForIRI> ClassHierarchy<A> {
    /// What the answers leave out, as `ComponentKind::Rule` entries whose message starts:
    ///
    /// - `rule ignored: `: a rule that Pellet cannot use either, so the answers are Pellet's
    ///   but do not reflect it;
    /// - `incomplete: `: part of a data `HasKey` left out for its size, so entailments may be
    ///   missing.
    pub fn warnings(&self) -> &[LoadWarning] {
        &self.warnings
    }

    /// Does the ontology have a model?
    pub fn is_consistent(&self) -> bool {
        self.taxonomy.is_some()
    }

    /// The classes of the ontology, with `owl:Thing` and `owl:Nothing`.
    pub fn classes(&self) -> impl Iterator<Item = &IRI<A>> {
        self.terms.keys()
    }

    /// Is the class unsatisfiable? Classes absent from the ontology are satisfiable,
    /// unless the ontology is inconsistent, when every class is.
    pub fn is_unsatisfiable(&self, class: &IRI<A>) -> bool {
        !self.is_consistent()
            || self
                .relative(class, |t, x| t.node_of(&x) == Some(t.bottom()))
                .unwrap_or(false)
    }

    /// The unsatisfiable classes, not counting `owl:Nothing`. If the ontology is inconsistent,
    /// every other class, `owl:Thing` included (agreeing with [`is_unsatisfiable`]). Pellet
    /// itself has no answer there: its `getUnsatisfiableClasses` throws
    /// `InconsistentOntologyException`, and the gold standard TSV prints only the consistent line.
    ///
    /// [`is_unsatisfiable`]: ClassHierarchy::is_unsatisfiable
    pub fn unsatisfiable(&self) -> BTreeSet<IRI<A>> {
        match &self.taxonomy {
            None => self.others(Some(&self.nothing)),
            Some(t) => {
                let bottom = t.node(t.bottom());
                bottom
                    .equivalents()
                    .iter()
                    .filter(|&x| x != bottom.name())
                    .map(|x| self.names[x].clone())
                    .collect()
            }
        }
    }

    /// Is `sub SubClassOf sup` entailed, for named classes? Classes absent
    /// from the ontology are unconstrained (below only `owl:Thing` and themselves).
    pub fn is_subclass_of(&self, sub: &IRI<A>, sup: &IRI<A>) -> bool {
        let like = |a: &IRI<A>, b: &IRI<A>| self.equivalents(a).is_some_and(|s| s.contains(b));
        sub == sup
            || *sup == self.thing
            || like(&self.thing, sup)
            || self.is_unsatisfiable(sub)
            || self.subsumers(sub, false).is_some_and(|s| s.contains(sup))
            || like(sub, sup)
    }

    /// The strict superclasses of `class`, or only the direct ones. `None`
    /// if `class` is not in the ontology. Classes equivalent to `class` are
    /// not included (see [`equivalents`](Self::equivalents)).
    pub fn subsumers(&self, class: &IRI<A>, direct: bool) -> Option<BTreeSet<IRI<A>>> {
        self.related(class, |t, x| t.flattened_supers(x, direct))
    }

    /// The strict subclasses of `class`, or only the direct ones. `None` if
    /// `class` is not in the ontology.
    pub fn subclasses(&self, class: &IRI<A>, direct: bool) -> Option<BTreeSet<IRI<A>>> {
        self.related(class, |t, x| t.flattened_subs(x, direct))
    }

    /// The classes equivalent to `class`, not including it. `None` if
    /// `class` is not in the ontology.
    pub fn equivalents(&self, class: &IRI<A>) -> Option<BTreeSet<IRI<A>>> {
        self.related(class, |t, x| t.equivalents(x))
    }

    /// The named individuals of the ontology.
    pub fn individuals(&self) -> impl Iterator<Item = &IRI<A>> {
        self.individuals.keys()
    }

    /// The named classes `individual` is an instance of, or only the direct
    /// ones (the most specific; classes equivalent to a direct type are
    /// all included). `owl:Thing` is a type of every individual. `None` if
    /// `individual` is not in the ontology. If the ontology is inconsistent
    /// every class is a type.
    pub fn types(&self, individual: &IRI<A>, direct: bool) -> Option<BTreeSet<IRI<A>>> {
        let id = self.individuals.get(individual)?;
        let Some(taxonomy) = &self.taxonomy else {
            return Some(self.others(None));
        };
        let all = &self.types[id];
        let kept: BTreeSet<_> = if direct {
            let below_another: BTreeSet<TermId> = all
                .iter()
                .flat_map(|t| taxonomy.flattened_supers(t, false))
                .collect();
            all.difference(&below_another).copied().collect()
        } else {
            all.clone()
        };
        Some(kept.iter().map(|t| self.names[t].clone()).collect())
    }

    /// The named individuals the ontology says are the same as `individual`,
    /// not including it. Only what is asserted: [`PelletReasoner::same_individuals`] also
    /// finds what cardinalities and nominals force. `None` if `individual` is not in the ontology.
    pub fn same_individuals(&self, individual: &IRI<A>) -> Option<BTreeSet<IRI<A>>> {
        let id = *self.individuals.get(individual)?;
        Some(self.named(self.identities.same_as(id)))
    }

    /// The named individuals the ontology says are different from
    /// `individual`. `None` if `individual` is not in the ontology.
    pub fn different_individuals(&self, individual: &IRI<A>) -> Option<BTreeSet<IRI<A>>> {
        let id = *self.individuals.get(individual)?;
        Some(self.named(self.identities.different_from(id)))
    }

    /// The named individuals among `ids`.
    fn named(&self, ids: Vec<IndividualId>) -> BTreeSet<IRI<A>> {
        let ids: HashSet<_> = ids.into_iter().collect();
        self.individuals
            .iter()
            .filter(|(_, id)| ids.contains(id))
            .map(|(iri, _)| iri.clone())
            .collect()
    }

    /// The named individuals that are instances of the named class `class`, or only those
    /// with it among their direct types (Pellet `getInstances`). `None` if `class` is not in
    /// the ontology. If the ontology is inconsistent every individual is an instance.
    pub fn instances(&self, class: &IRI<A>, direct: bool) -> Option<BTreeSet<IRI<A>>> {
        if *class == self.thing && !direct {
            return Some(self.individuals.keys().cloned().collect());
        }
        self.terms.get(class)?;
        if !self.is_consistent() {
            return Some(self.individuals.keys().cloned().collect());
        }
        Some(
            self.individuals
                .keys()
                .filter(|i| self.types(i, direct).is_some_and(|t| t.contains(class)))
                .cloned()
                .collect(),
        )
    }

    /// The direct instances of the class expression `term` (not a named class): Pellet puts it
    /// in the taxonomy first. If a named class is equivalent to it these are that class's direct
    /// instances; otherwise they are the instances that are not instances of a named class
    /// the expression subsumes.
    fn direct_instances_of_expression(
        &self,
        kb: &mut KnowledgeBase<A>,
        term: TermId,
    ) -> Result<BTreeSet<IRI<A>>, Unsupported> {
        let Some(taxonomy) = &self.taxonomy else {
            return Ok(self.individuals.keys().cloned().collect());
        };
        let term = kb.terms.nnf(term);
        // The named classes `term` subsumes: a set closed downwards, found top down.
        let mut below: HashSet<NodeId> = HashSet::new();
        let mut seen: HashSet<NodeId> = HashSet::new();
        let mut frontier = vec![taxonomy.top()];
        while let Some(n) = frontier.pop() {
            if n == taxonomy.bottom() || !seen.insert(n) || below.contains(&n) {
                continue;
            }
            kb.control().check()?;
            if kb.is_subclass_of(*taxonomy.node(n).name(), term)? {
                let mut stack = vec![n];
                while let Some(d) = stack.pop() {
                    if below.insert(d) {
                        stack.extend(taxonomy.node(d).subs().iter().copied());
                    }
                }
            } else {
                frontier.extend(taxonomy.node(n).subs().iter().copied());
            }
        }
        below.remove(&taxonomy.bottom());
        // A maximal member that also subsumes `term` is equivalent to it.
        for &n in &below {
            let node = taxonomy.node(n);
            if node.supers().iter().any(|s| below.contains(s)) {
                continue;
            }
            kb.control().check()?;
            if kb.is_subclass_of(term, *node.name())? {
                let name = &self.names[node.name()];
                return Ok(self.instances(name, true).unwrap_or_default());
            }
        }
        let below_terms: BTreeSet<TermId> = below
            .iter()
            .flat_map(|&n| taxonomy.node(n).equivalents().iter().copied())
            .collect();
        let all = kb.instances(term)?;
        Ok(self
            .named(all)
            .into_iter()
            .filter(|i| {
                let id = &self.individuals[i];
                self.types
                    .get(id)
                    .is_none_or(|t| t.is_disjoint(&below_terms))
            })
            .collect())
    }

    /// The hierarchy as the gold-standard-shaped result the conformance runner compares.
    pub fn to_classification(&self) -> Result<Classification, Unsupported> {
        Classification::from_tsv(&self.to_tsv()).map_err(Unsupported::new)
    }

    /// The normalised gold standard TSV (`gold-standard/PelletTsv.java`), for diffing with
    /// Pellet's. Just `consistent<TAB>false` if inconsistent.
    pub fn to_tsv(&self) -> String {
        match &self.taxonomy {
            None => "consistent\tfalse\n".to_string(),
            Some(t) => {
                let mut out = printer::tsv(t, |x| self.names[x].to_string());
                let mut types: Vec<_> = self
                    .individuals
                    .iter()
                    .flat_map(|(i, id)| {
                        self.types[id]
                            .iter()
                            .map(move |c| format!("type\t{i}\t{}", self.names[c]))
                    })
                    .collect();
                types.sort();
                for line in types {
                    out.push_str(&line);
                    out.push('\n');
                }
                out
            }
        }
    }

    /// Pellet's indented class tree, or `None` if the ontology is inconsistent.
    pub fn to_tree(&self) -> Option<String> {
        let t = self.taxonomy.as_ref()?;
        Some(printer::tree_with(t, |x| self.names[x].to_string()))
    }

    /// [`to_tree`](Self::to_tree) with each class's direct instances after it, ` - (a, b)`, as
    /// Pellet's `realize` prints it (named individuals only, sorted; Pellet's order is a hash
    /// order, and it counts anonymous individuals, which are not realised here).
    pub fn to_realized_tree(&self) -> Option<String> {
        let t = self.taxonomy.as_ref()?;
        // Each individual's direct types once, not once for each class.
        let mut direct: HashMap<IRI<A>, BTreeSet<&IRI<A>>> = HashMap::new();
        for i in self.individuals.keys() {
            for class in self.types(i, true).unwrap_or_default() {
                direct.entry(class).or_default().insert(i);
            }
        }
        let annotate = |class: &TermId| match direct.get(&self.names[class]) {
            None => String::new(),
            Some(instances) => {
                let names: Vec<_> = instances.iter().map(|i| i.to_string()).collect();
                format!(" - ({})", names.join(", "))
            }
        };
        Some(printer::tree_annotated(
            t,
            |x| self.names[x].to_string(),
            annotate,
        ))
    }

    /// Every class but `except`.
    fn others(&self, except: Option<&IRI<A>>) -> BTreeSet<IRI<A>> {
        self.terms
            .keys()
            .filter(|&c| Some(c) != except)
            .cloned()
            .collect()
    }

    fn relative<T>(
        &self,
        class: &IRI<A>,
        f: impl FnOnce(&Taxonomy<TermId>, TermId) -> T,
    ) -> Option<T> {
        Some(f(self.taxonomy.as_ref()?, *self.terms.get(class)?))
    }

    /// Run a taxonomy query for `class` and name the resulting terms.
    fn related(
        &self,
        class: &IRI<A>,
        f: impl FnOnce(&Taxonomy<TermId>, &TermId) -> BTreeSet<TermId>,
    ) -> Option<BTreeSet<IRI<A>>> {
        let term = self.terms.get(class)?;
        match &self.taxonomy {
            None => Some(self.others(Some(class))),
            Some(t) => Some(f(t, term).iter().map(|x| self.names[x].clone()).collect()),
        }
    }
}

/// The knowledge base and classification of a [`PelletReasoner`], for the individual queries.
struct Abox<'a, A: ForIRI> {
    hierarchy: &'a ClassHierarchy<A>,
    kb: &'a mut KnowledgeBase<A>,
}

/// How the last query got its classification (see [`PelletReasoner::last_refresh`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refresh {
    /// The ontology was classified from scratch.
    Reclassified,
    /// The changes since the last classification have no logical content (annotations,
    /// metadata, a declared datatype, or a change undone), so the earlier result was kept.
    Reused,
}

/// A stateful reasoner over an ontology it owns, with a buffering add/remove API.
///
/// [`insert`](Self::insert) and [`remove`](Self::remove) only edit the ontology and note what
/// changed (Pellet's `OWLReasoner` buffered mode: `BUFFERING` plus `flush`); the next query, or
/// [`flush`](Self::flush), brings the classification up to date, once for any number of
/// changes. What is reused is deliberately modest: see `docs/architecture.md` section 19.
/// A change set whose net effect is only components the loader ignores
/// ([`crate::kb::load::coverage`]) keeps the earlier classification; anything else is
/// classified again from scratch, so the result is always what [`classify`] gives for the
/// current ontology.
///
/// A query that fails ([`Unsupported`], including a timeout from [`Options`]) changes nothing:
/// the changes stay pending and the next query tries again.
///
/// A class expression of a query does not make a role simple, as in Pellet: a number
/// restriction over a transitive role is not declined but tested against the transitive role.
/// That is outside OWL 2 DL, so nothing guarantees such an answer is complete or that the test
/// ends without [`Options::timeout`].
#[derive(Debug)]
pub struct PelletReasoner<A: ForIRI> {
    ontology: SetOntology<A>,
    /// The classification of the ontology as it was when `baseline` was empty.
    hierarchy: Option<ClassHierarchy<A>>,
    /// The knowledge base `hierarchy` was made from, which the individual queries ask.
    kb: Option<KnowledgeBase<A>>,
    /// Each component touched since then, with whether it was in the ontology at that time.
    baseline: HashMap<AnnotatedComponent<A>, bool>,
    options: Options,
    last_refresh: Option<Refresh>,
}

impl<A: ForIRI> Default for PelletReasoner<A> {
    fn default() -> Self {
        Self::new(SetOntology::default())
    }
}

impl<A: ForIRI> PelletReasoner<A> {
    /// A reasoner over `ontology`; nothing is classified until asked.
    pub fn new(ontology: SetOntology<A>) -> Self {
        Self::with_options(ontology, Options::default())
    }

    /// A reasoner whose classifications use `options` (caching, timeout, interrupt, monitor;
    /// the timeout covers each classification separately).
    pub fn with_options(ontology: SetOntology<A>, options: Options) -> Self {
        Self {
            ontology,
            hierarchy: None,
            kb: None,
            baseline: HashMap::new(),
            options,
            last_refresh: None,
        }
    }

    /// Replace the options used by later classifications. The current classification was made
    /// with the old ones (a timeout, `cd_classification`, ...), so it is dropped and the next
    /// query classifies again.
    pub fn set_options(&mut self, options: Options) {
        self.options = options;
        self.hierarchy = None;
        self.kb = None;
    }

    /// The ontology as it stands, including changes not yet classified.
    pub fn ontology(&self) -> &SetOntology<A> {
        &self.ontology
    }

    /// Add an axiom; returns whether it was new.
    pub fn insert(&mut self, axiom: impl Into<AnnotatedComponent<A>>) -> bool {
        let axiom = axiom.into();
        self.baseline
            .entry(axiom.clone())
            .or_insert_with(|| self.ontology.i().contains(&axiom));
        self.ontology.insert(axiom)
    }

    /// Remove an axiom; returns whether it was present.
    pub fn remove(&mut self, axiom: &AnnotatedComponent<A>) -> bool {
        self.baseline
            .entry(axiom.clone())
            .or_insert_with(|| self.ontology.i().contains(axiom));
        self.ontology.remove(axiom)
    }

    /// The components that differ from the last classification: added or removed, not counting
    /// those added and removed again.
    fn net_changes(&self) -> impl Iterator<Item = &AnnotatedComponent<A>> {
        self.baseline
            .iter()
            .filter(|(ax, &was)| self.ontology.i().contains(ax) != was)
            .map(|(ax, _)| ax)
    }

    /// How many components have been added or removed since the last classification.
    pub fn pending_changes(&self) -> usize {
        self.net_changes().count()
    }

    /// Is the classification out of date?
    pub fn is_dirty(&self) -> bool {
        self.hierarchy.is_none() || self.pending_changes() > 0
    }

    /// How the latest successful query got its classification, `None` before the first.
    pub fn last_refresh(&self) -> Option<Refresh> {
        self.last_refresh
    }

    /// Bring the classification up to date with every change so far.
    pub fn flush(&mut self) -> Result<(), Unsupported> {
        self.hierarchy().map(|_| ())
    }

    /// The classification of the current ontology, computed if out of date.
    /// A failure to classify (non-EL input, a timeout) is not cached.
    pub fn hierarchy(&mut self) -> Result<&ClassHierarchy<A>, Unsupported> {
        let inert = self.hierarchy.is_some()
            && self
                .net_changes()
                .all(|ax| matches!(coverage(ax.component.kind()), Coverage::Ignored(_)));
        if !inert {
            let (kb, hierarchy) = classify_kb(&self.ontology, self.options.clone())?;
            (self.kb, self.hierarchy) = (Some(kb), Some(hierarchy));
        }
        self.baseline.clear();
        self.last_refresh = Some(if inert {
            Refresh::Reused
        } else {
            Refresh::Reclassified
        });
        Ok(self.hierarchy.as_ref().expect("set just above or kept"))
    }

    /// What the answers for the current ontology leave out ([`ClassHierarchy::warnings`]);
    /// classifies first if out of date.
    pub fn warnings(&mut self) -> Result<&[LoadWarning], Unsupported> {
        Ok(self.hierarchy()?.warnings())
    }

    /// Does the ontology have a model?
    pub fn is_consistent(&mut self) -> Result<bool, Unsupported> {
        Ok(self.hierarchy()?.is_consistent())
    }

    /// Is `sub SubClassOf sup` entailed, for named classes?
    pub fn is_subclass_of(&mut self, sub: &IRI<A>, sup: &IRI<A>) -> Result<bool, Unsupported> {
        Ok(self.hierarchy()?.is_subclass_of(sub, sup))
    }

    /// One justification of `entailment` (see [`explain`]), or `None` if the
    /// ontology does not entail it.
    pub fn explain(
        &self,
        entailment: &Entailment<A>,
        options: Options,
    ) -> Result<Option<Justification<A>>, Unsupported> {
        explain(&self.ontology, entailment, options)
    }

    /// Every justification of `entailment`, or the first `max` found (see
    /// [`explain_all`](crate::explain_all)).
    pub fn explain_all(
        &self,
        entailment: &Entailment<A>,
        max: Option<usize>,
        options: Options,
    ) -> Result<Explanations<A>, Unsupported> {
        explain_all(&self.ontology, entailment, max, options)
    }

    /// The strict superclasses of `class` (see [`ClassHierarchy::subsumers`]).
    pub fn subsumers(
        &mut self,
        class: &IRI<A>,
        direct: bool,
    ) -> Result<Option<BTreeSet<IRI<A>>>, Unsupported> {
        Ok(self.hierarchy()?.subsumers(class, direct))
    }

    /// The classification and knowledge base, brought up to date, with the clock of
    /// [`Options::timeout`] restarted for the query that follows. The knowledge base has the
    /// reasoner's options ([`Self::set_options`] drops it), and keeps what earlier queries
    /// prepared: the completed ABox, the concept cache.
    fn abox(&mut self) -> Result<Abox<'_, A>, Unsupported> {
        self.hierarchy()?;
        let kb = self.kb.as_mut().expect("set with the hierarchy");
        kb.restart_clock();
        Ok(Abox {
            hierarchy: self.hierarchy.as_ref().expect("just made"),
            kb,
        })
    }

    /// The named classes `individual` is an instance of, or only the direct ones (see
    /// [`ClassHierarchy::types`]). `None` if the ontology has no such individual.
    pub fn types(
        &mut self,
        individual: &IRI<A>,
        direct: bool,
    ) -> Result<Option<BTreeSet<IRI<A>>>, Unsupported> {
        Ok(self.hierarchy()?.types(individual, direct))
    }

    /// The named individuals that are instances of `class` (Pellet `getInstances`), or only
    /// the direct instances (those with `class` among their most specific types). Every
    /// individual if the ontology is inconsistent. The direct instances of a class expression
    /// are those that are not instances of a named class it subsumes, or of the named class
    /// it is equivalent to when there is one (Pellet classifies the expression first).
    pub fn instances(
        &mut self,
        class: &ClassExpression<A>,
        direct: bool,
    ) -> Result<BTreeSet<IRI<A>>, Unsupported> {
        let Abox { hierarchy, kb } = self.abox()?;
        if let ClassExpression::Class(c) = class {
            if let Some(found) = hierarchy.instances(&c.0, direct) {
                return Ok(found);
            }
        }
        let term = class_term(kb, class).map_err(Unsupported::new)?;
        if direct {
            return hierarchy.direct_instances_of_expression(kb, term);
        }
        let found = kb.instances(term)?;
        Ok(hierarchy.named(found))
    }

    /// Is `individual : class` entailed? `None` if the ontology has no such individual.
    pub fn is_instance_of(
        &mut self,
        individual: &IRI<A>,
        class: &ClassExpression<A>,
    ) -> Result<Option<bool>, Unsupported> {
        let Abox { hierarchy, kb } = self.abox()?;
        let Some(&i) = hierarchy.individuals.get(individual) else {
            return Ok(None);
        };
        let term = class_term(kb, class).map_err(Unsupported::new)?;
        kb.is_instance_of(i, term).map(Some)
    }

    /// The named individuals entailed to be the same as `individual` (not including it), which
    /// takes cardinalities and nominals into account, unlike
    /// [`ClassHierarchy::same_individuals`]. `None` if the ontology has no such individual.
    pub fn same_individuals(
        &mut self,
        individual: &IRI<A>,
    ) -> Result<Option<BTreeSet<IRI<A>>>, Unsupported> {
        self.related_individuals(individual, KnowledgeBase::same_individuals)
    }

    /// The named individuals entailed to be different from `individual`.
    pub fn different_individuals(
        &mut self,
        individual: &IRI<A>,
    ) -> Result<Option<BTreeSet<IRI<A>>>, Unsupported> {
        self.related_individuals(individual, KnowledgeBase::different_individuals)
    }

    /// The named individuals `query` finds for `individual`, `None` if there is no such one.
    fn related_individuals(
        &mut self,
        individual: &IRI<A>,
        query: impl FnOnce(
            &mut KnowledgeBase<A>,
            IndividualId,
        ) -> Result<Vec<IndividualId>, Unsupported>,
    ) -> Result<Option<BTreeSet<IRI<A>>>, Unsupported> {
        let Abox { hierarchy, kb } = self.abox()?;
        let Some(&i) = hierarchy.individuals.get(individual) else {
            return Ok(None);
        };
        Ok(Some(hierarchy.named(query(kb, i)?)))
    }

    /// Are the named individuals entailed to be the same? `None` if either is not in the
    /// ontology.
    pub fn is_same_individual(
        &mut self,
        a: &IRI<A>,
        b: &IRI<A>,
    ) -> Result<Option<bool>, Unsupported> {
        self.individual_pair(a, b, KnowledgeBase::is_same_individual)
    }

    /// Are the named individuals entailed to be different? `None` if either is not in the
    /// ontology.
    pub fn is_different_individual(
        &mut self,
        a: &IRI<A>,
        b: &IRI<A>,
    ) -> Result<Option<bool>, Unsupported> {
        self.individual_pair(a, b, KnowledgeBase::is_different_individual)
    }

    fn individual_pair(
        &mut self,
        a: &IRI<A>,
        b: &IRI<A>,
        query: impl FnOnce(
            &mut KnowledgeBase<A>,
            IndividualId,
            IndividualId,
        ) -> Result<bool, Unsupported>,
    ) -> Result<Option<bool>, Unsupported> {
        let Abox { hierarchy, kb } = self.abox()?;
        let (Some(&a), Some(&b)) = (hierarchy.individuals.get(a), hierarchy.individuals.get(b))
        else {
            return Ok(None);
        };
        query(kb, a, b).map(Some)
    }

    /// The named individuals `v` with `property(individual, v)` entailed (Pellet
    /// `getObjectPropertyValues`): sub-properties, inverses, chains and transitivity count.
    /// `None` if the ontology has no such individual or object property. For data properties see
    /// [`PelletReasoner::data_property_values`].
    pub fn property_values(
        &mut self,
        individual: &IRI<A>,
        property: &ObjectPropertyExpression<A>,
    ) -> Result<Option<BTreeSet<IRI<A>>>, Unsupported> {
        let Abox { hierarchy, kb } = self.abox()?;
        let (Some(&i), Some(role)) = (hierarchy.individuals.get(individual), role_of(kb, property))
        else {
            return Ok(None);
        };
        Ok(Some(hierarchy.named(kb.property_values(role, i)?)))
    }

    /// The literals `v` with `property(individual, v)` entailed for the data property (Pellet
    /// `getDataPropertyValues`): sub-properties and class axioms such as `DataHasValue` count, not
    /// only assertions. Only literals the ontology mentions are listed. `None` if the ontology has
    /// no such individual or data property.
    pub fn data_property_values(
        &mut self,
        individual: &IRI<A>,
        property: &DataProperty<A>,
    ) -> Result<Option<BTreeSet<OwlLiteral<A>>>, Unsupported> {
        let Abox { hierarchy, kb } = self.abox()?;
        let (Some(&i), Some(role)) = (
            hierarchy.individuals.get(individual),
            kb.role_named(property.0.as_ref())
                .filter(|&r| kb.is_data_role(r)),
        ) else {
            return Ok(None);
        };
        let values = kb.data_property_values(RoleExpr::Named(role), i)?;
        let build = Build::<A>::new();
        Ok(Some(
            values.iter().map(|l| owl_literal(kb, &build, l)).collect(),
        ))
    }

    /// Is `property(individual, value)` entailed for named individuals? `None` if the ontology
    /// has no such individuals or property.
    pub fn has_property_value(
        &mut self,
        individual: &IRI<A>,
        property: &ObjectPropertyExpression<A>,
        value: &IRI<A>,
    ) -> Result<Option<bool>, Unsupported> {
        let Abox { hierarchy, kb } = self.abox()?;
        let (Some(&i), Some(&v), Some(role)) = (
            hierarchy.individuals.get(individual),
            hierarchy.individuals.get(value),
            role_of(kb, property),
        ) else {
            return Ok(None);
        };
        kb.has_property_value(role, i, v).map(Some)
    }

    /// What Pellet's individual queries answer, as the gold standard TSV of
    /// `gold-standard/AboxTsv.java` (direct types, direct instances of each class, same and
    /// different individuals, object and data property values; named individuals only), for diffing
    /// with Pellet's. Just `consistent<TAB>false` if inconsistent. A tableau run for each pair of
    /// individuals and property, so for small ontologies.
    pub fn individuals_tsv(&mut self) -> Result<String, Unsupported> {
        let Abox { hierarchy, kb } = self.abox()?;
        if !hierarchy.is_consistent() {
            return Ok("consistent\tfalse\n".into());
        }
        let ids: Vec<_> = hierarchy.individuals.iter().collect();
        let roles: Vec<_> = kb
            .roles()
            .filter(|&(r, _)| !kb.is_data_role(r))
            .map(|(r, iri)| (RoleExpr::Named(r), iri.clone()))
            .collect();
        let data_roles: Vec<_> = kb
            .roles()
            .filter(|&(r, _)| kb.is_data_role(r))
            .map(|(r, iri)| (RoleExpr::Named(r), iri.clone()))
            .collect();
        let (mut dtype, mut dinst, mut same, mut diff, mut value, mut dvalue) =
            (vec![], vec![], vec![], vec![], vec![], vec![]);
        for &(i, &id) in &ids {
            for t in hierarchy.types(i, true).unwrap_or_default() {
                dtype.push(format!("dtype\t{i}\t{t}"));
            }
            for (role, p) in &data_roles {
                for l in kb.data_property_values(*role, id)? {
                    // Language tag, else datatype (`xsd:string` for a plain literal too, `number`
                    // for the numeric ones: Pellet names `-1` as an integer or a decimal by
                    // what the range of the node was, and they are one value).
                    let kind = match (l.lang.is_empty(), kb.datatypes.iri(l.datatype)) {
                        (false, _) => format!("@{}", l.lang),
                        (true, Some(RDF_PLAIN_LITERAL) | None) => XSD_STRING.to_string(),
                        (true, Some(d)) if is_numeric(d) => "number".to_string(),
                        (true, Some(d)) => d.to_string(),
                    };
                    dvalue.push(format!("dvalue\t{i}\t{p}\t{}\t{kind}", l.lexical));
                }
            }
            for &(j, &other) in &ids {
                if id != other && kb.is_same_individual(id, other)? {
                    same.push(format!("same\t{i}\t{j}"));
                }
                if kb.is_different_individual(id, other)? {
                    diff.push(format!("diff\t{i}\t{j}"));
                }
                for (role, p) in &roles {
                    if kb.has_property_value(*role, id, other)? {
                        value.push(format!("value\t{i}\t{p}\t{j}"));
                    }
                }
            }
        }
        for c in hierarchy.classes().filter(|&c| *c != hierarchy.nothing) {
            for i in hierarchy.instances(c, true).unwrap_or_default() {
                dinst.push(format!("dinst\t{c}\t{i}"));
            }
        }
        let mut out = String::from("consistent\ttrue\n");
        for mut lines in [dtype, dinst, same, diff, value, dvalue] {
            lines.sort();
            for line in lines {
                out.push_str(&line);
                out.push('\n');
            }
        }
        Ok(out)
    }
}

/// Is `iri` `xsd:decimal` or a datatype derived from it (`xsd:integer`, `xsd:byte`, ...)?
fn is_numeric(iri: &str) -> bool {
    iri.strip_prefix("http://www.w3.org/2001/XMLSchema#")
        .is_some_and(|local| {
            matches!(local, "decimal" | "integer")
                || DERIVED_INTEGERS.iter().any(|&(name, ..)| name == local)
        })
}

/// A literal of the knowledge base as a horned-owl literal (the inverse of the loader's).
fn owl_literal<A: ForIRI>(kb: &KnowledgeBase<A>, build: &Build<A>, l: &Literal) -> OwlLiteral<A> {
    let datatype = kb.datatypes.iri(l.datatype).unwrap_or(XSD_STRING);
    let literal = l.lexical.to_string();
    if datatype == XSD_STRING {
        OwlLiteral::Simple { literal }
    } else if datatype == RDF_PLAIN_LITERAL {
        if l.lang.is_empty() {
            OwlLiteral::Datatype {
                literal: format!("{literal}@"),
                datatype_iri: build.iri(datatype),
            }
        } else {
            OwlLiteral::Language {
                literal,
                lang: l.lang.to_string(),
            }
        }
    } else {
        OwlLiteral::Datatype {
            literal,
            datatype_iri: build.iri(datatype),
        }
    }
}

/// The role of `property`, if the ontology has that object property.
fn role_of<A: ForIRI>(
    kb: &KnowledgeBase<A>,
    property: &ObjectPropertyExpression<A>,
) -> Option<RoleExpr> {
    let (iri, inverse) = match property {
        ObjectPropertyExpression::ObjectProperty(p) => (&p.0, false),
        ObjectPropertyExpression::InverseObjectProperty(p) => (&p.0, true),
    };
    let role = RoleExpr::Named(kb.role_named(iri.as_ref())?);
    Some(if inverse { role.inverse() } else { role })
}

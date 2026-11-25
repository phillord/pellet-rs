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

use std::collections::{BTreeSet, HashMap};

use horned_owl::model::{AnnotatedComponent, Build, ForIRI, Individual, Kinded, IRI};
use horned_owl::model::{MutableOntology, Ontology};
use horned_owl::ontology::set::SetOntology;

use crate::el::classifier::{self, Classified, Types};
use crate::explanation::{explain, explain_all, Entailment, Explanations, Justification};
use crate::expressivity::{self, Expressivity};
use crate::kb::abox::Identities;
use crate::kb::load::{coverage, load, Coverage, LoadWarning, Loaded};
use crate::kb::KnowledgeBase;
use crate::options::Options;
use crate::properties::PropertyHierarchy;
use crate::reasoner::{Classification, Unsupported, OWL_NOTHING, OWL_THING};
use crate::taxonomy::{cd, printer, Taxonomy};
use crate::terms::{IndividualId, TermId};

/// The expressivity of `ontology` (Pellet's `KnowledgeBase.getExpressivity`), and the axioms
/// the loader left out, which the flags do not cover.
pub fn expressivity<A: ForIRI, O: Ontology<A>>(ontology: &O) -> (Expressivity, Vec<LoadWarning>) {
    let Loaded { mut kb, warnings } = load(ontology);
    (expressivity::expressivity(&mut kb), warnings)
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
    let loaded = load(ontology);
    if let Some(w) = loaded.warnings.first() {
        return Err(Unsupported::new(format!("{:?}: {}", w.kind, w.message)));
    }
    let mut kb = loaded.kb;
    kb.set_options(options);
    kb.control().check()?;
    let classified = if classifier::is_el(&kb) {
        let classified = classifier::classify(&mut kb).map_err(|e| Unsupported::new(e.0))?;
        kb.control().check()?;
        classified
    } else {
        match cd::classify(&mut kb)? {
            Some(taxonomy) => Classified::Taxonomy(taxonomy, Types::new()),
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
}

impl<A: ForIRI> ClassHierarchy<A> {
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
        sub == sup
            || *sup == self.thing
            || self.is_unsatisfiable(sub)
            || self.subsumers(sub, false).is_some_and(|s| s.contains(sup))
            || self.equivalents(sub).is_some_and(|s| s.contains(sup))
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
    /// not including it. `None` if `individual` is not in the ontology.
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

    fn named(&self, ids: Vec<IndividualId>) -> BTreeSet<IRI<A>> {
        self.individuals
            .iter()
            .filter(|(_, id)| ids.contains(id))
            .map(|(iri, _)| iri.clone())
            .collect()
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
#[derive(Debug)]
pub struct PelletReasoner<A: ForIRI> {
    ontology: SetOntology<A>,
    /// The classification of the ontology as it was when `baseline` was empty.
    hierarchy: Option<ClassHierarchy<A>>,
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
            self.hierarchy = Some(classify_with(&self.ontology, self.options.clone())?);
        }
        self.baseline.clear();
        self.last_refresh = Some(if inert {
            Refresh::Reused
        } else {
            Refresh::Reclassified
        });
        Ok(self.hierarchy.as_ref().expect("set just above or kept"))
    }

    /// Does the ontology have a model?
    pub fn is_consistent(&mut self) -> Result<bool, Unsupported> {
        Ok(self.hierarchy()?.is_consistent())
    }

    /// Is `sub SubClassOf sup` entailed, for named classes?
    pub fn is_subclass_of(&mut self, sub: &IRI<A>, sup: &IRI<A>) -> Result<bool, Unsupported> {
        Ok(self.hierarchy()?.is_subclass_of(sub, sup))
    }

    /// One justification of `entailment` (see [`crate::explanation`]), or `None` if the
    /// ontology does not entail it.
    pub fn explain(
        &self,
        entailment: &Entailment<A>,
        options: Options,
    ) -> Result<Option<Justification<A>>, Unsupported> {
        explain(&self.ontology, entailment, options)
    }

    /// Every justification of `entailment`, or the first `max` found.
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
}

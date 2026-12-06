//! Unstable, not part of the public API: it may change in any release (see the crate docs).
//!
//! The reasoner interface used by the conformance runner, and the result model
//! shared with the Pellet gold standard.
//!
//! [`Classification`] mirrors the TSV printed by `gold-standard/PelletTsv.java`, so an
//! gold standard result and a pellet-rs result compare with `==`.

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::fmt;
use std::sync::atomic::{AtomicU64, Ordering};

use horned_owl::model::{Build, Individual, RcStr};
use horned_owl::ontology::set::SetOntology;

use crate::api;
use crate::el::classifier;
use crate::kb::load::load_kb;
use crate::kb::KnowledgeBase;
use crate::options::{Interrupt, Interruption, Options};
use crate::tbox::Axiom;
use crate::terms::{IndividualId, RoleExpr, TermId};

pub const OWL_THING: &str = "http://www.w3.org/2002/07/owl#Thing";
pub const OWL_NOTHING: &str = "http://www.w3.org/2002/07/owl#Nothing";

/// The ontology type reasoners are given (the corpus loaders produce this).
pub type Ontology = SetOntology<RcStr>;

/// Everything the gold standard reports about one ontology. Class and individual
/// names are full IRIs.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Classification {
    pub consistent: bool,
    /// Unsatisfiable named classes (excluding `owl:Nothing`).
    pub unsat: BTreeSet<String>,
    /// Entailed `(sub, super)` named-class pairs, `sub != super`, `sub` satisfiable,
    /// including `owl:Thing` and both directions of equivalences.
    pub subs: BTreeSet<(String, String)>,
    /// Entailed `(individual, class)` named types, including `owl:Thing`.
    pub types: BTreeSet<(String, String)>,
}

impl Classification {
    /// Parse the gold standard TSV, which must have a `consistent` line (an inconsistent
    /// ontology has only that line), so an empty or truncated file is an error.
    pub fn from_tsv(text: &str) -> Result<Self, String> {
        let mut c = Self::default();
        let mut seen = false;
        for (n, line) in text.lines().enumerate().filter(|(_, l)| !l.is_empty()) {
            let f: Vec<&str> = line.split('\t').collect();
            let pair = || (f[1].to_string(), f[2].to_string());
            match (f[0], f.len()) {
                ("consistent", 2) => {
                    seen = true;
                    c.consistent = f[1] == "true";
                }
                ("unsat", 2) => {
                    c.unsat.insert(f[1].to_string());
                }
                ("sub", 3) => {
                    c.subs.insert(pair());
                }
                ("type", 3) => {
                    c.types.insert(pair());
                }
                _ => return Err(format!("line {}: bad TSV record {line:?}", n + 1)),
            }
        }
        if !seen {
            return Err("no `consistent` line".into());
        }
        Ok(c)
    }

    /// Is `sub SubClassOf sup` entailed, for named classes?
    pub fn entails_subclass(&self, sub: &str, sup: &str) -> bool {
        !self.consistent
            || sub == sup
            || sup == OWL_THING
            || sub == OWL_NOTHING
            || self.unsat.contains(sub)
            || self.subs.contains(&(sub.to_string(), sup.to_string()))
    }

    /// Is `individual : class` entailed, for a named individual and class?
    pub fn entails_type(&self, individual: &str, class: &str) -> bool {
        !self.consistent
            || class == OWL_THING
            || self
                .types
                .contains(&(individual.to_string(), class.to_string()))
    }

    /// Human-readable differences from `expected` (at most `limit` lines).
    pub fn diff(&self, expected: &Self, limit: usize) -> Vec<String> {
        let mut out = Vec::new();
        if self.consistent != expected.consistent {
            out.push(format!(
                "consistent: got {}, expected {}",
                self.consistent, expected.consistent
            ));
        }
        fn section<T: Ord + fmt::Debug>(
            out: &mut Vec<String>,
            name: &str,
            got: &BTreeSet<T>,
            want: &BTreeSet<T>,
        ) {
            for x in want.difference(got) {
                out.push(format!("{name}: missing {x:?}"));
            }
            for x in got.difference(want) {
                out.push(format!("{name}: unexpected {x:?}"));
            }
        }
        section(&mut out, "unsat", &self.unsat, &expected.unsat);
        section(&mut out, "sub", &self.subs, &expected.subs);
        section(&mut out, "type", &self.types, &expected.types);
        let total = out.len();
        out.truncate(limit);
        if total > limit {
            out.push(format!("... and {} more differences", total - limit));
        }
        out
    }
}

/// The reasoner cannot handle this ontology (for example an axiom outside its profile).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unsupported(pub String, pub Option<Interruption>);

impl Unsupported {
    pub fn new(message: impl Into<String>) -> Self {
        Unsupported(message.into(), None)
    }

    /// Set if the run was stopped (by the timeout, the interrupt or the monitor) rather than
    /// declined: the ontology may well be supported, given more time.
    pub fn interruption(&self) -> Option<Interruption> {
        self.1
    }
}

impl From<Interruption> for Unsupported {
    fn from(why: Interruption) -> Self {
        Unsupported(format!("run {why}"), Some(why))
    }
}

impl fmt::Display for Unsupported {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.1 {
            Some(_) => f.write_str(&self.0),
            None => write!(f, "unsupported: {}", self.0),
        }
    }
}

impl std::error::Error for Unsupported {}

/// What the conformance runner drives. One call classifies one ontology.
pub trait Reasoner {
    fn name(&self) -> &str;
    fn classify(&mut self, ontology: &Ontology) -> Result<Classification, Unsupported>;

    /// A handle that stops this reasoner's runs from another thread, if it has one. A harness
    /// that abandons a run at its time limit triggers it so the abandoned thread ends.
    fn interrupt_handle(&self) -> Option<Interrupt> {
        None
    }

    /// Is the ontology consistent? Defaults to the classification's verdict.
    fn is_consistent(&mut self, ontology: &Ontology) -> Result<bool, Unsupported> {
        self.classify(ontology).map(|c| c.consistent)
    }

    /// Does the ontology entail `sub SubClassOf sup`, for class IRIs? Defaults to reading the
    /// classification.
    fn is_subclass_of(
        &mut self,
        ontology: &Ontology,
        sub: &str,
        sup: &str,
    ) -> Result<bool, Unsupported> {
        self.classify(ontology)
            .map(|c| c.entails_subclass(sub, sup))
    }

    /// Does the ontology entail `individual : class`, for a named individual and class IRIs?
    /// Defaults to reading the classification.
    fn is_instance_of(
        &mut self,
        ontology: &Ontology,
        individual: &str,
        class: &str,
    ) -> Result<bool, Unsupported> {
        self.classify(ontology)
            .map(|c| c.entails_type(individual, class))
    }

    /// Is the class IRI unsatisfiable (every class is, in an inconsistent ontology)?
    fn is_unsatisfiable(&mut self, ontology: &Ontology, class: &str) -> Result<bool, Unsupported> {
        self.classify(ontology)
            .map(|c| !c.consistent || c.unsat.contains(class))
    }

    /// The named individuals that are instances of the class IRI (Pellet `getInstances`).
    /// Defaults to reading the classification; an inconsistent ontology has no answer there.
    fn instances(
        &mut self,
        ontology: &Ontology,
        class: &str,
    ) -> Result<BTreeSet<String>, Unsupported> {
        let c = self.classify(ontology)?;
        if !c.consistent {
            return Err(Unsupported::new(
                "an inconsistent ontology: every individual",
            ));
        }
        let mut found: BTreeSet<String> = c
            .types
            .iter()
            .filter(|(_, t)| t == class)
            .map(|(i, _)| i.clone())
            .collect();
        if class == OWL_THING {
            found.extend(c.types.iter().map(|(i, _)| i.clone()));
        }
        Ok(found)
    }

    /// Does the ontology entail that the named individuals `a` and `b` are the same? A reasoner
    /// that only classifies cannot say.
    fn is_same_individual(
        &mut self,
        _ontology: &Ontology,
        _a: &str,
        _b: &str,
    ) -> Result<bool, Unsupported> {
        Err(Unsupported::new("same-individual queries"))
    }

    /// Does the ontology entail that the named individuals `a` and `b` are different?
    fn is_different_individual(
        &mut self,
        _ontology: &Ontology,
        _a: &str,
        _b: &str,
    ) -> Result<bool, Unsupported> {
        Err(Unsupported::new("different-individual queries"))
    }

    /// Does the ontology entail the object property assertion `property(individual, value)`,
    /// for named individuals and an object property IRI?
    fn has_object_property_value(
        &mut self,
        _ontology: &Ontology,
        _individual: &str,
        _property: &str,
        _value: &str,
    ) -> Result<bool, Unsupported> {
        Err(Unsupported::new("object property value queries"))
    }
}

/// The empty reasoner: reports every ontology consistent with no inferences.
/// It lets the conformance runner run end to end before any reasoning exists.
#[derive(Debug, Default)]
pub struct NullReasoner;

impl Reasoner for NullReasoner {
    fn name(&self) -> &str {
        "null"
    }

    fn classify(&mut self, _ontology: &Ontology) -> Result<Classification, Unsupported> {
        Ok(Classification {
            consistent: true,
            ..Classification::default()
        })
    }
}

/// pellet-rs as the conformance runner's [`Reasoner`]: [`api::classify`]
/// with the hierarchy printed as the gold standard TSV and parsed back, so the result
/// is exactly what `gold-standard/PelletTsv.java` would print. Classification is EL only. The
/// consistency and subsumption queries use the EL classifier where it accepts the ontology and
/// otherwise the DL tableau ([`KnowledgeBase`]), which is [`Unsupported`] for what it has no
/// rules for (datatype ranges, ...) or for any axiom the loader skipped.
///
/// The last premise asked about is kept (per thread, as its knowledge base holds `Rc`s, so
/// the adapter stays `Send`), so that the many probes of one premise load it once.
#[derive(Debug)]
pub struct GoldStandardAdapter {
    /// Used for the classification and for the tableau fallback.
    pub options: Options,
    /// Names this adapter's entry in [`PREMISE`].
    id: u64,
}

impl Default for GoldStandardAdapter {
    fn default() -> Self {
        static NEXT_ID: AtomicU64 = AtomicU64::new(0);
        GoldStandardAdapter {
            options: Options::default(),
            id: NEXT_ID.fetch_add(1, Ordering::Relaxed),
        }
    }
}

thread_local! {
    /// The premise last asked about on this thread, and the id of the adapter that asked.
    static PREMISE: RefCell<Option<(u64, PremiseCache)>> = const { RefCell::new(None) };
}

/// What [`GoldStandardAdapter`] keeps for one premise: the loaded knowledge base (or why it
/// could not be loaded) and, once an EL ontology has been classified, its classification.
#[derive(Debug)]
struct PremiseCache {
    /// [`fingerprint`] of the premise (not a clone of it: that would share its `Rc`s).
    ontology: u64,
    /// `Debug` of the options the knowledge base was loaded with (`Options` has no `Eq`).
    options: String,
    kb: Result<KnowledgeBase<RcStr>, Unsupported>,
    classification: Option<Result<Classification, Unsupported>>,
}

/// Load `ontology` for the tableau, refusing it if the loader left anything out.
fn tableau_kb(ontology: &Ontology, options: &Options) -> Result<KnowledgeBase<RcStr>, Unsupported> {
    load_kb(ontology, options)
}

/// The term of the class named `iri`; a class the ontology does not mention is a fresh name.
fn class_term(kb: &mut KnowledgeBase<RcStr>, iri: &str) -> TermId {
    match iri {
        OWL_THING => kb.terms.top(),
        OWL_NOTHING => kb.terms.bottom(),
        _ => {
            let c = kb.class(&Build::new_rc().iri(iri));
            kb.terms.class(c)
        }
    }
}

/// The id of the named individual `iri`; one the ontology does not mention is a fresh individual.
fn individual_id(kb: &mut KnowledgeBase<RcStr>, iri: &str) -> IndividualId {
    kb.individual(&Individual::Named(Build::new_rc().named_individual(iri)))
}

/// A 64-bit hash of the axioms of `ontology`, independent of their order, to tell one premise
/// from another.
fn fingerprint(ontology: &Ontology) -> u64 {
    use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher};
    let hasher = BuildHasherDefault::<DefaultHasher>::default();
    ontology
        .iter()
        .map(|c| hasher.hash_one(c))
        .fold(0u64, |acc, h| acc.wrapping_add(h))
}

impl GoldStandardAdapter {
    /// Run `f` on the cache for `ontology`, loading it if the last premise on this thread was
    /// another one (or the options changed). The clock of the knowledge base is restarted
    /// for the query.
    fn with_premise<R>(&self, ontology: &Ontology, f: impl FnOnce(&mut PremiseCache) -> R) -> R {
        let options = format!("{:?}", self.options);
        let print = fingerprint(ontology);
        PREMISE.with_borrow_mut(|slot| {
            let fresh = slot.as_ref().is_none_or(|(id, c)| {
                *id != self.id || c.options != options || c.ontology != print
            });
            if fresh {
                *slot = Some((
                    self.id,
                    PremiseCache {
                        ontology: print,
                        options,
                        kb: tableau_kb(ontology, &self.options),
                        classification: None,
                    },
                ));
            }
            let (_, cache) = slot.as_mut().expect("just filled");
            if let Ok(kb) = &cache.kb {
                kb.restart_clock();
            }
            f(cache)
        })
    }

    /// Run `f` on the knowledge base of `ontology`, from the cache.
    fn with_kb<R>(
        &self,
        ontology: &Ontology,
        f: impl FnOnce(&mut KnowledgeBase<RcStr>) -> Result<R, Unsupported>,
    ) -> Result<R, Unsupported> {
        self.with_premise(ontology, |c| f(c.kb.as_mut().map_err(|e| e.clone())?))
    }

    /// Whether `query` holds of the named individuals `a` and `b`, on the cached knowledge base.
    fn individual_pair(
        &self,
        ontology: &Ontology,
        a: &str,
        b: &str,
        query: impl FnOnce(
            &mut KnowledgeBase<RcStr>,
            IndividualId,
            IndividualId,
        ) -> Result<bool, Unsupported>,
    ) -> Result<bool, Unsupported> {
        self.with_kb(ontology, |kb| {
            let (a, b) = (individual_id(kb, a), individual_id(kb, b));
            query(kb, a, b)
        })
    }

    /// The EL answer if the EL classifier accepts the ontology, else the tableau's. If both
    /// decline the error is the tableau's. A run that was stopped (timeout, interrupt) is not
    /// a decline: its error is returned, not retried.
    fn answer<T>(
        &self,
        ontology: &Ontology,
        el: impl FnOnce(&Classification) -> T,
        tableau: impl FnOnce(&mut KnowledgeBase<RcStr>) -> Result<T, Unsupported>,
    ) -> Result<T, Unsupported> {
        self.with_premise(ontology, |cache| {
            // Classifying a DL ontology costs far more than the one test a query needs.
            if let Ok(kb) = cache.kb.as_mut() {
                if !classifier::is_el(kb) {
                    return tableau(kb);
                }
            }
            let classification = cache.classification.get_or_insert_with(|| {
                api::classify_with(ontology, self.options.clone())
                    .and_then(|c| c.to_classification())
            });
            match classification {
                Ok(c) => Ok(el(c)),
                Err(e) if e.interruption().is_some() => Err(e.clone()),
                Err(_) => tableau(cache.kb.as_mut().map_err(|e| e.clone())?),
            }
        })
    }
}

impl Drop for GoldStandardAdapter {
    fn drop(&mut self) {
        PREMISE.with_borrow_mut(|slot| {
            if slot.as_ref().is_some_and(|(id, _)| *id == self.id) {
                *slot = None;
            }
        });
    }
}

impl Reasoner for GoldStandardAdapter {
    fn name(&self) -> &str {
        "pellet-rs"
    }

    fn interrupt_handle(&self) -> Option<Interrupt> {
        Some(self.options.interrupt.clone())
    }

    fn classify(&mut self, ontology: &Ontology) -> Result<Classification, Unsupported> {
        api::classify_with(ontology, self.options.clone())?.to_classification()
    }

    fn is_consistent(&mut self, ontology: &Ontology) -> Result<bool, Unsupported> {
        self.answer(ontology, |c| c.consistent, |kb| kb.is_consistent())
    }

    fn is_subclass_of(
        &mut self,
        ontology: &Ontology,
        sub: &str,
        sup: &str,
    ) -> Result<bool, Unsupported> {
        self.answer(
            ontology,
            |c| c.entails_subclass(sub, sup),
            |kb| {
                let (sub, sup) = (class_term(kb, sub), class_term(kb, sup));
                kb.is_entailed(&Axiom::SubClassOf { sub, sup })
            },
        )
    }

    fn is_instance_of(
        &mut self,
        ontology: &Ontology,
        individual: &str,
        class: &str,
    ) -> Result<bool, Unsupported> {
        self.answer(
            ontology,
            |c| c.entails_type(individual, class),
            |kb| {
                let named = Build::new_rc().named_individual(individual);
                let individual = kb.individual(&Individual::Named(named));
                let class = class_term(kb, class);
                kb.is_instance_of(individual, class)
            },
        )
    }

    fn is_same_individual(
        &mut self,
        ontology: &Ontology,
        a: &str,
        b: &str,
    ) -> Result<bool, Unsupported> {
        self.individual_pair(ontology, a, b, KnowledgeBase::is_same_individual)
    }

    fn is_different_individual(
        &mut self,
        ontology: &Ontology,
        a: &str,
        b: &str,
    ) -> Result<bool, Unsupported> {
        self.individual_pair(ontology, a, b, KnowledgeBase::is_different_individual)
    }

    fn has_object_property_value(
        &mut self,
        ontology: &Ontology,
        individual: &str,
        property: &str,
        value: &str,
    ) -> Result<bool, Unsupported> {
        self.with_kb(ontology, |kb| {
            let role = RoleExpr::Named(kb.role(&Build::new_rc().iri(property)));
            let (a, b) = (individual_id(kb, individual), individual_id(kb, value));
            kb.has_property_value(role, a, b)
        })
    }

    fn is_unsatisfiable(&mut self, ontology: &Ontology, class: &str) -> Result<bool, Unsupported> {
        self.answer(
            ontology,
            |c| !c.consistent || c.unsat.contains(class),
            |kb| {
                if !kb.is_consistent()? {
                    return Ok(true);
                }
                let c = class_term(kb, class);
                kb.is_satisfiable(c).map(|sat| !sat)
            },
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::parse_ofn;

    const SAMPLE: &str = include_str!("../gold-standard/samples/unsat.tsv");

    #[test]
    fn parses_gold_standard_sample() {
        let c = Classification::from_tsv(SAMPLE).unwrap();
        assert!(c.consistent);
        assert_eq!(c.unsat.len(), 2);
        assert_eq!(c.subs.len(), 4);
        assert!(c.entails_subclass("http://example.org/u#E", "http://example.org/u#A"));
        assert!(c.entails_subclass("http://example.org/u#C", "http://example.org/u#A"));
        assert!(!c.entails_subclass("http://example.org/u#A", "http://example.org/u#E"));
    }

    #[test]
    fn rejects_bad_tsv() {
        assert!(Classification::from_tsv("sub\tonly-one\n").is_err());
        assert!(Classification::from_tsv("").is_err());
        assert!(Classification::from_tsv("unsat\thttp://e.org/a\n").is_err());
    }

    #[test]
    fn diff_reports_missing_and_limits() {
        let want = Classification::from_tsv(SAMPLE).unwrap();
        let got = NullReasoner.classify(&Ontology::default()).unwrap();
        assert!(got.diff(&got, 10).is_empty());
        let d = got.diff(&want, 3);
        assert_eq!(d.len(), 4);
        assert!(d[3].contains("more differences"));
    }

    fn pellet(body: &str) -> Result<Classification, Unsupported> {
        GoldStandardAdapter::default().classify(&parse_ofn(body))
    }

    fn sub(c: &Classification, a: &str, b: &str) -> bool {
        let iri = |x: &str| match x {
            OWL_THING => x.to_string(),
            _ => format!("http://example.org/t#{x}"),
        };
        c.subs.contains(&(iri(a), iri(b)))
    }

    #[test]
    fn pellet_classifies_an_el_ontology() {
        let c = pellet(
            "SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t) \
             SubClassOf(:A ObjectSomeValuesFrom(:r :B)) \
             SubClassOf(:B ObjectSomeValuesFrom(:s :C)) \
             EquivalentClasses(:X ObjectSomeValuesFrom(:t :C)) \
             DisjointClasses(:C :Y) SubClassOf(:Z :C) SubClassOf(:Z :Y)",
        )
        .unwrap();
        assert!(c.consistent);
        assert!(sub(&c, "A", "X"));
        assert!(!sub(&c, "B", "X"));
        assert!(sub(&c, "A", OWL_THING));
        assert_eq!(
            c.unsat,
            BTreeSet::from(["http://example.org/t#Z".to_string()])
        );
        assert!(c.types.is_empty());
    }

    #[test]
    fn pellet_reports_an_unsatisfiable_top_as_inconsistent() {
        let c = pellet("SubClassOf(<http://www.w3.org/2002/07/owl#Thing> :A) SubClassOf(:A :B) DisjointClasses(:A :B)");
        // Thing is a subclass of the empty class A, so there is no model.
        assert_eq!(c.unwrap(), Classification::default());
    }

    #[test]
    fn non_el_queries_go_to_the_tableau() {
        let o = parse_ofn(
            "SubClassOf(:A ObjectUnionOf(:B :C)) SubClassOf(:B :D) SubClassOf(:C :D) \
             SubClassOf(:E ObjectIntersectionOf(:B :C)) DisjointClasses(:B :C)",
        );
        let iri = |x: &str| format!("http://example.org/t#{x}");
        let mut r = GoldStandardAdapter::default();
        let c = r.classify(&o).unwrap();
        assert!(c.entails_subclass(&iri("A"), &iri("D")));
        assert!(!c.entails_subclass(&iri("D"), &iri("A")));
        assert_eq!(c.unsat, BTreeSet::from([iri("E")]));
        assert_eq!(r.is_consistent(&o), Ok(true));
        assert_eq!(r.is_subclass_of(&o, &iri("A"), &iri("D")), Ok(true));
        assert_eq!(r.is_subclass_of(&o, &iri("D"), &iri("A")), Ok(false));
        assert_eq!(r.is_unsatisfiable(&o, &iri("E")), Ok(true));
        assert_eq!(r.is_unsatisfiable(&o, &iri("A")), Ok(false));
        // Role assertions tie the individuals together (TASK-19); datatypes the reasoner lacks are declined.
        let i = parse_ofn("ObjectPropertyAssertion(:r :i :j) SubClassOf(:A ObjectUnionOf(:B :C))");
        assert_eq!(r.is_consistent(&i), Ok(true));
        let clash = parse_ofn(
            "ObjectPropertyAssertion(:r :i :j) ClassAssertion(:A :i) \
             SubClassOf(:A ObjectAllValuesFrom(:r :B)) ClassAssertion(:C :j) DisjointClasses(:B :C)",
        );
        assert_eq!(r.is_consistent(&clash), Ok(false));
        let d = parse_ofn(
            "SubClassOf(:A DataSomeValuesFrom(:p <http://www.w3.org/2001/XMLSchema#QName>))",
        );
        assert!(r.is_consistent(&d).is_err());
    }

    #[test]
    fn probes_of_one_premise_share_a_knowledge_base_and_premises_do_not_mix() {
        let a =
            parse_ofn("SubClassOf(:A ObjectUnionOf(:B :C)) SubClassOf(:B :D) SubClassOf(:C :D)");
        let b = parse_ofn("SubClassOf(:A ObjectUnionOf(:B :C)) SubClassOf(:B :D)");
        let el = parse_ofn("SubClassOf(:A :B) SubClassOf(:B :C)");
        let iri = |x: &str| format!("http://example.org/t#{x}");
        let mut r = GoldStandardAdapter::default();
        // One answer per premise, whichever way the probes interleave.
        for _ in 0..2 {
            assert_eq!(r.is_subclass_of(&a, &iri("A"), &iri("D")), Ok(true));
            assert_eq!(r.is_subclass_of(&b, &iri("A"), &iri("D")), Ok(false));
            assert_eq!(r.is_subclass_of(&a, &iri("A"), &iri("D")), Ok(true));
            assert_eq!(r.is_subclass_of(&a, &iri("D"), &iri("A")), Ok(false));
            assert_eq!(r.is_subclass_of(&el, &iri("A"), &iri("C")), Ok(true));
            assert_eq!(r.is_subclass_of(&el, &iri("C"), &iri("A")), Ok(false));
        }
        // Another adapter on the same thread does not read this one's cache.
        let mut other = GoldStandardAdapter::default();
        assert_eq!(other.is_subclass_of(&b, &iri("A"), &iri("D")), Ok(false));
        assert_eq!(r.is_subclass_of(&a, &iri("A"), &iri("D")), Ok(true));
    }

    /// Above `GROUPED_MINIMUM` the successors are different as a group, not pair by pair.
    #[test]
    fn a_large_minimum_is_answered_and_its_successors_are_different() {
        let mut r = GoldStandardAdapter::default();
        let mut consistent = |class: &str| {
            let o = parse_ofn(&format!(
                "ClassAssertion({class} :a) ClassAssertion(ObjectAllValuesFrom(:r :B) :a)"
            ));
            r.is_consistent(&o).unwrap()
        };
        assert!(consistent("ObjectMinCardinality(100000 :r)"));
        // The fillers differ, so the max rule has to see that the successors do.
        let both = |max: u32| {
            format!(
                "ObjectIntersectionOf(ObjectMinCardinality(1500 :r :C) \
                 ObjectMaxCardinality({max} :r))"
            )
        };
        assert!(consistent(&both(1500)));
        assert!(!consistent(&both(1499)));
    }

    /// The data rule must not list the pairs of values that must differ when there are enough
    /// values, and need not when the filler of a minimum has too few of them.
    #[test]
    fn a_large_data_minimum_is_answered() {
        const XSD: &str = "<http://www.w3.org/2001/XMLSchema#";
        let mut r = GoldStandardAdapter::default();
        let mut consistent = |axioms: &str| r.is_consistent(&parse_ofn(axioms)).unwrap();
        let min =
            |n: u32, range: &str| format!("ClassAssertion(DataMinCardinality({n} :p{range}) :i)");
        let ints = |hi: u32| {
            format!(
                " DatatypeRestriction({XSD}integer> {XSD}minInclusive> \"1\"^^{XSD}integer> \
                 {XSD}maxInclusive> \"{hi}\"^^{XSD}integer>)"
            )
        };
        assert!(consistent(&min(100000, "")));
        assert!(consistent(&min(20000, &ints(20000))));
        assert!(!consistent(&min(20000, &ints(19999))));
        assert!(!consistent(&min(20000, &format!(" {XSD}boolean>"))));
        let disjoint = format!(
            "DisjointDataProperties(:p :q) {} ClassAssertion(DataMinCardinality(20000 :q) :i)",
            min(20000, "")
        );
        assert!(consistent(&disjoint));
        // Few enough values that the pairs matter, and are listed.
        let two = |q: u32| {
            format!(
                "DisjointDataProperties(:p :q) {} ClassAssertion(DataMinCardinality({q} :q{}) :i)",
                min(30, &ints(50)),
                ints(50)
            )
        };
        assert!(consistent(&two(20)));
        assert!(!consistent(&two(21)));
    }

    #[test]
    fn a_stopped_run_is_not_retried_by_the_tableau() {
        let o = parse_ofn("SubClassOf(:A ObjectUnionOf(:B :C))");
        let mut r = GoldStandardAdapter {
            options: Options {
                timeout: Some(std::time::Duration::ZERO),
                ..Options::default()
            },
            ..GoldStandardAdapter::default()
        };
        let err = r.is_consistent(&o).unwrap_err();
        assert_eq!(err.interruption(), Some(Interruption::TimedOut));
        let err = r.is_subclass_of(&o, "http://example.org/t#A", "http://example.org/t#B");
        assert!(err.unwrap_err().interruption().is_some());
    }

    #[test]
    fn unrelated_individuals_and_unqualified_data_cardinalities_go_to_the_tableau() {
        let mut r = GoldStandardAdapter::default();
        // Class assertions only: each individual is checked on its own.
        let ok = parse_ofn("ClassAssertion(ObjectUnionOf(:A :B) :i) DisjointClasses(:A :B)");
        assert_eq!(r.is_consistent(&ok), Ok(true));
        let bad = parse_ofn(
            "ClassAssertion(:A :i) ClassAssertion(:B :i) ClassAssertion(:A :j) DisjointClasses(:A :B)",
        );
        assert_eq!(r.is_consistent(&bad), Ok(false));
        // A data property with no range is a role over free literals.
        let data = "EquivalentClasses(:D DataMaxCardinality(0 :p)) \
                    EquivalentClasses(:E DataMinCardinality(1 :p)) \
                    ClassAssertion(:D :i) ClassAssertion(:E :i)";
        assert_eq!(r.is_consistent(&parse_ofn(data)), Ok(false));
        let functional = "FunctionalDataProperty(:p) ClassAssertion(DataMinCardinality(2 :p) :i)";
        assert_eq!(r.is_consistent(&parse_ofn(functional)), Ok(false));
    }

    #[test]
    fn instance_queries_go_to_the_tableau_and_everything_follows_from_inconsistency() {
        let mut r = GoldStandardAdapter::default();
        let iri = |x: &str| format!("http://example.org/t#{x}");
        let o = parse_ofn(
            "SubClassOf(:A ObjectUnionOf(:B :C)) SubClassOf(:B :D) SubClassOf(:C :D) \
             ClassAssertion(:A :i) ClassAssertion(:E :j)",
        );
        assert_eq!(r.is_instance_of(&o, &iri("i"), &iri("D")), Ok(true));
        assert_eq!(r.is_instance_of(&o, &iri("i"), &iri("B")), Ok(false));
        assert_eq!(r.is_instance_of(&o, &iri("j"), &iri("D")), Ok(false));
        assert_eq!(r.is_instance_of(&o, &iri("j"), OWL_THING), Ok(true));
        let bad = parse_ofn(
            "SubClassOf(:A ObjectUnionOf(:B :C)) DisjointClasses(:A :B) ClassAssertion(:A :i) \
             ClassAssertion(:B :i)",
        );
        assert_eq!(r.is_instance_of(&bad, &iri("j"), &iri("C")), Ok(true));
        assert_eq!(r.is_subclass_of(&bad, &iri("C"), &iri("B")), Ok(true));
    }

    #[test]
    fn pellet_classifies_a_dl_ontology_with_the_tableau() {
        let c = pellet(
            "SubClassOf(:A ObjectUnionOf(:B :C)) SubClassOf(:B :D) SubClassOf(:C :D) \
             SubObjectPropertyOf(:r ObjectInverseOf(:s)) FunctionalObjectProperty(:r) \
             EquivalentClasses(:F ObjectSomeValuesFrom(:r :D)) \
             SubClassOf(:G ObjectSomeValuesFrom(:r :B))",
        )
        .unwrap();
        assert!(sub(&c, "A", "D"));
        assert!(sub(&c, "G", "F"));
        assert!(!sub(&c, "D", "A"));
        assert!(c.types.is_empty());
    }

    #[test]
    fn pellet_declines_what_neither_classifier_handles() {
        // a datatype the datatype reasoner does not have (QName)
        let body = "SubClassOf(:A DataSomeValuesFrom(:d <http://www.w3.org/2001/XMLSchema#QName>))";
        assert!(pellet(body).is_err(), "{body}");
    }

    #[test]
    fn individual_queries_go_to_the_tableau() {
        let mut r = GoldStandardAdapter::default();
        let iri = |x: &str| format!("http://example.org/t#{x}");
        let o = parse_ofn(
            "FunctionalObjectProperty(:p) ObjectPropertyAssertion(:p :a :b) \
             ObjectPropertyAssertion(:p :a :c) SubObjectPropertyOf(:p :q) ClassAssertion(:A :a) \
             DifferentIndividuals(:a :d)",
        );
        // `p` is functional, so `b` and `c` are the same, and `a q c` follows.
        assert_eq!(r.is_same_individual(&o, &iri("b"), &iri("c")), Ok(true));
        assert_eq!(r.is_same_individual(&o, &iri("a"), &iri("b")), Ok(false));
        assert_eq!(
            r.is_different_individual(&o, &iri("a"), &iri("d")),
            Ok(true)
        );
        assert_eq!(
            r.is_different_individual(&o, &iri("b"), &iri("c")),
            Ok(false)
        );
        assert_eq!(
            r.has_object_property_value(&o, &iri("a"), &iri("q"), &iri("c")),
            Ok(true)
        );
        assert_eq!(
            r.has_object_property_value(&o, &iri("b"), &iri("q"), &iri("c")),
            Ok(false)
        );
        // The default reads the classification.
        assert_eq!(r.instances(&o, &iri("A")), Ok(BTreeSet::from([iri("a")])));
        // A classifier without the queries declines them.
        assert!(NullReasoner
            .is_same_individual(&o, &iri("b"), &iri("c"))
            .is_err());
    }

    #[test]
    fn pellet_accepts_what_has_no_logical_content() {
        // Declared datatypes and data properties and imports add no logic of their own; imported
        // axioms are the caller's to merge and are checked like any others.
        for body in [
            "Declaration(Datatype(:dt)) SubClassOf(:A :B)",
            "Declaration(DataProperty(:d)) SubClassOf(:A :B)",
            "Import(<http://example.org/other>) SubClassOf(:A :B)",
        ] {
            let c = pellet(body).unwrap_or_else(|e| panic!("{body}: {e:?}"));
            assert!(sub(&c, "A", "B"), "{body}");
        }
    }
}

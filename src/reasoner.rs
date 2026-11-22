//! The reasoner interface used by the conformance runner, and the result model
//! shared with the Pellet oracle.
//!
//! [`Classification`] mirrors the TSV printed by `oracle/PelletTsv.java`, so an
//! oracle result and a pellet-rs result compare with `==`.

use std::collections::BTreeSet;
use std::fmt;

use horned_owl::model::RcStr;
use horned_owl::ontology::set::SetOntology;

use crate::api;

pub const OWL_THING: &str = "http://www.w3.org/2002/07/owl#Thing";
pub const OWL_NOTHING: &str = "http://www.w3.org/2002/07/owl#Nothing";

/// The ontology type reasoners are given (the corpus loaders produce this).
pub type Ontology = SetOntology<RcStr>;

/// Everything the oracle reports about one ontology. Class and individual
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
    /// Parse the oracle TSV, which must have a `consistent` line (an inconsistent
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
            || self.unsat.contains(sub)
            || self.subs.contains(&(sub.to_string(), sup.to_string()))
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
pub struct Unsupported(pub String);

impl fmt::Display for Unsupported {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "unsupported: {}", self.0)
    }
}

impl std::error::Error for Unsupported {}

/// What the conformance runner drives. One call classifies one ontology.
pub trait Reasoner {
    fn name(&self) -> &str;
    fn classify(&mut self, ontology: &Ontology) -> Result<Classification, Unsupported>;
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
/// with the hierarchy printed as the oracle TSV and parsed back, so the result
/// is exactly what `oracle/PelletTsv.java` would print. Anything outside EL is
/// [`Unsupported`] until the DL tableau exists.
#[derive(Debug, Default)]
pub struct GoldStandardAdapter;

impl Reasoner for GoldStandardAdapter {
    fn name(&self) -> &str {
        "pellet-rs"
    }

    fn classify(&mut self, ontology: &Ontology) -> Result<Classification, Unsupported> {
        api::classify(ontology)?.to_classification()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::parse_ofn;

    const SAMPLE: &str = include_str!("../oracle/samples/unsat.tsv");

    #[test]
    fn parses_oracle_sample() {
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
        GoldStandardAdapter.classify(&parse_ofn(body))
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
    fn pellet_declines_what_is_not_el() {
        for body in [
            "SubClassOf(:A ObjectUnionOf(:B :C))",
            "ClassAssertion(ObjectOneOf(:j) :i)",
            "SubClassOf(:A ObjectSomeValuesFrom(:r ObjectOneOf(:i)))",
            "SubObjectPropertyOf(:r ObjectInverseOf(:s))",
            "FunctionalObjectProperty(:r)",
            "Declaration(DataProperty(:d)) FunctionalDataProperty(:d)",
            "SubClassOf(:A DataSomeValuesFrom(:d DataOneOf(\"x\")))",
        ] {
            assert!(pellet(body).is_err(), "{body}");
        }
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

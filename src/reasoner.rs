//! The reasoner interface used by the conformance runner, and the result model
//! shared with the Pellet oracle.
//!
//! [`Classification`] mirrors the TSV printed by `oracle/PelletTsv.java`, so an
//! oracle result and a pellet-rs result compare with `==`.

use std::collections::BTreeSet;
use std::fmt;

use horned_owl::model::RcStr;
use horned_owl::ontology::set::SetOntology;

use crate::el::classifier::{self, Classified};
use crate::kb::load::load;
use crate::taxonomy::printer;
use crate::terms::Term;

pub const OWL_THING: &str = "http://www.w3.org/2002/07/owl#Thing";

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
    /// Parse the oracle TSV. An inconsistent ontology has only the `consistent` line.
    pub fn from_tsv(text: &str) -> Result<Self, String> {
        let mut c = Self::default();
        for (n, line) in text.lines().enumerate().filter(|(_, l)| !l.is_empty()) {
            let f: Vec<&str> = line.split('\t').collect();
            let pair = || (f[1].to_string(), f[2].to_string());
            match (f[0], f.len()) {
                ("consistent", 2) => c.consistent = f[1] == "true",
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

/// pellet-rs. Classifies with the EL classifier, Pellet's choice for EL
/// ontologies; anything else is [`Unsupported`] until the DL tableau exists.
///
/// The ontology is loaded into a knowledge base, the role box prepared,
/// the TBox saturated, and the taxonomy printed as the oracle TSV and parsed
/// back, so the result is exactly what `oracle/PelletTsv.java` would print.
#[derive(Debug, Default)]
pub struct PelletReasoner;

impl Reasoner for PelletReasoner {
    fn name(&self) -> &str {
        "pellet-rs"
    }

    fn classify(&mut self, ontology: &Ontology) -> Result<Classification, Unsupported> {
        let loaded = load(ontology);
        if let Some(w) = loaded.warnings.first() {
            return Err(Unsupported(format!("{:?}: {}", w.kind, w.message)));
        }
        let mut kb = loaded.kb;
        let taxonomy = match classifier::classify(&mut kb).map_err(|e| Unsupported(e.0))? {
            Classified::Inconsistent => return Ok(Classification::default()),
            Classified::Taxonomy(t) => t,
        };
        let tsv = printer::tsv(&taxonomy, |&t| match kb.terms.get(t) {
            Term::Class(c) => kb.class_iri(*c).to_string(),
            _ => OWL_THING.to_string(),
        });
        Classification::from_tsv(&tsv).map_err(Unsupported)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
        use horned_owl::io::{ofn, ParserConfiguration};
        let text = format!(
            "Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n{body}\n)"
        );
        let cfg = ParserConfiguration::<RcStr>::default();
        let (ontology, _): (Ontology, _) = ofn::reader::read(&mut text.as_bytes(), cfg).unwrap();
        PelletReasoner.classify(&ontology)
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
            "ClassAssertion(:A :i)",
            "SubClassOf(:A ObjectSomeValuesFrom(:r ObjectOneOf(:i)))",
            "SubObjectPropertyOf(:r ObjectInverseOf(:s))",
            "FunctionalObjectProperty(:r)",
            // Pellet's isEL sets `datatype` for a declared data property, used or not.
            "Declaration(DataProperty(:d))",
            "SubClassOf(:A DataSomeValuesFrom(:d DataOneOf(\"x\")))",
        ] {
            assert!(pellet(body).is_err(), "{body}");
        }
    }

    #[test]
    fn pellet_accepts_what_has_no_logical_content() {
        // A declared datatype and an import set no flag in Pellet's isEL; the imported
        // axioms are the caller's to merge and are checked like any others.
        for body in [
            "Declaration(Datatype(:dt)) SubClassOf(:A :B)",
            "Import(<http://example.org/other>) SubClassOf(:A :B)",
        ] {
            let c = pellet(body).unwrap_or_else(|e| panic!("{body}: {e:?}"));
            assert!(sub(&c, "A", "B"), "{body}");
        }
    }
}

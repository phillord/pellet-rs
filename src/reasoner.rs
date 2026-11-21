//! The reasoner interface used by the conformance runner, and the result model
//! shared with the Pellet oracle.
//!
//! [`Classification`] mirrors the TSV printed by `oracle/PelletTsv.java`, so an
//! oracle result and a pellet-rs result compare with `==`.

use std::collections::BTreeSet;
use std::fmt;

use horned_owl::model::RcStr;
use horned_owl::ontology::set::SetOntology;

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
}

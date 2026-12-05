//! Tracing runs (`Options::tracing`, TASK-159): the axioms a clash names are an ontology's own
//! axioms and enough for the contradiction, and tracing changes no answer.
//!
//! The random tests make small ontologies in functional syntax, in several modes, and check on
//! each
//!
//! - a tracing KB and a plain KB agree on every class, every subsumption between two classes
//!   and consistency;
//! - for an unsatisfiable class, a subsumption that holds, or an inconsistency, the axioms the
//!   trace names, loaded alone, still have it. That is sufficiency: no axiom that contributed
//!   is missing. It is not minimality (the set is the first justification found).
//!
//! With `TRACING_MINIMAL` set each trace is also shrunk by deletion (contraction: drop an axiom
//! while the entailment still holds) and the result is checked, removing any one of its axioms
//! must break the entailment; the totals of the sizes before and after are reported.
//!
//! A trace that is not `complete` (an untraced path took part) is counted but not checked.
//! `TRACING_RANDOM=n` runs `n` ontologies per mode instead of the default (500; 15000 per mode passes, TASK-195/198; at 60000 (TASK-253) sroiq, shoiq, data and rules pass, alc and shiq still differ with the caches on at ontologies alc 22384, 29456, 59605 and shiq 23923, reduced in `gold-standard/sat-repros/cache-subsumption-differs-*.ofn` (a subsumption the cached models answer false that the tableau says holds, no inverse roles needed); `TRACING_ONLY=i` runs only ontology index `i` of each mode (to reproduce a failure at a large count; `TRACING_RANDOM` must exceed `i`); with `TRACING_LIST` the skipped ontologies (too slow, or declined by the tableau, with the reason) are printed, the two shoiq ones of TASK-195 were one requeue loop, fixed in TASK-210).

use std::collections::BTreeSet;

use horned_owl::io::{ofn, ParserConfiguration};
use horned_owl::model::{Build, MutableOntology, RcStr};
use horned_owl::ontology::set::SetOntology;
use pellet::kb::load::{load, source_order};
use pellet::kb::trace::Trace;
use pellet::kb::KnowledgeBase;
use pellet::reasoner::Unsupported;
use pellet::{Interruption, Options};

type Ontology = SetOntology<RcStr>;

fn parse(body: &str) -> Ontology {
    let text =
        format!("Prefix(:=<http://example.org/t#>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(<http://example.org/t>\n{body}\n)");
    ofn::reader::read(
        &mut text.as_bytes(),
        ParserConfiguration::new(Build::<RcStr>::new()),
    )
    .unwrap()
    .0
}

/// An ontology with a query the tableau cannot answer in this time (some random ones have one,
/// with or without tracing) is skipped. Each query has the whole of it ([`ask`]).
const LIMIT: std::time::Duration = std::time::Duration::from_secs(3);

/// `query` of `kb` with the clock started again, so that no query pays for those before it.
fn ask<T>(kb: &mut KnowledgeBase<RcStr>, query: impl FnOnce(&mut KnowledgeBase<RcStr>) -> T) -> T {
    kb.restart_clock();
    query(kb)
}

fn kb(ontology: &Ontology, tracing: bool) -> KnowledgeBase<RcStr> {
    let mut kb = load(ontology).kb;
    kb.set_options(Options {
        tracing,
        timeout: Some(LIMIT),
        ..Default::default()
    });
    kb
}

/// A KB with the caches off and no tracing: what a tracing run is compared with, since it has
/// no caches either.
fn kb_without_caches(ontology: &Ontology) -> KnowledgeBase<RcStr> {
    let mut kb = load(ontology).kb;
    kb.set_options(Options {
        caching: false,
        timeout: Some(LIMIT),
        ..Default::default()
    });
    kb
}

// ----- random ontologies -----

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 33
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Mode {
    /// Class axioms only.
    Alc,
    /// Sub-roles, inverses, transitivity, number restrictions, role characteristics.
    Shiq,
    /// Everything: chains, disjoint roles, reflexive, asymmetric.
    Sroiq,
    /// Individuals, nominals, assertions.
    Shoiq,
    /// Data properties: restrictions, ranges (with facets and enumerations), domains, functional,
    /// sub-properties, disjointness and assertions, over a few object-role axioms.
    Data,
    /// DL-safe SWRL rules (class, role, same/different atoms) over individuals, roles and
    /// assertions.
    Rules,
    /// TASK-254: functional and inverse functional simple roles, inverses, sub-roles and chains,
    /// existential cycles back to the start, cardinalities and nominals with edges to anonymous nodes
    /// (the mode `funcinv` of `gold-standard/random_alc.py`).
    FuncInv,
}

const CLASSES: u64 = 5;
const ROLES: u64 = 3;
const INDIVIDUALS: u64 = 3;
const DATA_ROLES: u64 = 2;

struct Gen {
    rng: Rng,
    mode: Mode,
}

impl Gen {
    fn class(&mut self) -> String {
        format!(":A{}", self.rng.below(CLASSES))
    }

    fn role(&mut self) -> String {
        let r = self.rng.below(ROLES);
        match self.mode {
            Mode::Alc => format!(":r{r}"),
            _ if self.rng.below(4) == 0 => format!("ObjectInverseOf(:r{r})"),
            _ => format!(":r{r}"),
        }
    }

    fn individual(&mut self) -> String {
        format!(":a{}", self.rng.below(INDIVIDUALS))
    }

    /// Two different individuals: `DifferentIndividuals(a a)` is an inconsistency the shortcut of
    /// `is_consistent` for unrelated individuals does not see (it is not what is tested here).
    fn two_individuals(&mut self) -> (String, String) {
        let a = self.rng.below(INDIVIDUALS);
        let b = (a + 1 + self.rng.below(INDIVIDUALS - 1)) % INDIVIDUALS;
        (format!(":a{a}"), format!(":a{b}"))
    }

    fn expr(&mut self, depth: u32) -> String {
        let leaf = depth == 0 || self.rng.below(3) == 0;
        if leaf {
            return if self.rng.below(5) == 0 {
                format!("ObjectComplementOf({})", self.class())
            } else {
                self.class()
            };
        }
        let sub = |g: &mut Gen| g.expr(depth - 1);
        if self.mode == Mode::Data && self.rng.below(3) == 0 {
            return self.data_expr();
        }
        let numbers = !matches!(self.mode, Mode::Alc | Mode::Data | Mode::Rules);
        let nominals = matches!(self.mode, Mode::Shoiq);
        match self.rng.below(if numbers { 11 } else { 7 }) {
            0 => format!("ObjectIntersectionOf({} {})", sub(self), sub(self)),
            1 => format!("ObjectUnionOf({} {})", sub(self), sub(self)),
            2 => format!("ObjectComplementOf({})", sub(self)),
            3 | 4 => format!("ObjectSomeValuesFrom({} {})", self.role(), sub(self)),
            5 | 6 => format!("ObjectAllValuesFrom({} {})", self.role(), sub(self)),
            7 => format!(
                "ObjectMinCardinality({} {} {})",
                1 + self.rng.below(2),
                self.role(),
                sub(self)
            ),
            8 => format!(
                "ObjectMaxCardinality({} {} {})",
                self.rng.below(3),
                self.role(),
                sub(self)
            ),
            9 if nominals => format!("ObjectOneOf({})", self.individual()),
            9 => format!("ObjectExactCardinality(2 {} {})", self.role(), sub(self)),
            _ if nominals => format!("ObjectHasValue({} {})", self.role(), self.individual()),
            _ => format!("ObjectMaxCardinality(1 {})", self.role()),
        }
    }

    fn data_property(&mut self) -> String {
        format!(":d{}", self.rng.below(DATA_ROLES))
    }

    fn literal(&mut self) -> String {
        match self.rng.below(4) {
            0 => format!("\"{}\"^^xsd:integer", self.rng.below(6)),
            1 => format!("\"{}\"^^xsd:integer", self.rng.below(6)),
            2 => format!("\"s{}\"^^xsd:string", self.rng.below(2)),
            _ => "\"true\"^^xsd:boolean".to_string(),
        }
    }

    fn data_range(&mut self, depth: u32) -> String {
        match self.rng.below(if depth == 0 { 6 } else { 9 }) {
            0 | 1 => "xsd:integer".into(),
            2 => "xsd:string".into(),
            3 => "xsd:boolean".into(),
            4 => format!(
                "DatatypeRestriction(xsd:integer xsd:{} \"{}\"^^xsd:integer)",
                if self.rng.below(2) == 0 {
                    "minInclusive"
                } else {
                    "maxInclusive"
                },
                self.rng.below(6)
            ),
            5 => format!("DataOneOf({} {})", self.literal(), self.literal()),
            6 => format!("DataComplementOf({})", self.data_range(depth - 1)),
            7 => format!(
                "DataIntersectionOf({} {})",
                self.data_range(depth - 1),
                self.data_range(depth - 1)
            ),
            _ => format!(
                "DataUnionOf({} {})",
                self.data_range(depth - 1),
                self.data_range(depth - 1)
            ),
        }
    }

    fn data_expr(&mut self) -> String {
        let d = self.data_property();
        match self.rng.below(6) {
            0 | 1 => format!("DataSomeValuesFrom({d} {})", self.data_range(1)),
            2 => format!("DataAllValuesFrom({d} {})", self.data_range(1)),
            3 => format!("DataHasValue({d} {})", self.literal()),
            4 => format!("DataMinCardinality({} {d})", 1 + self.rng.below(2)),
            _ => format!("DataMaxCardinality({} {d})", self.rng.below(2)),
        }
    }

    fn data_axiom(&mut self) -> String {
        let d = self.data_property();
        match self.rng.below(9) {
            0 | 1 => format!("DataPropertyRange({d} {})", self.data_range(2)),
            2 => format!("DataPropertyDomain({d} {})", self.expr(1)),
            3 => format!("FunctionalDataProperty({d})"),
            4 => format!("SubDataPropertyOf({d} {})", self.data_property()),
            5 => format!("DisjointDataProperties({d} {})", self.data_property()),
            6 | 7 => format!(
                "DataPropertyAssertion({d} {} {})",
                self.individual(),
                self.literal()
            ),
            _ => format!("ClassAssertion({} {})", self.expr(1), self.individual()),
        }
    }

    /// An argument of a rule atom: a variable, now and then an individual.
    fn rule_arg(&mut self) -> String {
        if self.rng.below(7) == 0 {
            self.individual()
        } else {
            format!("Variable(<urn:v{}>)", self.rng.below(3))
        }
    }

    /// An atom over `args` (two different arguments for the binary ones: Pellet misjoins a
    /// repeated variable, see `gold-standard/swrl-repros`).
    fn rule_atom(&mut self, body: bool) -> String {
        let (x, mut y) = (self.rule_arg(), self.rule_arg());
        while y == x {
            y = self.rule_arg();
        }
        let r = format!(":r{}", self.rng.below(ROLES));
        // A SameIndividual atom in a body makes the rule ignored (as Pellet ignores it): head only.
        match self.rng.below(5) {
            0 | 1 => format!("ClassAtom({} {x})", self.expr(1)),
            2 | 3 => format!("ObjectPropertyAtom({r} {x} {y})"),
            4 if !body => format!("SameIndividualAtom({x} {y})"),
            _ => format!("DifferentIndividualsAtom({x} {y})"),
        }
    }

    fn rule(&mut self) -> String {
        let atoms = |g: &mut Gen, n: u64, body: bool| -> Vec<String> {
            (0..n).map(|_| g.rule_atom(body)).collect()
        };
        let n = 1 + self.rng.below(2);
        let body = atoms(self, n, true);
        // Head variables must occur in the body (DL safety): rebuild the head until they do.
        loop {
            let m = 1 + self.rng.below(2);
            let head = atoms(self, m, false);
            let unbound = head.iter().any(|h| {
                h.match_indices("Variable(<urn:v")
                    .any(|(i, _)| !body.iter().any(|b| b.contains(&h[i..i + 18])))
            });
            if !unbound {
                return format!(
                    "DLSafeRule(Body({}) Head({}))",
                    body.join(" "),
                    head.join(" ")
                );
            }
        }
    }

    fn rules_axiom(&mut self) -> String {
        match self.rng.below(11) {
            0..=2 => self.rule(),
            3 | 4 => format!("SubClassOf({} {})", self.expr(1), self.expr(1)),
            5 => format!("DisjointClasses({} {})", self.expr(1), self.expr(1)),
            6 | 7 => format!("ClassAssertion({} {})", self.expr(1), self.individual()),
            8 | 9 => format!(
                "ObjectPropertyAssertion(:r{} {} {})",
                self.rng.below(ROLES),
                self.individual(),
                self.individual()
            ),
            _ => format!("SubObjectPropertyOf({} {})", self.role(), self.role()),
        }
    }

    /// A simple role (r0 or r1), inverted half the time.
    fn simple_role(&mut self) -> String {
        let r = self.rng.below(2);
        if self.rng.below(2) == 0 {
            format!("ObjectInverseOf(:r{r})")
        } else {
            format!(":r{r}")
        }
    }

    /// Any of the three roles (r2 is the complex one), inverted half the time.
    fn any_role(&mut self) -> String {
        let r = self.rng.below(ROLES);
        if self.rng.below(2) == 0 {
            format!("ObjectInverseOf(:r{r})")
        } else {
            format!(":r{r}")
        }
    }

    fn filler(&mut self) -> String {
        match self.rng.below(8) {
            5 => format!("ObjectComplementOf({})", self.class()),
            6 => format!("ObjectIntersectionOf({} {})", self.class(), self.class()),
            7 => format!("ObjectSomeValuesFrom({} {})", self.any_role(), self.class()),
            _ => self.class(),
        }
    }

    fn cardinality(&mut self) -> String {
        let kind = ["Min", "Max", "Max", "Exact"][self.rng.below(4) as usize];
        let n = [1, 1, 2][self.rng.below(3) as usize];
        let role = self.simple_role();
        if self.rng.below(2) == 0 {
            format!("Object{kind}Cardinality({n} {role})")
        } else {
            format!("Object{kind}Cardinality({n} {role} {})", self.filler())
        }
    }

    /// One or more axioms (newline separated): an existential cycle is two or three of them.
    fn funcinv_axiom(&mut self) -> String {
        match self.rng.below(20) {
            0..=3 => {
                let n = 2 + self.rng.below(2);
                let start = self.rng.below(CLASSES);
                let step = 1 + self.rng.below(CLASSES - 1);
                (0..n)
                    .map(|i| {
                        let (a, b) = (
                            (start + i * step) % CLASSES,
                            (start + ((i + 1) % n) * step) % CLASSES,
                        );
                        format!(
                            "SubClassOf(:A{a} ObjectSomeValuesFrom({} :A{b}))",
                            self.any_role()
                        )
                    })
                    .collect::<Vec<_>>()
                    .join("\n")
            }
            4..=6 => format!(
                "{}ObjectProperty(:r{})",
                ["Functional", "InverseFunctional"][self.rng.below(2) as usize],
                self.rng.below(2)
            ),
            7 | 8 if self.rng.below(3) > 0 => {
                let (a, b) = (self.simple_role(), self.simple_role());
                if a == b {
                    "InverseObjectProperties(:r0 :r1)".to_string()
                } else {
                    format!("SubObjectPropertyOf({a} {b})")
                }
            }
            7 | 8 => format!("SubObjectPropertyOf({} :r2)", self.simple_role()),
            9 => format!(
                "SubObjectPropertyOf(ObjectPropertyChain({} {}) :r2)",
                self.simple_role(),
                self.simple_role()
            ),
            10 => "InverseObjectProperties(:r0 :r1)".to_string(),
            11..=12 => format!("SubClassOf({} {})", self.class(), self.cardinality()),
            13 | 14 => {
                let sub = if self.rng.below(2) == 0 {
                    self.class()
                } else {
                    self.cardinality()
                };
                format!("SubClassOf({sub} {})", self.filler())
            }
            15 | 16 => format!(
                "SubClassOf({} ObjectAllValuesFrom({} {}))",
                self.class(),
                self.any_role(),
                self.filler()
            ),
            17 => format!("DisjointClasses({} {})", self.class(), self.expr(0)),
            _ => {
                let i = self.individual();
                match self.rng.below(5) {
                    0 => format!(
                        "SubClassOf(ObjectOneOf({i}) ObjectSomeValuesFrom({} {}))",
                        self.any_role(),
                        self.filler()
                    ),
                    1 => format!("SubClassOf(ObjectOneOf({i}) {})", self.cardinality()),
                    2 => format!("ClassAssertion({} {i})", self.filler()),
                    3 => format!(
                        "ObjectPropertyAssertion(:r{} {i} {})",
                        self.rng.below(2),
                        self.individual()
                    ),
                    _ => format!("SubClassOf({} ObjectOneOf({i}))", self.class()),
                }
            }
        }
    }

    fn axiom(&mut self) -> String {
        match self.mode {
            Mode::FuncInv => return self.funcinv_axiom(),
            Mode::Data if self.rng.below(3) > 0 => return self.data_axiom(),
            Mode::Rules => return self.rules_axiom(),
            _ => {}
        }
        let sroiq = matches!(self.mode, Mode::Sroiq | Mode::Shoiq);
        let roles = !matches!(self.mode, Mode::Alc | Mode::Data);
        let abox = matches!(self.mode, Mode::Shoiq);
        let kinds =
            5 + if roles { 9 } else { 0 } + if sroiq { 5 } else { 0 } + if abox { 5 } else { 0 };
        let rn = |g: &mut Gen| format!(":r{}", g.rng.below(ROLES));
        match self.rng.below(kinds) {
            0..=2 => format!("SubClassOf({} {})", self.expr(2), self.expr(2)),
            3 => format!("EquivalentClasses({} {})", self.class(), self.expr(2)),
            4 => format!("DisjointClasses({} {})", self.expr(1), self.expr(1)),
            5 | 6 => format!("SubObjectPropertyOf({} {})", self.role(), self.role()),
            7 => format!("TransitiveObjectProperty({})", rn(self)),
            8 => format!("FunctionalObjectProperty({})", self.role()),
            9 => format!("InverseFunctionalObjectProperty({})", rn(self)),
            10 => format!("ObjectPropertyDomain({} {})", self.role(), self.expr(1)),
            11 => format!("ObjectPropertyRange({} {})", self.role(), self.expr(1)),
            12 => format!("SymmetricObjectProperty({})", rn(self)),
            13 => format!("InverseObjectProperties({} {})", rn(self), rn(self)),
            n if n < 14 + if sroiq { 5 } else { 0 } => match n - 14 {
                0 => format!("AsymmetricObjectProperty({})", rn(self)),
                1 => format!("ReflexiveObjectProperty({})", rn(self)),
                2 => format!("IrreflexiveObjectProperty({})", rn(self)),
                3 => format!("DisjointObjectProperties({} {})", rn(self), rn(self)),
                _ => format!(
                    "SubObjectPropertyOf(ObjectPropertyChain({} {}) {})",
                    self.role(),
                    self.role(),
                    rn(self)
                ),
            },
            n => match n - 14 - if sroiq { 5 } else { 0 } {
                0 | 1 => format!("ClassAssertion({} {})", self.expr(1), self.individual()),
                2 => format!(
                    "ObjectPropertyAssertion({} {} {})",
                    rn(self),
                    self.individual(),
                    self.individual()
                ),
                3 => {
                    let (a, b) = self.two_individuals();
                    format!("SameIndividual({a} {b})")
                }
                _ => {
                    let (a, b) = self.two_individuals();
                    format!("DifferentIndividuals({a} {b})")
                }
            },
        }
    }

    fn ontology(&mut self, axioms: u64) -> String {
        let mut text = String::new();
        for c in 0..CLASSES {
            text.push_str(&format!("Declaration(Class(:A{c}))\n"));
        }
        for d in 0..DATA_ROLES {
            text.push_str(&format!("Declaration(DataProperty(:d{d}))\n"));
        }
        for _ in 0..axioms {
            text.push_str(&self.axiom());
            text.push('\n');
        }
        text
    }
}

// ----- checks -----

/// The ontology of just the components `trace` names.
fn sub_ontology(ontology: &Ontology, trace: &Trace) -> Ontology {
    let components = source_order(ontology);
    let mut sub = Ontology::new();
    for &i in &trace.axioms {
        sub.insert(components[i as usize].clone());
    }
    sub
}

/// Whether an ontology has the contradiction a trace is for. A test that does not finish is an
/// error, not a "no": the trace of FuncInv 10856 was taken to miss an axiom so (TASK-266).
type Holds<'a> = dyn Fn(&Ontology) -> Result<bool, Unsupported> + 'a;

/// The size of a subset of the trace's axioms that is minimal for `holds`: shrunk by deletion,
/// then checked: the whole set entails, and no axiom can be left out.
fn minimal_size(ontology: &Ontology, trace: &Trace, holds: &Holds) -> Result<usize, Failure> {
    let components = source_order(ontology);
    let build = |ids: &[u32]| {
        let mut sub = Ontology::new();
        for &i in ids {
            sub.insert(components[i as usize].clone());
        }
        sub
    };
    let mut kept: Vec<u32> = trace.axioms.to_vec();
    let mut i = 0;
    while i < kept.len() {
        let mut without = kept.clone();
        without.remove(i);
        if holds(&build(&without))? {
            kept = without;
        } else {
            i += 1;
        }
    }
    if !holds(&build(&kept))? {
        return Err("the shrunk trace does not entail it".into());
    }
    for i in 0..kept.len() {
        let mut without = kept.clone();
        without.remove(i);
        if holds(&build(&without))? {
            return Err(format!("axiom {} of {kept:?} is not needed", kept[i]).into());
        }
    }
    Ok(kept.len())
}

/// Why a check of one ontology ended.
#[derive(Debug)]
enum Failure {
    /// The `LIMIT` ran out before the tableau had an answer: the ontology is skipped.
    TimedOut,
    /// Something differs, or the reasoner declined the ontology.
    Wrong(String),
}

impl From<String> for Failure {
    fn from(why: String) -> Self {
        Failure::Wrong(why)
    }
}

impl From<&str> for Failure {
    fn from(why: &str) -> Self {
        Failure::Wrong(why.into())
    }
}

impl From<Unsupported> for Failure {
    fn from(why: Unsupported) -> Self {
        match why.interruption() {
            Some(Interruption::TimedOut) => Failure::TimedOut,
            _ => Failure::Wrong(why.to_string()),
        }
    }
}

#[derive(Debug, Default)]
struct Stats {
    ontologies: usize,
    skipped: usize,
    traces: usize,
    incomplete: usize,
    sizes: usize,
    /// With `TRACING_MINIMAL`: the total size of the traces shrunk by deletion.
    minimal_sizes: usize,
}

/// A class's term in `kb`, made if the ontology does not mention it.
fn class_term(kb: &mut KnowledgeBase<RcStr>, name: &str) -> pellet::terms::TermId {
    let iri = Build::<RcStr>::new().iri(format!("http://example.org/t#{name}"));
    let id = kb.class(&iri);
    kb.terms.class(id)
}

/// A KB with the caches on is compared with the one without as well (TASK-174: with inverse roles
/// too, which Pellet's caches get wrong, see `gold-standard/sat-repros/cache-subsumption-differs-shiq.ofn`).
fn check_ontology(text: &str, stats: &mut Stats) -> Result<(), Failure> {
    let ontology = parse(text);
    let (mut plain, mut traced) = (kb_without_caches(&ontology), kb(&ontology, true));
    let mut cached = kb(&ontology, false);
    let names: Vec<String> = (0..CLASSES).map(|c| format!("A{c}")).collect();
    let (pt, tt): (Vec<_>, Vec<_>) = names
        .iter()
        .map(|n| (class_term(&mut plain, n), class_term(&mut traced, n)))
        .unzip();
    let ct: Vec<_> = names.iter().map(|n| class_term(&mut cached, n)).collect();
    stats.ontologies += 1;
    // The tableau declines some ontologies (an irregular chain, say): not a subject here.
    let consistent = match ask(&mut plain, |k| k.is_consistent()) {
        Ok(consistent) => consistent,
        Err(declined) => {
            stats.skipped += 1;
            if std::env::var_os("TRACING_LIST").is_some() {
                eprintln!("DECLINED ({declined:?})\n{text}");
            }
            return Ok(());
        }
    };
    // The axioms of the inconsistency, once they are seen to be inconsistent by themselves. They
    // then have every entailment, and a KB that knows it is inconsistent names them for each, so
    // they are not tested again (FuncInv 6680 takes seconds each time).
    let mut inconsistency: Option<Vec<u32>> = None;
    let mut check = |trace: Option<Trace>, what: &str, holds: &Holds| -> Result<(), Failure> {
        let Some(trace) = trace else {
            return Err(format!("{what}: holds but the tracing run found no clash").into());
        };
        stats.traces += 1;
        stats.sizes += trace.axioms.len();
        if !trace.complete {
            stats.incomplete += 1;
            return Ok(());
        }
        let sub = sub_ontology(&ontology, &trace);
        let known = inconsistency.as_ref() == Some(&trace.axioms);
        match known || holds(&sub)? {
            true => {
                if what == "inconsistency" {
                    inconsistency = Some(trace.axioms.clone());
                }
                if std::env::var_os("TRACING_MINIMAL").is_some() {
                    stats.minimal_sizes += minimal_size(&ontology, &trace, holds)?;
                }
                Ok(())
            }
            false => {
                let components = source_order(&ontology);
                let named: Vec<String> = trace
                    .axioms
                    .iter()
                    .map(|&i| format!("{:?}", components[i as usize].component))
                    .collect();
                Err(format!(
                    "{what}: axioms {:?} do not entail it by themselves:\n{}",
                    trace.axioms,
                    named.join("\n")
                )
                .into())
            }
        }
    };
    if consistent != ask(&mut traced, |k| k.is_consistent())? {
        return Err("consistency differs under tracing".into());
    }
    if consistent != ask(&mut cached, |k| k.is_consistent())? {
        return Err("consistency differs with the caches on".into());
    }
    if !consistent {
        let trace = ask(&mut traced, |k| k.trace_inconsistent())?;
        check(trace, "inconsistency", &|sub| {
            Ok(!kb_without_caches(sub).is_consistent()?)
        })?;
    }
    for (i, name) in names.iter().enumerate() {
        let sat = ask(&mut plain, |k| k.is_satisfiable(pt[i]))?;
        if sat != ask(&mut traced, |k| k.is_satisfiable(tt[i]))? {
            return Err(format!("{name}: satisfiability differs under tracing").into());
        }
        if sat != ask(&mut cached, |k| k.is_satisfiable(ct[i]))? {
            return Err(format!("{name}: satisfiability differs with the caches on").into());
        }
        if !sat {
            let trace = ask(&mut traced, |k| k.trace_unsatisfiable(tt[i]))?;
            let name = name.clone();
            check(trace, &format!("{name} unsatisfiable"), &|sub| {
                let mut k = kb_without_caches(sub);
                let t = class_term(&mut k, &name);
                // Where the test starts from the individuals (nominals about), an inconsistent
                // ABox is what closes it.
                Ok(!ask(&mut k, |k| k.is_satisfiable(t))? || !ask(&mut k, |k| k.is_consistent())?)
            })?;
        }
        for (j, other) in names.iter().enumerate() {
            if i == j {
                continue;
            }
            let sub = ask(&mut plain, |k| k.is_subclass_of(pt[i], pt[j]))?;
            let sub_traced = ask(&mut traced, |k| k.is_subclass_of(tt[i], tt[j]))?;
            if sub != sub_traced {
                return Err(format!("{name} below {other} differs under tracing").into());
            }
            if sub != ask(&mut cached, |k| k.is_subclass_of(ct[i], ct[j]))? {
                return Err(format!("{name} below {other} differs with the caches on").into());
            }
            if sub {
                let trace = ask(&mut traced, |k| k.trace_subclass(tt[i], tt[j]))?;
                let (a, b) = (name.clone(), other.clone());
                check(trace, &format!("{name} below {other}"), &|s| {
                    let mut k = kb_without_caches(s);
                    let (x, y) = (class_term(&mut k, &a), class_term(&mut k, &b));
                    Ok(ask(&mut k, |k| k.is_subclass_of(x, y))?
                        || !ask(&mut k, |k| k.is_consistent())?)
                })?;
            }
        }
    }
    Ok(())
}

/// Ontologies known to fail (a wrong answer, or a trace that misses an axiom; `TRACING_ONLY=n` runs
/// one; see TASK-254, TASK-260, TASK-266): skipped. None now. FuncInv 327 and 5767 (traces that missed
/// an axiom), 601 and 14459 (wrong answers) and 6680 (a panic) were a blocking node that did not see its
/// edge to the parent, a merge into a descendant, a guess with no neighbour to guess about and a stale
/// merge list (`gold-standard/sat-repros/funcinv-*`; 5767 was a guess that left the inverse role axiom
/// out of its dependency set, and 10856 a check that ran out of time). Beyond the default 500
/// (`TRACING_RANDOM=15000`, TASK-289) these time out and are skipped (`TRACING_LIST`): FuncInv 8634
/// and 14933 (`docs/architecture.md`, 11).
const KNOWN_OPEN: [(Mode, u64); 0] = [];

fn run(mode: Mode, seed: u64, count: u64, axioms: u64) -> Stats {
    let mut stats = Stats::default();
    let mut failures: Vec<String> = Vec::new();
    let only = std::env::var("TRACING_ONLY")
        .ok()
        .and_then(|n| n.parse::<u64>().ok());
    for n in 0..count {
        if only.is_some_and(|o| o != n) {
            continue;
        }
        if only.is_none() && KNOWN_OPEN.contains(&(mode, n)) {
            continue;
        }
        let mut gen = Gen {
            rng: Rng(seed * 1_000_003 + n),
            mode,
        };
        let text = gen.ontology(axioms);
        if std::env::var_os("TRACING_VERBOSE").is_some() {
            eprintln!("{mode:?} {n}");
            if std::env::var("TRACING_VERBOSE").as_deref() == Ok("text") {
                eprintln!("{text}");
            }
        }
        if let Err(failure) = check_ontology(&text, &mut stats) {
            let why = match failure {
                Failure::Wrong(why) => why,
                Failure::TimedOut => {
                    stats.skipped += 1;
                    if std::env::var_os("TRACING_LIST").is_some() {
                        eprintln!("SLOW {mode:?} {n}\n{text}");
                    }
                    continue;
                }
            };
            if std::env::var_os("TRACING_LIST").is_some() {
                eprintln!("FAIL {mode:?} {n}: {why}\n{text}");
            }
            failures.push(format!("{why}\n{text}"));
        }
    }
    eprintln!("{mode:?}: {stats:?}");
    assert!(
        failures.is_empty(),
        "{} of {count} ontologies failed; first:\n{}",
        failures.len(),
        failures[0]
    );
    stats
}

fn count(default: u64) -> u64 {
    std::env::var("TRACING_RANDOM")
        .ok()
        .and_then(|n| n.parse().ok())
        .unwrap_or(default)
}

#[test]
fn random_alc_ontologies_are_traced_correctly() {
    let stats = run(Mode::Alc, 1, count(500), 7);
    assert!(stats.traces > 10, "too few unsatisfiable cases: {stats:?}");
}

#[test]
fn random_shiq_ontologies_are_traced_correctly() {
    let stats = run(Mode::Shiq, 2, count(500), 9);
    assert!(stats.traces > 10, "too few unsatisfiable cases: {stats:?}");
}

#[test]
fn random_sroiq_ontologies_are_traced_correctly() {
    let stats = run(Mode::Sroiq, 3, count(500), 10);
    assert!(stats.traces > 10, "too few unsatisfiable cases: {stats:?}");
}

#[test]
fn random_individual_ontologies_are_traced_correctly() {
    let stats = run(Mode::Shoiq, 4, count(500), 10);
    assert!(stats.traces > 10, "too few unsatisfiable cases: {stats:?}");
}

#[test]
fn random_data_ontologies_are_traced_correctly() {
    let stats = run(Mode::Data, 5, count(500), 8);
    assert!(stats.traces > 10, "too few unsatisfiable cases: {stats:?}");
}

#[test]
fn random_funcinv_ontologies_are_traced_correctly() {
    let stats = run(Mode::FuncInv, 7, count(500), 12);
    assert!(stats.traces > 10, "too few unsatisfiable cases: {stats:?}");
}

#[test]
fn random_rule_ontologies_are_traced_correctly() {
    let stats = run(Mode::Rules, 6, count(500), 9);
    assert!(stats.traces > 10, "too few unsatisfiable cases: {stats:?}");
}

#[test]
fn tracing_needs_the_option() {
    let ontology = parse("SubClassOf(:A ObjectComplementOf(:A))");
    let mut k = kb(&ontology, false);
    let a = class_term(&mut k, "A");
    assert!(k.trace_unsatisfiable(a).is_err());
    let mut k = kb(&ontology, true);
    let a = class_term(&mut k, "A");
    let trace = k.trace_unsatisfiable(a).unwrap().expect("unsatisfiable");
    assert!(trace.complete);
    assert_eq!(trace.axioms.len(), 1);
    let names: BTreeSet<_> = trace.axioms.iter().collect();
    assert_eq!(names.len(), 1);
}

/// The axioms of `trace` as functional-syntax-ish text, for assertions.
fn names(ontology: &Ontology, trace: &Trace) -> Vec<String> {
    let components = source_order(ontology);
    trace
        .axioms
        .iter()
        .map(|&i| format!("{:?}", components[i as usize].component))
        .collect()
}

fn unsat_trace(body: &str, class: &str) -> (Vec<String>, bool) {
    let ontology = parse(body);
    let mut k = kb(&ontology, true);
    let c = class_term(&mut k, class);
    let trace = k
        .trace_unsatisfiable(c)
        .unwrap()
        .expect("the class is unsatisfiable");
    (names(&ontology, &trace), trace.complete)
}

#[test]
fn a_justification_names_exactly_the_axioms_that_contributed() {
    let (axioms, complete) = unsat_trace(
        "SubClassOf(:A :B) SubClassOf(:B :C) DisjointClasses(:A :C) SubClassOf(:D :E)",
        "A",
    );
    assert!(complete);
    assert_eq!(axioms.len(), 3, "{axioms:?}");
    assert!(axioms
        .iter()
        .all(|a| !a.contains("#D") && !a.contains("#E")));
}

#[test]
fn tbox_absorption_keeps_the_axioms_it_used() {
    // The equivalence is expanded while absorbing the general axiom (step III); the range from
    // the TBox and the role hierarchy both take part too.
    let (axioms, complete) = unsat_trace(
        "EquivalentClasses(:B ObjectSomeValuesFrom(:r :C)) \
         SubClassOf(ObjectIntersectionOf(ObjectSomeValuesFrom(:r :C) ObjectSomeValuesFrom(:s :C)) owl:Nothing) \
         SubClassOf(:A ObjectSomeValuesFrom(:s :C)) SubClassOf(:A :B) \
         SubClassOf(:X :Y) \
         SubObjectPropertyOf(:s :t) SubClassOf(owl:Thing ObjectAllValuesFrom(:t :Z)) \
         SubClassOf(:Z owl:Nothing)",
        "A",
    );
    assert!(complete);
    assert!(
        axioms.len() >= 4 && axioms.iter().all(|a| !a.contains("#X")),
        "{axioms:?}"
    );
}

#[test]
fn data_and_rules_are_traced() {
    let (axioms, complete) = unsat_trace(
        "SubClassOf(:A DataSomeValuesFrom(:d xsd:integer)) \
         DataPropertyRange(:d xsd:string) SubClassOf(:B :C)",
        "A",
    );
    assert!(complete);
    assert_eq!(axioms.len(), 2, "{axioms:?}");
    let ontology = parse(
        "ClassAssertion(:A :a) SubClassOf(:B :C) \
         DLSafeRule(Body(ClassAtom(:A Variable(<urn:x>))) Head(ClassAtom(:Z Variable(<urn:x>)))) \
         DisjointClasses(:A :Z)",
    );
    let mut k = kb(&ontology, true);
    let trace = k.trace_inconsistent().unwrap().expect("inconsistent");
    assert!(trace.complete);
    let named = names(&ontology, &trace);
    assert_eq!(named.len(), 3, "{named:?}");
}

/// `gold-standard/sat-repros/cache-subsumption-differs-alc.ofn` has a TBox with no model (Pellet
/// says inconsistent), so `A0` is unsatisfiable and `A0 subClassOf A1` holds. With the concept
/// caches on, `is_satisfiable(A0)` used to cache `not(A0)` as `Top` before the TBox was known to
/// have no model, and `is_subclass_of(A0, A1)` then answered false (TASK-170). Every order of the
/// questions must give the answer of the tableau without caches and of a tracing run.
#[test]
fn a_subsumption_of_an_unsatisfiable_class_holds_without_caches_and_when_tracing() {
    let path = format!(
        "{}/gold-standard/sat-repros/cache-subsumption-differs-alc.ofn",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(path).unwrap();
    let ontology = ofn::reader::read(
        &mut text.as_bytes(),
        ParserConfiguration::new(Build::<RcStr>::new()),
    )
    .unwrap()
    .0;
    // The cached answer depends on what was asked before: try each combination of the earlier
    // questions.
    let answer = |mut k: KnowledgeBase<RcStr>, consistent: bool, satisfiable: bool| {
        let names: Vec<_> = (0..5)
            .map(|i| class_term(&mut k, &format!("A{i}")))
            .collect();
        if consistent {
            k.is_consistent().unwrap();
        }
        if satisfiable {
            assert!(!k.is_satisfiable(names[0]).unwrap());
        }
        k.is_subclass_of(names[0], names[1]).unwrap()
    };
    for (consistent, satisfiable) in [(false, false), (true, false), (false, true), (true, true)] {
        let cached = answer(kb(&ontology, false), consistent, satisfiable);
        let plain = answer(kb_without_caches(&ontology), consistent, satisfiable);
        let traced = answer(kb(&ontology, true), consistent, satisfiable);
        let case = format!("after consistent {consistent}, satisfiable {satisfiable}");
        assert!(
            plain,
            "an unsatisfiable class is below every class ({case})"
        );
        assert_eq!(cached, plain, "caches on ({case})");
        assert_eq!(traced, plain, "tracing ({case})");
    }
}

/// Found by the 15000-ontology run of TASK-195/198 (six of them, all of the same kind): the traced
/// axioms do entail `A0 below A4`, the tableau and the tracing run say so, and before TASK-174 the
/// cached KB of the sub-ontology said no (as Pellet's caches do: see `cache-subsumption-differs-shiq.ofn`).
/// The sub-ontology is still checked without caches here, which is what the trace is sufficient for.
#[test]
fn a_trace_is_sufficient_for_the_tableau_where_the_caches_differ() {
    let path = format!(
        "{}/gold-standard/sat-repros/cache-subsumption-differs-sroiq.ofn",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(path).unwrap();
    let ontology = ofn::reader::read(
        &mut text.as_bytes(),
        ParserConfiguration::new(Build::<RcStr>::new()),
    )
    .unwrap()
    .0;
    let mut traced = kb(&ontology, true);
    let (a, b) = (class_term(&mut traced, "A0"), class_term(&mut traced, "A4"));
    assert!(traced.is_subclass_of(a, b).unwrap());
    let trace = traced.trace_subclass(a, b).unwrap().expect("subsumption");
    assert!(trace.complete);
    let sub = sub_ontology(&ontology, &trace);
    let mut plain = kb_without_caches(&sub);
    let (a, b) = (class_term(&mut plain, "A0"), class_term(&mut plain, "A4"));
    assert!(plain.is_subclass_of(a, b).unwrap());
}

/// The axioms of the inconsistency of `body`, which must be complete.
fn inconsistent_trace(body: &str) -> Vec<String> {
    let ontology = parse(body);
    let mut k = kb(&ontology, true);
    let trace = k.trace_inconsistent().unwrap().expect("inconsistent");
    assert!(trace.complete);
    names(&ontology, &trace)
}

/// Found by the random data mode: the range is a union whose first disjunct is an intersection
/// of an enumeration (a disjunction itself), and the disjunctions inside it were not flattened,
/// so the datatype reasoner found a value for the literal in it and the ontology was consistent.
#[test]
fn a_data_range_with_a_union_over_an_enumerated_intersection_has_no_value_outside_it() {
    let body = "DataPropertyAssertion(:d :a \"s1\"^^xsd:string) \
         DataPropertyRange(:d DataUnionOf(DataIntersectionOf(xsd:integer \
         DataOneOf(\"s0\"^^xsd:string \"true\"^^xsd:boolean)) xsd:integer)) SubClassOf(:B :C)";
    let named = inconsistent_trace(body);
    assert_eq!(named.len(), 2, "{named:?}");
    assert!(named.iter().all(|a| !a.contains("#B")), "{named:?}");
}

/// Found by the random rule mode: an atom `r(x, y)` of a body held by an edge of a sub-role of
/// `r` without the sub-role axiom in the trace.
#[test]
fn a_rule_body_atom_over_a_sub_role_names_the_sub_role_axiom() {
    let named = inconsistent_trace(
        "SubObjectPropertyOf(:s :r) SubObjectPropertyOf(:t :u) ObjectPropertyAssertion(:s :a :b) \
         DLSafeRule(Body(ObjectPropertyAtom(:r Variable(<urn:x>) Variable(<urn:y>))) \
         Head(ClassAtom(:A Variable(<urn:x>)))) ClassAssertion(:B :a) DisjointClasses(:A :B)",
    );
    assert_eq!(named.len(), 5, "{named:?}");
    assert!(named.iter().all(|a| !a.contains("#t")), "{named:?}");
}

/// Found by the random rule mode: a rule is applied to the individuals there are, so the
/// axiom that first names an individual is part of what the rule's conclusion rests on.
#[test]
fn a_rule_instance_names_an_axiom_that_mentions_its_individual() {
    let named = inconsistent_trace(
        "SubClassOf(owl:Thing :A) SubClassOf(:B owl:Nothing) \
         DLSafeRule(Body(ClassAtom(:A Variable(<urn:x>))) Head(ClassAtom(:B Variable(<urn:x>)))) \
         ClassAssertion(:C :a) ClassAssertion(:D :z)",
    );
    assert_eq!(named.len(), 4, "{named:?}");
    assert!(named.iter().any(|a| a.contains("#a")), "{named:?}");
}

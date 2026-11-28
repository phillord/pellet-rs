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
//! A trace that is not `complete` (an untraced path took part) is counted but not checked.
//! `TRACING_RANDOM=n` runs `n` ontologies per mode instead of the default (500; 15000 per mode passes, TASK-195/198; with `TRACING_LIST` the skipped ontologies (too slow, or declined by the tableau, with the reason) are printed, the two shoiq ones of TASK-195 were one requeue loop, fixed in TASK-210).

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

/// An ontology the tableau cannot finish in this time (some random ones do not, with or without
/// tracing) is skipped.
const LIMIT: std::time::Duration = std::time::Duration::from_secs(3);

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
}

const CLASSES: u64 = 5;
const ROLES: u64 = 3;
const INDIVIDUALS: u64 = 3;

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
        let numbers = !matches!(self.mode, Mode::Alc);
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

    fn axiom(&mut self) -> String {
        let sroiq = matches!(self.mode, Mode::Sroiq | Mode::Shoiq);
        let roles = !matches!(self.mode, Mode::Alc);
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
}

/// A class's term in `kb`, made if the ontology does not mention it.
fn class_term(kb: &mut KnowledgeBase<RcStr>, name: &str) -> pellet::terms::TermId {
    let iri = Build::<RcStr>::new().iri(format!("http://example.org/t#{name}"));
    let id = kb.class(&iri);
    kb.terms.class(id)
}

/// `caches_agree`: whether to compare a KB with the caches on as well. Pellet's own caches answer
/// differently from its tableau with inverse roles and the port copies them (repro
/// `gold-standard/sat-repros/cache-subsumption-differs-shiq.ofn`, same answers from Pellet), so
/// only the modes without inverse roles are compared.
fn check_ontology(text: &str, caches_agree: bool, stats: &mut Stats) -> Result<(), Failure> {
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
    let consistent = match plain.is_consistent() {
        Ok(consistent) => consistent,
        Err(declined) => {
            stats.skipped += 1;
            if std::env::var_os("TRACING_LIST").is_some() {
                eprintln!("DECLINED ({declined:?})\n{text}");
            }
            return Ok(());
        }
    };
    let mut check = |trace: Option<Trace>,
                     what: &str,
                     holds: &dyn Fn(&Ontology) -> bool|
     -> Result<(), Failure> {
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
        match holds(&sub) {
            true => Ok(()),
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
    if consistent != traced.is_consistent()? {
        return Err("consistency differs under tracing".into());
    }
    if caches_agree && consistent != cached.is_consistent()? {
        return Err("consistency differs with the caches on".into());
    }
    if !consistent {
        let trace = traced.trace_inconsistent()?;
        check(trace, "inconsistency", &|sub| {
            !kb_without_caches(sub).is_consistent().unwrap_or(true)
        })?;
    }
    for (i, name) in names.iter().enumerate() {
        let sat = plain.is_satisfiable(pt[i])?;
        if sat != traced.is_satisfiable(tt[i])? {
            return Err(format!("{name}: satisfiability differs under tracing").into());
        }
        if caches_agree && sat != cached.is_satisfiable(ct[i])? {
            return Err(format!("{name}: satisfiability differs with the caches on").into());
        }
        if !sat {
            let trace = traced.trace_unsatisfiable(tt[i])?;
            let name = name.clone();
            check(trace, &format!("{name} unsatisfiable"), &|sub| {
                let mut k = kb_without_caches(sub);
                let t = class_term(&mut k, &name);
                // Where the test starts from the individuals (nominals about), an inconsistent
                // ABox is what closes it.
                !k.is_satisfiable(t).unwrap_or(true) || !k.is_consistent().unwrap_or(true)
            })?;
        }
        for (j, other) in names.iter().enumerate() {
            if i == j {
                continue;
            }
            let sub = plain.is_subclass_of(pt[i], pt[j])?;
            let sub_traced = traced.is_subclass_of(tt[i], tt[j])?;
            if sub != sub_traced {
                return Err(format!("{name} below {other} differs under tracing").into());
            }
            if caches_agree && sub != cached.is_subclass_of(ct[i], ct[j])? {
                return Err(format!("{name} below {other} differs with the caches on").into());
            }
            if sub {
                let trace = traced.trace_subclass(tt[i], tt[j])?;
                let (a, b) = (name.clone(), other.clone());
                check(trace, &format!("{name} below {other}"), &|s| {
                    let mut k = kb_without_caches(s);
                    let (x, y) = (class_term(&mut k, &a), class_term(&mut k, &b));
                    k.is_subclass_of(x, y).unwrap_or(false) || !k.is_consistent().unwrap_or(true)
                })?;
            }
        }
    }
    Ok(())
}

fn run(mode: Mode, seed: u64, count: u64, axioms: u64) -> Stats {
    let mut stats = Stats::default();
    let mut failures: Vec<String> = Vec::new();
    for n in 0..count {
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
        if let Err(failure) = check_ontology(&text, mode == Mode::Alc, &mut stats) {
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

/// A trace is checked against the tableau without caches: with inverse roles the concept caches
/// answer some subsumptions differently (see `cache-subsumption-differs-shiq.ofn`). This is
/// another such case, found by the 15000-ontology run of TASK-195/198 (six of them, all of the
/// same kind): the traced axioms do entail `A0 below A4`, the tableau and the tracing run say so,
/// the cached KB of the sub-ontology says no (as Pellet's caches would).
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

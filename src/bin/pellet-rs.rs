//! Command line front end, after Pellet's `pellet` script (`cli/`).
//!
//! `pellet-rs classify FILE` prints the class hierarchy, `pellet-rs realize FILE` the same with each class's direct instances, `pellet-rs properties FILE` the property hierarchies, `pellet-rs consistency FILE`
//! says whether the ontology has a model, `pellet-rs individuals FILE --instances CLASS` (or `--types`, `--values`, `--same-as`, ...)
//! asks about individuals, `pellet-rs expressivity FILE` prints its DL name,
//! `pellet-rs explain FILE --subclass A B` prints a minimal set of axioms that entail it. EL ontologies
//! are classified with the EL classifier, the rest with the tableau; what neither handles is declined, not answered.
//!
//! Exit codes (the table, with the reasons, is `docs/exit-codes.md`): 0 success, 1 file, parse or
//! output error (or a query naming what the ontology lacks), 2 usage error (clap's own code),
//! 3 `classify`, `realize`, `individuals` (except `--tsv`) or `explain` (except of the
//! inconsistency) on an inconsistent ontology (as Pellet, which reports an error), 4 stopped by
//! `--timeout` or Ctrl-C, 5 `explain` of something the ontology does not entail, 6 an ontology
//! (or an incomplete RDF parse of one) that neither classifier handles: declined, no answer
//! given. A reader that closes standard output early (`| head`) ends the run quietly;
//! diagnostics for a closed standard error are dropped.

// `eprintln!` panics when standard error is closed; use `diagnostic!`.
#![deny(clippy::print_stderr)]

use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Write};
use std::num::NonZeroUsize;
use std::path::PathBuf;
use std::process::ExitCode;
use std::rc::Rc;
use std::sync::{Arc, Mutex, OnceLock};
use std::time::{Duration, Instant};

use clap::{Parser, Subcommand, ValueEnum};
use horned_owl::io::ofn;
use horned_owl::io::ofn::writer::AsFunctional;
use horned_owl::model::{
    AnnotatedComponent, Build, ClassExpression, ComponentKind, Individual, Literal,
    ObjectPropertyExpression, RcStr, IRI,
};
use horned_owl::ontology::component_mapped::ComponentMappedOntology;
use pellet::imports::load_with_imports;
use pellet::kb::load::LoadWarning;
use pellet::reasoner::Ontology;
use pellet::syntax::{is_incomplete_parse, read_file, Syntax};
use pellet::OperandOrder;
use pellet::{
    axiom_report, classify_properties_with, classify_with, explain, explain_all, expressivity,
    ClassHierarchy, Entailment, Error, Interrupt, Justification, Options, PelletReasoner, Progress,
    ProgressMonitor,
};

#[derive(Parser)]
#[command(version, about = "A Rust port of the Pellet OWL reasoner")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Classify an ontology and print its class hierarchy
    Classify {
        #[command(flatten)]
        input: Input,
        /// Output format: Pellet's class tree, or the gold standard TSV for diffing with Pellet
        #[arg(long, value_enum, default_value_t = Output::Tree)]
        format: Output,
    },
    /// Classify and realise an ontology: print its class hierarchy with the direct instances of
    /// each class (exit code 3 if it is inconsistent, as Pellet's `realize`)
    Realize {
        #[command(flatten)]
        input: Input,
    },
    /// Print the property hierarchies, inverses, domains and ranges as the gold standard TSV
    /// (`gold-standard/PropertyTsv.java`) for diffing with Pellet's
    Properties {
        #[command(flatten)]
        input: Input,
    },
    /// Print whether the ontology is consistent
    Consistency {
        #[command(flatten)]
        input: Input,
    },
    /// Print a minimal set of axioms (a justification) for an entailment, in functional syntax
    /// (exit code 5 if the ontology does not entail it, 3 if it is inconsistent and the question
    /// is not `--inconsistent`)
    Explain {
        #[command(flatten)]
        input: Input,
        #[command(flatten)]
        target: Target,
        /// Print every justification, not one
        #[arg(long)]
        all: bool,
        /// With `--all`, stop after this many justifications (at least 1)
        #[arg(long, value_name = "N", requires = "all")]
        max: Option<NonZeroUsize>,
    },
    /// Ask about individuals: instances of a class, types, property values, same and different
    /// individuals (a list of IRIs, or `true` or `false`; exit code 1 if the ontology has no
    /// such individual or property)
    Individuals {
        #[command(flatten)]
        input: Input,
        #[command(flatten)]
        query: Query,
        /// For `--instances` and `--types`: only the direct ones (most specific)
        #[arg(long)]
        direct: bool,
    },
    /// Report which axioms are loaded, ignored (annotations, imports) or unsupported (they make
    /// the other commands decline the ontology)
    Axioms {
        #[command(flatten)]
        input: Input,
    },
    /// Print the DL expressivity of the ontology, as Pellet's `Expressivity: ...` line
    Expressivity {
        #[command(flatten)]
        input: Input,
    },
}

/// What to ask about the individuals: exactly one of these.
#[derive(clap::Args)]
#[group(required = true, multiple = false)]
struct Query {
    /// The individuals that are instances of this class (an IRI)
    #[arg(long, value_name = "CLASS")]
    instances: Option<String>,
    /// The classes this individual (an IRI) is an instance of
    #[arg(long, value_name = "INDIVIDUAL")]
    types: Option<String>,
    /// The individuals related to the first (an IRI) by the object property (an IRI)
    #[arg(long, num_args = 2, value_names = ["INDIVIDUAL", "PROPERTY"])]
    values: Option<Vec<String>>,
    /// The literals related to the first (an IRI) by the data property (an IRI)
    #[arg(long, num_args = 2, value_names = ["INDIVIDUAL", "PROPERTY"])]
    data_values: Option<Vec<String>>,
    /// Is `PROPERTY(INDIVIDUAL, VALUE)` entailed?
    #[arg(long, num_args = 3, value_names = ["INDIVIDUAL", "PROPERTY", "VALUE"])]
    has_value: Option<Vec<String>>,
    /// The individuals entailed to be the same as this one (an IRI)
    #[arg(long, value_name = "INDIVIDUAL")]
    same_as: Option<String>,
    /// The individuals entailed to be different from this one (an IRI)
    #[arg(long, value_name = "INDIVIDUAL")]
    different_from: Option<String>,
    /// Are the two individuals entailed to be the same?
    #[arg(long, num_args = 2, value_names = ["A", "B"])]
    is_same: Option<Vec<String>>,
    /// Are the two individuals entailed to be different?
    #[arg(long, num_args = 2, value_names = ["A", "B"])]
    is_different: Option<Vec<String>>,
    /// Everything, as the gold standard TSV (`gold-standard/AboxTsv.java`) for diffing with
    /// Pellet's: direct types, direct instances, same, different and property values
    #[arg(long)]
    tsv: bool,
}

/// What to explain: exactly one of these.
#[derive(clap::Args)]
#[group(required = true, multiple = false)]
struct Target {
    /// Why the ontology is inconsistent
    #[arg(long)]
    inconsistent: bool,
    /// Why this class (an IRI) is unsatisfiable
    #[arg(long, value_name = "CLASS")]
    unsatisfiable: Option<String>,
    /// Why the first class (an IRI) is a subclass of the second
    #[arg(long, num_args = 2, value_names = ["SUB", "SUP"])]
    subclass: Option<Vec<String>>,
    /// Why the individual (an IRI) is an instance of the class (an IRI)
    #[arg(long, num_args = 2, value_names = ["INDIVIDUAL", "CLASS"])]
    instance: Option<Vec<String>>,
}

impl Target {
    fn entailment(&self) -> Entailment<RcStr> {
        let build = Build::<RcStr>::new();
        let class = |iri: &String| ClassExpression::Class(build.class(iri.as_str()));
        if let Some(c) = &self.unsatisfiable {
            Entailment::Unsatisfiable(class(c))
        } else if let Some([sub, sup]) = self.subclass.as_deref() {
            Entailment::SubClassOf {
                sub: class(sub),
                sup: class(sup),
            }
        } else if let Some([individual, c]) = self.instance.as_deref() {
            Entailment::ClassAssertion {
                individual: Individual::Named(build.named_individual(individual.as_str())),
                class: class(c),
            }
        } else {
            Entailment::Inconsistent
        }
    }
}

/// `justification` in functional syntax.
fn render(justification: &Justification<RcStr>) -> Result<String, Failure> {
    let ontology: ComponentMappedOntology<RcStr, Rc<AnnotatedComponent<RcStr>>> =
        justification.iter().cloned().collect();
    let bytes = ofn::writer::write(Vec::new(), &ontology, None)
        .map_err(|e| Failure(exit::FAILED, format!("cannot write the justification: {e}")))?;
    Ok(String::from_utf8_lossy(&bytes).into_owned())
}

/// The gold standard TSV of an inconsistent ontology.
const INCONSISTENT_TSV: &str = "consistent\tfalse\n";

/// The answer to a [`Query`].
enum Answer {
    Flag(bool),
    Names(BTreeSet<IRI<RcStr>>),
    Literals(BTreeSet<Literal<RcStr>>),
    Text(String),
}

impl Query {
    /// Run the query; `None` if it names an individual or property the ontology lacks.
    fn run(&self, r: &mut PelletReasoner<RcStr>, direct: bool) -> Result<Option<Answer>, Error> {
        let build = Build::<RcStr>::new();
        let iri = |s: &String| build.iri(s.as_str());
        let property = |s: &String| {
            ObjectPropertyExpression::ObjectProperty(build.object_property(s.as_str()))
        };
        let flag = |b: Option<bool>| b.map(Answer::Flag);
        let names = |n: Option<BTreeSet<IRI<RcStr>>>| n.map(Answer::Names);
        Ok(if self.tsv {
            // like the other gold standard TSVs, which record an inconsistent ontology
            let text = match r.individuals_tsv() {
                Err(Error::Inconsistent) => INCONSISTENT_TSV.to_string(),
                other => other?,
            };
            return Ok(Some(Answer::Text(text)));
        } else if let Some(c) = &self.instances {
            let class = ClassExpression::Class(build.class(c.as_str()));
            Some(Answer::Names(r.instances(&class, direct)?))
        } else if let Some(i) = &self.types {
            names(r.types(&iri(i), direct)?)
        } else if let Some([i, p]) = self.values.as_deref() {
            names(r.property_values(&iri(i), &property(p))?)
        } else if let Some([i, p]) = self.data_values.as_deref() {
            r.data_property_values(&iri(i), &build.data_property(p.as_str()))?
                .map(Answer::Literals)
        } else if let Some([i, p, v]) = self.has_value.as_deref() {
            flag(r.has_property_value(&iri(i), &property(p), &iri(v))?)
        } else if let Some(i) = &self.same_as {
            names(r.same_individuals(&iri(i))?)
        } else if let Some(i) = &self.different_from {
            names(r.different_individuals(&iri(i))?)
        } else if let Some([a, b]) = self.is_same.as_deref() {
            flag(r.is_same_individual(&iri(a), &iri(b))?)
        } else if let Some([a, b]) = self.is_different.as_deref() {
            flag(r.is_different_individual(&iri(a), &iri(b))?)
        } else {
            unreachable!("clap requires one query")
        })
    }
}

#[derive(clap::Args)]
struct Input {
    /// Ontology file
    file: PathBuf,
    /// Input syntax (ofn, owx, rdf or omn); by default chosen from the file extension
    #[arg(long = "input-format", value_parser = clap::value_parser!(Syntax))]
    syntax: Option<Syntax>,
    /// OASIS XML catalog: also load the `owl:imports` closure from the files it maps, offline,
    /// merged into one ontology (nothing is fetched; an unmapped import is an error). Without
    /// it imports are ignored. The syntax of each document is then detected, not `--input-format`.
    #[arg(long, value_name = "PATH", conflicts_with = "syntax")]
    catalog: Option<PathBuf>,
    /// Do not use the concept caches and pseudo-models of the tableau (answers are the same,
    /// only slower; a debugging switch)
    #[arg(long)]
    no_caches: bool,
    /// `explain`: find justifications by the black box alone, without the tracing run that
    /// names the axioms of the contradiction first (same justifications, more tests)
    #[arg(long)]
    black_box: bool,
    /// Place every class with both taxonomy searches, as Pellet does with USE_CD_CLASSIFICATION
    /// off (default: skip the searches told subsumers make unnecessary; a debugging switch)
    #[arg(long)]
    no_cd: bool,
    /// Stop after this many seconds (exit code 4)
    #[arg(long, value_name = "SECONDS", value_parser = parse_timeout)]
    timeout: Option<Duration>,
    /// Order of the operands of and/or, so of the disjunctions searched: desc (default) or asc
    /// (term id). Answers are the same, times can differ widely; a debugging and timing switch
    #[arg(long, value_name = "ORDER", default_value = "desc")]
    operand_order: OperandOrder,
    /// Let only older nodes block outside a node's ancestors, from the start. Answers are the
    /// same, times can differ; a debugging and timing switch
    #[arg(long)]
    order_blockers: bool,
    /// Print the progress of the tableau to standard error
    #[arg(long)]
    progress: bool,
}

/// A line on standard error, dropped if it cannot be written: there is nowhere to say so.
macro_rules! diagnostic {
    ($($arg:tt)*) => {{
        let _ = writeln!(io::stderr(), $($arg)*);
    }};
}

/// The [`Interrupt`] that Ctrl-C triggers. The handler is installed on first use, which is after
/// the file is parsed (parsing cannot be stopped, so there Ctrl-C keeps its default effect;
/// loading it into the knowledge base can, as can everything after); a
/// second Ctrl-C ends the process at once.
fn sigint_interrupt() -> Interrupt {
    static HANDLE: OnceLock<Interrupt> = OnceLock::new();
    HANDLE
        .get_or_init(|| {
            let interrupt = Interrupt::default();
            let handle = interrupt.clone();
            let installed = ctrlc::set_handler(move || {
                if handle.is_cancelled() {
                    std::process::exit(130);
                }
                handle.cancel();
            });
            if let Err(e) = installed {
                diagnostic!("pellet-rs: no Ctrl-C handler: {e}");
            }
            interrupt
        })
        .clone()
}

/// A `--timeout` value: a finite, non-negative number of seconds that fits a `Duration`.
fn parse_timeout(text: &str) -> Result<Duration, String> {
    let seconds: f64 = text.parse().map_err(|e| format!("not a number: {e}"))?;
    Duration::try_from_secs_f64(seconds).map_err(|e| e.to_string())
}

/// The axiom type as OWL names it, e.g. `SubClassOf`.
fn kind_name(kind: ComponentKind) -> String {
    format!("{kind:?}")
        .trim_start_matches("ComponentKind::")
        .to_string()
}

/// How often each (kind, reason) occurs among `unsupported`.
fn group(unsupported: &[LoadWarning]) -> BTreeMap<(ComponentKind, &str), usize> {
    let mut counts = BTreeMap::new();
    for w in unsupported {
        *counts.entry((w.kind, w.message.as_str())).or_default() += 1;
    }
    counts
}

/// Each unsupported axiom (kind and reason, with how often) on standard error.
fn print_unsupported(unsupported: &[LoadWarning]) {
    for ((kind, message), n) in group(unsupported) {
        diagnostic!(
            "pellet-rs: unsupported: {} (x{n}): {message}",
            kind_name(kind)
        );
    }
}

/// Each warning (something ignored on purpose, as Pellet does) on standard error.
fn print_warnings(warnings: &[LoadWarning]) {
    for w in warnings {
        diagnostic!("pellet-rs: warning: {}: {}", kind_name(w.kind), w.message);
    }
}

/// How often a `PELLET_PROF` run without `--progress` says where it is.
const HEARTBEAT: Duration = Duration::from_secs(60);

/// Prints reports to standard error: all of them (`--progress`), or one every [`HEARTBEAT`]
/// with the phase timers and counters so far (`PELLET_PROF`), so that a run that is killed
/// has said how far it got.
struct PrintProgress {
    /// When the last heartbeat was; `None` to print every report.
    heartbeat: Option<Mutex<Instant>>,
}

impl PrintProgress {
    /// The monitor a run wants, if any.
    fn wanted(every_report: bool) -> Option<Arc<dyn ProgressMonitor>> {
        let heartbeat = match (every_report, pellet::prof::is_on()) {
            (true, _) => None,
            (false, true) => Some(Mutex::new(Instant::now())),
            (false, false) => return None,
        };
        Some(Arc::new(PrintProgress { heartbeat }))
    }
}

impl ProgressMonitor for PrintProgress {
    fn progress(&self, p: &Progress) {
        if let Some(last) = &self.heartbeat {
            let mut last = last.lock().expect("heartbeat");
            if last.elapsed() < HEARTBEAT {
                return;
            }
            *last = Instant::now();
        }
        diagnostic!(
            "pellet-rs: {} of {} classes, {} tests, {} expansions, {} backtracks, \
             {} EL pairs, {} EL concepts",
            p.classes_done,
            p.classes_total,
            p.tests,
            p.expansions,
            p.backtracks,
            p.el_pairs,
            p.el_concepts
        );
        if self.heartbeat.is_some() {
            diagnostic!("{}", pellet::prof::report().trim_end());
        }
    }
}

#[derive(Clone, Copy, ValueEnum)]
enum Output {
    Tree,
    Tsv,
}

/// The exit codes. `docs/exit-codes.md` has the table; keep the two in step. Usage errors exit
/// 2 too, but clap does that itself.
mod exit {
    pub const FAILED: u8 = 1;
    pub const INCONSISTENT: u8 = 3;
    pub const STOPPED: u8 = 4;
    pub const NOT_ENTAILED: u8 = 5;
    pub const DECLINED: u8 = 6;
}

/// A failure, with the exit code it ends the program with.
struct Failure(u8, String);

/// Standard output failed. A reader that has gone (a closed pipe) wants no more and is not an
/// error: exit code 0, which says nothing.
impl From<io::Error> for Failure {
    fn from(e: io::Error) -> Self {
        let code = u8::from(e.kind() != io::ErrorKind::BrokenPipe);
        Failure(code, format!("cannot write the output: {e}"))
    }
}

impl Input {
    fn load(&self) -> Result<Ontology, Failure> {
        // an incomplete RDF parse is declined like a non-EL ontology: no answer is given
        let fail = |e: String| {
            Failure(
                if is_incomplete_parse(&e) {
                    exit::DECLINED
                } else {
                    exit::FAILED
                },
                e,
            )
        };
        match &self.catalog {
            Some(catalog) => load_with_imports(&self.file, catalog),
            None => {
                let syntax = match self.syntax {
                    Some(s) => s,
                    None => Syntax::from_path(&self.file)
                        .map_err(|m| Failure(exit::FAILED, format!("{m}; use --input-format")))?,
                };
                read_file(&self.file, syntax)
            }
        }
        .map_err(fail)
    }

    fn options(&self) -> Options {
        Options {
            caching: !self.no_caches,
            glass_box: !self.black_box,
            cd_classification: !self.no_cd,
            operand_order: self.operand_order,
            order_blockers: self.order_blockers,
            timeout: self.timeout,
            interrupt: sigint_interrupt(),
            monitor: PrintProgress::wanted(self.progress),
            ..Default::default()
        }
    }

    /// The failure for a run that ended in `error`: inconsistency, a stop, or a decline.
    fn failure(&self, error: Error) -> Failure {
        let code = match error {
            Error::Inconsistent => exit::INCONSISTENT,
            Error::Interrupted(_) => exit::STOPPED,
            _ => exit::DECLINED,
        };
        Failure(code, format!("{}: {error}", self.file.display()))
    }

    /// Load and classify, declining what neither classifier handles. `None` if the ontology is
    /// inconsistent.
    fn classify(&self) -> Result<Option<ClassHierarchy<RcStr>>, Failure> {
        let t = pellet::prof::time(pellet::prof::Phase::Load);
        let ontology = self.load()?;
        drop(t);
        let _t = pellet::prof::time(pellet::prof::Phase::ClassifyAll);
        let hierarchy = match classify_with(&ontology, self.options()) {
            Ok(hierarchy) => Some(hierarchy),
            Err(Error::Inconsistent) => None,
            Err(e) => {
                if e.interruption().is_none() {
                    // the error names the first thing declined; say all of it
                    print_unsupported(&axiom_report(&ontology).unsupported);
                }
                return Err(self.failure(e));
            }
        };
        print_classification_warnings(hierarchy.as_ref(), &ontology);
        Ok(hierarchy)
    }
}

/// The warnings of the classification of `ontology`, which an inconsistent one does not have.
fn print_classification_warnings(hierarchy: Option<&ClassHierarchy<RcStr>>, ontology: &Ontology) {
    match hierarchy {
        Some(h) => print_warnings(h.warnings()),
        None => print_warnings(&axiom_report(ontology).warnings),
    }
}

/// The `classify` command.
fn classify(input: &Input, format: Output, out: &mut impl Write) -> Result<(), Failure> {
    let hierarchy = input.classify()?;
    let _t = pellet::prof::time(pellet::prof::Phase::Output);
    match (format, hierarchy) {
        (Output::Tsv, Some(h)) => write!(out, "{}", h.to_tsv())?,
        (Output::Tsv, None) => write!(out, "{INCONSISTENT_TSV}")?,
        (Output::Tree, Some(h)) => write!(out, "{}", h.to_tree())?,
        (Output::Tree, None) => return Err(input.failure(Error::Inconsistent)),
    }
    Ok(())
}

/// Run the command, writing its answer to `out` (never `print!`, which panics on a closed pipe).
fn run(cli: Cli, out: &mut impl Write) -> Result<(), Failure> {
    match cli.command {
        Command::Classify { input, format } => {
            // Reported for a run that failed (`--timeout`, say) too.
            let result = classify(&input, format, out);
            if pellet::prof::is_on() {
                diagnostic!("{}", pellet::prof::report().trim_end());
            }
            result?;
        }
        Command::Realize { input } => {
            let Some(hierarchy) = input.classify()? else {
                return Err(input.failure(Error::Inconsistent));
            };
            write!(out, "{}", hierarchy.to_realized_tree())?;
        }
        Command::Properties { input } => {
            let ontology = input.load()?;
            let (classes, properties) = classify_properties_with(&ontology, input.options())
                .map_err(|e| input.failure(e))?;
            print_classification_warnings(classes.as_ref(), &ontology);
            write!(out, "{}", properties.to_tsv())?;
        }
        Command::Consistency { input } => {
            let consistent = input.classify()?.is_some();
            let answer = if consistent { "Yes" } else { "No" };
            writeln!(out, "Consistent: {answer}")?;
        }
        Command::Explain {
            input,
            target,
            all,
            max,
        } => {
            let (ontology, entailment) = (input.load()?, target.entailment());
            let found = if all {
                let max = max.map(NonZeroUsize::get);
                let e = explain_all(&ontology, &entailment, max, input.options())
                    .map_err(|e| input.failure(e))?;
                if let Some(why) = e.stopped {
                    diagnostic!("pellet-rs: search {why}; there may be more justifications");
                }
                e.justifications
            } else {
                explain(&ontology, &entailment, input.options())
                    .map_err(|e| input.failure(e))?
                    .into_iter()
                    .collect()
            };
            if found.is_empty() {
                return Err(Failure(
                    exit::NOT_ENTAILED,
                    format!("{}: not entailed", input.file.display()),
                ));
            }
            for (n, j) in found.iter().enumerate() {
                writeln!(out, "Justification {}:\n{}", n + 1, render(j)?)?;
            }
        }
        Command::Individuals {
            input,
            query,
            direct,
        } => {
            let mut reasoner = PelletReasoner::with_options(input.load()?, input.options());
            if !query.tsv {
                print_warnings(reasoner.warnings().map_err(|e| input.failure(e))?);
            }
            let answer = query
                .run(&mut reasoner, direct)
                .map_err(|e| input.failure(e))?;
            match answer {
                Some(Answer::Flag(b)) => writeln!(out, "{b}")?,
                Some(Answer::Text(text)) => write!(out, "{text}")?,
                Some(Answer::Names(names)) => {
                    for n in names {
                        writeln!(out, "{n}")?;
                    }
                }
                Some(Answer::Literals(ls)) => {
                    for l in ls {
                        writeln!(out, "{}", l.as_functional())?;
                    }
                }
                None => {
                    return Err(Failure(
                        exit::FAILED,
                        format!("{}: no such individual or property", input.file.display()),
                    ))
                }
            }
        }
        Command::Axioms { input } => {
            let report = axiom_report(&input.load()?);
            for (kind, n) in &report.loaded {
                writeln!(out, "loaded\t{}\t{n}", kind_name(*kind))?;
            }
            for (kind, (n, why)) in &report.ignored {
                writeln!(out, "ignored\t{}\t{n}\t{why}", kind_name(*kind))?;
            }
            for w in &report.warnings {
                writeln!(out, "warning\t{}\t{}", kind_name(w.kind), w.message)?;
            }
            for ((kind, message), n) in group(&report.unsupported) {
                writeln!(out, "unsupported\t{}\t{n}\t{message}", kind_name(kind))?;
            }
        }
        Command::Expressivity { input } => {
            let (ex, warnings) = expressivity(&input.load()?);
            for w in warnings {
                diagnostic!(
                    "pellet-rs: not covered by the expressivity: {:?}: {}",
                    w.kind,
                    w.message
                );
            }
            writeln!(out, "Expressivity: {ex}")?;
        }
    }
    out.flush()?;
    Ok(())
}

// With `--features alloc-profile` (TASK-218): counts and attributes allocations, reported on stderr.
#[cfg(feature = "alloc-profile")]
#[global_allocator]
static ALLOC: pellet::alloc_profile::Profiler = pellet::alloc_profile::Profiler;

fn main() -> ExitCode {
    let result = run(Cli::parse(), &mut io::stdout().lock());
    #[cfg(feature = "alloc-profile")]
    pellet::alloc_profile::report_from_env();
    match result {
        Ok(()) | Err(Failure(0, _)) => ExitCode::SUCCESS,
        Err(Failure(code, message)) => {
            diagnostic!("pellet-rs: {message}");
            ExitCode::from(code)
        }
    }
}

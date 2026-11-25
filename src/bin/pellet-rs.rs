//! Command line front end, after Pellet's `pellet` script (`cli/`).
//!
//! `pellet-rs classify FILE` prints the class hierarchy, `pellet-rs properties FILE` the property hierarchies, `pellet-rs consistency FILE`
//! says whether the ontology has a model, `pellet-rs expressivity FILE` prints its DL name. EL ontologies
//! are classified with the EL classifier, the rest with the tableau (no individuals, nominals or
//! datatypes yet); what neither handles is declined, not answered.
//!
//! Exit codes: 0 success, 1 usage, file or parse error, 2 ontology neither classifier handles,
//! 3 `classify` on an inconsistent ontology (as Pellet, which reports an error), 4 stopped by
//! `--timeout`.

use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::Arc;
use std::time::Duration;

use clap::{Parser, Subcommand, ValueEnum};
use pellet::imports::load_with_imports;
use pellet::reasoner::Ontology;
use pellet::syntax::{is_incomplete_parse, read_file, Syntax};
use pellet::{
    classify_properties_with, classify_with, expressivity, ClassHierarchy, Options, Progress,
    ProgressMonitor, Unsupported,
};

#[derive(Parser)]
#[command(
    version,
    about = "A Rust port of the Pellet OWL reasoner (EL, and DL without individuals or datatypes)"
)]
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
    /// Print the DL expressivity of the ontology, as Pellet's `Expressivity: ...` line
    Expressivity {
        #[command(flatten)]
        input: Input,
    },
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
    /// Stop after this many seconds (exit code 4)
    #[arg(long, value_name = "SECONDS")]
    timeout: Option<f64>,
    /// Print the progress of the tableau to standard error
    #[arg(long)]
    progress: bool,
}

/// Prints each report to standard error (`--progress`).
struct PrintProgress;

impl ProgressMonitor for PrintProgress {
    fn progress(&self, p: &Progress) {
        eprintln!(
            "pellet-rs: {} of {} classes, {} tests, {} expansions, {} backtracks",
            p.classes_done, p.classes_total, p.tests, p.expansions, p.backtracks
        );
    }
}

#[derive(Clone, Copy, ValueEnum)]
enum Output {
    Tree,
    Tsv,
}

/// A failure, with the exit code it ends the program with.
struct Failure(u8, String);

impl Input {
    fn load(&self) -> Result<Ontology, Failure> {
        // an incomplete RDF parse is declined (2) like a non-EL ontology: no answer is given
        let fail = |e: String| Failure(if is_incomplete_parse(&e) { 2 } else { 1 }, e);
        match &self.catalog {
            Some(catalog) => load_with_imports(&self.file, catalog),
            None => {
                let syntax = match self.syntax {
                    Some(s) => s,
                    None => Syntax::from_path(&self.file)
                        .map_err(|m| Failure(1, format!("{m}; use --input-format")))?,
                };
                read_file(&self.file, syntax)
            }
        }
        .map_err(fail)
    }

    fn options(&self) -> Options {
        Options {
            caching: !self.no_caches,
            timeout: self.timeout.map(Duration::from_secs_f64),
            monitor: self
                .progress
                .then(|| Arc::new(PrintProgress) as Arc<dyn ProgressMonitor>),
            ..Default::default()
        }
    }

    /// The failure for a run that ended in `error`: a stop, or a decline.
    fn failure(&self, error: Unsupported) -> Failure {
        let code = if error.interruption().is_some() { 4 } else { 2 };
        Failure(code, format!("{}: {error}", self.file.display()))
    }

    /// Load and classify, declining what neither classifier handles.
    fn classify(&self) -> Result<ClassHierarchy<horned_owl::model::RcStr>, Failure> {
        classify_with(&self.load()?, self.options()).map_err(|e| self.failure(e))
    }
}

fn run(cli: Cli) -> Result<(), Failure> {
    match cli.command {
        Command::Classify { input, format } => {
            let hierarchy = input.classify()?;
            match format {
                Output::Tsv => print!("{}", hierarchy.to_tsv()),
                Output::Tree => match hierarchy.to_tree() {
                    Some(tree) => print!("{tree}"),
                    None => {
                        return Err(Failure(
                            3,
                            format!("{}: ontology is inconsistent", input.file.display()),
                        ))
                    }
                },
            }
        }
        Command::Properties { input } => {
            let (classes, properties) = classify_properties_with(&input.load()?, input.options())
                .map_err(|e| input.failure(e))?;
            print!("{}", properties.to_tsv(classes.is_consistent()));
        }
        Command::Consistency { input } => {
            let consistent = input.classify()?.is_consistent();
            println!("Consistent: {}", if consistent { "Yes" } else { "No" });
        }
        Command::Expressivity { input } => {
            let (ex, warnings) = expressivity(&input.load()?);
            for w in warnings {
                eprintln!(
                    "pellet-rs: not covered by the expressivity: {:?}: {}",
                    w.kind, w.message
                );
            }
            println!("Expressivity: {ex}");
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    match run(Cli::parse()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(Failure(code, message)) => {
            eprintln!("pellet-rs: {message}");
            ExitCode::from(code)
        }
    }
}

//! Command line front end, after Pellet's `pellet` script (`cli/`).
//!
//! `pellet-rs classify FILE` prints the class hierarchy, `pellet-rs consistency FILE`
//! says whether the ontology has a model. The EL milestone reasons about EL ontologies
//! only; anything else is declined, not answered.
//!
//! Exit codes: 0 success, 1 usage, file or parse error, 2 ontology outside EL,
//! 3 `classify` on an inconsistent ontology (as Pellet, which reports an error).

use std::fs::File;
use std::io::BufReader;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::{Parser, Subcommand, ValueEnum};
use horned_owl::io::{ofn, omn, owx, rdf, ParserConfiguration, RDFParserConfiguration};
use horned_owl::model::RcAnnotatedComponent;
use pellet::imports::load_with_imports;
use pellet::reasoner::Ontology;
use pellet::{classify, ClassHierarchy};

#[derive(Parser)]
#[command(
    version,
    about = "A Rust port of the Pellet OWL reasoner (EL ontologies only for now)"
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
        /// Output format: Pellet's class tree, or the oracle TSV for diffing with Pellet
        #[arg(long, value_enum, default_value_t = Output::Tree)]
        format: Output,
    },
    /// Print whether the ontology is consistent
    Consistency {
        #[command(flatten)]
        input: Input,
    },
}

#[derive(clap::Args)]
struct Input {
    /// Ontology file
    file: PathBuf,
    /// Input syntax; by default chosen from the file extension
    #[arg(long = "input-format", value_enum)]
    syntax: Option<Syntax>,
    /// OASIS XML catalog: also load the `owl:imports` closure from the files it maps, offline,
    /// merged into one ontology (nothing is fetched; an unmapped import is an error). Without
    /// it imports are ignored. The syntax of each document is then detected, not `--input-format`.
    #[arg(long, value_name = "PATH", conflicts_with = "syntax")]
    catalog: Option<PathBuf>,
}

#[derive(Clone, Copy, ValueEnum)]
enum Output {
    Tree,
    Tsv,
}

#[derive(Clone, Copy, ValueEnum)]
enum Syntax {
    /// OWL functional syntax (.ofn)
    Ofn,
    /// OWL/XML (.owx)
    Owx,
    /// RDF/XML (.owl, .rdf)
    Rdf,
    /// Manchester syntax (.omn)
    Omn,
}

impl Syntax {
    fn from_path(path: &Path) -> Result<Self, String> {
        let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
        match ext.to_ascii_lowercase().as_str() {
            "ofn" => Ok(Self::Ofn),
            "owx" => Ok(Self::Owx),
            "owl" | "rdf" => Ok(Self::Rdf),
            "omn" => Ok(Self::Omn),
            _ => Err(format!(
                "cannot tell the syntax of {} from its extension; use --input-format",
                path.display()
            )),
        }
    }
}

/// A failure, with the exit code it ends the program with.
struct Failure(u8, String);

impl Input {
    fn load(&self) -> Result<Ontology, Failure> {
        if let Some(catalog) = &self.catalog {
            return load_with_imports(&self.file, catalog)
                .map_err(|e| Failure(1, format!("{}: {e}", self.file.display())));
        }
        let syntax = match self.syntax {
            Some(s) => s,
            None => Syntax::from_path(&self.file).map_err(|m| Failure(1, m))?,
        };
        let file = File::open(&self.file)
            .map_err(|e| Failure(1, format!("{}: {e}", self.file.display())))?;
        read(BufReader::new(file), syntax)
            .map_err(|e| Failure(1, format!("{}: {e}", self.file.display())))
    }

    /// Load and classify, declining what is not EL.
    fn classify(&self) -> Result<ClassHierarchy<horned_owl::model::RcStr>, Failure> {
        classify(&self.load()?).map_err(|e| Failure(2, format!("{}: {e}", self.file.display())))
    }
}

fn read(mut input: BufReader<File>, syntax: Syntax) -> Result<Ontology, String> {
    let config = ParserConfiguration::default();
    match syntax {
        Syntax::Ofn => ofn::reader::read(&mut input, config).map(|o| o.0),
        Syntax::Owx => owx::reader::read(&mut input, config).map(|o| o.0),
        Syntax::Omn => omn::reader::read(input, config).map(|o| o.0),
        Syntax::Rdf => {
            let (o, incomplete) = rdf::reader::read::<_, RcAnnotatedComponent, _, _>(
                &mut input,
                RDFParserConfiguration::default(),
            )
            .map_err(|e| e.to_string())?;
            if !incomplete.is_complete() {
                eprintln!("warning: incomplete RDF parse (some triples not mapped to axioms)");
            }
            Ok(o.into())
        }
    }
    .map_err(|e| e.to_string())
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
        Command::Consistency { input } => {
            let consistent = input.classify()?.is_consistent();
            println!("Consistent: {}", if consistent { "Yes" } else { "No" });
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

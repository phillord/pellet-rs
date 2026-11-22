//! Reading an ontology file in one of the OWL syntaxes horned-owl reads.

use std::fs::File;
use std::io::BufReader;
use std::path::Path;
use std::str::FromStr;

use horned_owl::io::{ofn, omn, owx, rdf, ParserConfiguration, RDFParserConfiguration};
use horned_owl::model::RcAnnotatedComponent;

use crate::reasoner::Ontology;

/// A concrete syntax of OWL.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Syntax {
    /// OWL functional syntax (`.ofn`)
    Ofn,
    /// OWL/XML (`.owx`)
    Owx,
    /// RDF/XML (`.owl`, `.rdf`)
    Rdf,
    /// Manchester syntax (`.omn`)
    Omn,
}

impl Syntax {
    /// The syntax a file extension suggests.
    pub fn from_path(path: &Path) -> Result<Self, String> {
        let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
        match ext.to_ascii_lowercase().as_str() {
            "ofn" => Ok(Self::Ofn),
            "owx" => Ok(Self::Owx),
            "owl" | "rdf" => Ok(Self::Rdf),
            "omn" => Ok(Self::Omn),
            _ => Err(format!(
                "cannot tell the syntax of {} from its extension",
                path.display()
            )),
        }
    }
}

impl FromStr for Syntax {
    type Err = String;

    /// The names `ofn`, `owx`, `rdf` and `omn`.
    fn from_str(name: &str) -> Result<Self, String> {
        match name {
            "ofn" => Ok(Self::Ofn),
            "owx" => Ok(Self::Owx),
            "rdf" => Ok(Self::Rdf),
            "omn" => Ok(Self::Omn),
            _ => Err(format!("unknown syntax {name}: use ofn, owx, rdf or omn")),
        }
    }
}

/// An ontology read from a file. `complete` is false if an RDF parse left triples
/// unmapped to axioms (so the ontology is missing some of the document's content).
pub struct Read {
    pub ontology: Ontology,
    pub complete: bool,
}

/// What an error from [`read_file`] or `load_with_imports` says when the cause is an incomplete
/// RDF parse; test with [`is_incomplete_parse`].
const INCOMPLETE_PARSE: &str = "incomplete RDF parse (some triples not mapped to axioms)";

/// Whether `error`, from [`read_file`] or `imports::load_with_imports`, is the refusal of an
/// incomplete RDF parse, as opposed to a file that could not be read at all.
pub fn is_incomplete_parse(error: &str) -> bool {
    error.contains(INCOMPLETE_PARSE)
}

impl Read {
    /// The ontology, or an error naming `path` if the RDF parse was incomplete. Classifying a
    /// partial ontology could give an unsound or incomplete answer, so it is refused.
    pub fn require_complete(self, path: &Path) -> Result<Ontology, String> {
        if self.complete {
            Ok(self.ontology)
        } else {
            Err(format!(
                "{}: {INCOMPLETE_PARSE}; refusing to use a partial ontology",
                path.display()
            ))
        }
    }
}

/// Read the file at `path` in `syntax`; an incomplete RDF parse is an error. Errors name the file.
pub fn read_file(path: &Path, syntax: Syntax) -> Result<Ontology, String> {
    read_file_lenient(path, syntax)?.require_complete(path)
}

/// As [`read_file`], but an incomplete RDF parse is reported in [`Read::complete`] instead.
/// For tools that inspect partial ontologies; do not classify one.
pub fn read_file_lenient(path: &Path, syntax: Syntax) -> Result<Read, String> {
    read_unnamed(path, syntax).map_err(|e| format!("{}: {e}", path.display()))
}

fn read_unnamed(path: &Path, syntax: Syntax) -> Result<Read, String> {
    let mut input = BufReader::new(File::open(path).map_err(|e| e.to_string())?);
    let config = ParserConfiguration::default();
    let (ontology, complete) = match syntax {
        Syntax::Ofn => (ofn::reader::read(&mut input, config).map(|o| o.0), true),
        Syntax::Owx => (owx::reader::read(&mut input, config).map(|o| o.0), true),
        Syntax::Omn => (omn::reader::read(input, config).map(|o| o.0), true),
        Syntax::Rdf => {
            let (o, incomplete) = rdf::reader::read::<_, RcAnnotatedComponent, _, _>(
                &mut input,
                RDFParserConfiguration::default(),
            )
            .map_err(|e| e.to_string())?;
            (Ok(o.into()), incomplete.is_complete())
        }
    };
    Ok(Read {
        ontology: ontology.map_err(|e| e.to_string())?,
        complete,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn syntax_from_extension_and_name() {
        assert_eq!(Syntax::from_path(Path::new("a/b.OWL")), Ok(Syntax::Rdf));
        assert_eq!(Syntax::from_path(Path::new("b.ofn")), Ok(Syntax::Ofn));
        assert!(Syntax::from_path(Path::new("b.txt")).is_err());
        assert_eq!("omn".parse(), Ok(Syntax::Omn));
        assert!("rdf_xml".parse::<Syntax>().is_err());
    }
}

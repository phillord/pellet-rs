//! Unstable, not part of the public API: it may change in any release (see the crate docs).
//!
//! OWL 2 datatype reasoner (Pellet `datatypes`).
//!
//! Decides whether a conjunction of data ranges, or a set of literal nodes with
//! inequalities between them, has a solution in the value spaces of the datatypes
//! (Pellet `DatatypeReasoner` and `DatatypeReasonerImpl`). The pieces:
//!
//! - [`DataExpr`] is a data range as an expression (named datatype, restriction,
//!   one value, complement, intersection, union), with Pellet's negation normal form and DNF
//!   ([`expr`]).
//! - [`Value`] is an element of a value space; [`Restricted`] is a value space with
//!   facets applied (Pellet `RestrictedDatatype`), and [`Range`] the closed set of ranges the
//!   reasoner computes with: trivial, empty, an enumeration, a complement, a restricted
//!   datatype or a union of those ([`range`]).
//! - [`DatatypeReasoner`] is the datatype map (IRI to [`DatatypeId`], core and user
//!   defined datatypes) and the satisfiability algorithm ([`reasoner`]).
//!
//! Core datatypes in this module: `rdfs:Literal`, `rdf:PlainLiteral`, `xsd:string` and the
//! string types derived from it, `xsd:boolean`, the numbers (`owl:real`, `owl:rational`,
//! `xsd:decimal`, `xsd:integer` and its derived types), the date and time types, `xsd:duration`,
//! `xsd:anyURI`, the binary types, `xsd:float`, `xsd:double` and `rdf:XMLLiteral` (compared by canonical XML; no facets). The length and language range facets of the string, URI and binary
//! types are supported, and so is `xsd:pattern` on the string types ([`pattern`]), but not on a duration. A new
//! datatype is a [`Datatype`] and a [`Restricted`] implementation plus a [`Value`]
//! variant, and registers in [`DatatypeReasoner::new`]. Datatypes the reasoner does not know
//! are, as in Pellet (`UndefinedDatatypeHandling`), by default infinite sets of values
//! that only equal themselves.

mod boolean;
mod expr;
mod float;
pub(crate) mod inequalities;
mod infinite;
mod intervals;
mod length;
mod lexical;
pub(crate) mod matching;
mod number;
mod pattern;
mod range;
mod real;
mod reasoner;
mod text;
mod time;
mod xml_literal;

pub use expr::DataExpr;
pub use number::Number;
pub use range::{Range, Restricted};
pub(crate) use real::DERIVED_INTEGERS;
pub use reasoner::{
    DataNode, Datatype, DatatypeReasoner, RDFS_LITERAL, RDF_PLAIN_LITERAL, RDF_XML_LITERAL,
    XSD_BOOLEAN, XSD_STRING,
};
pub(crate) use reasoner::{MAX_MATCHED_RANGE_VALUES, MAX_RANGE_VALUES};

use crate::options::Interruption;
use crate::terms::{DatatypeId, Literal};

/// An element of the value space of some datatype (Pellet's Java value objects).
///
/// Values of different datatypes are never equal. `xsd:string` and `rdf:PlainLiteral`
/// share [`Value::Text`], as in Pellet where an `xsd:string` value is the plain literal
/// of the same text.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Value {
    Bool(bool),
    /// A number of `owl:real`, `owl:rational`, `xsd:decimal`, `xsd:integer` or a type derived
    /// from them: one value whichever of them it was written in.
    Real(Number),
    /// A plain literal: text and language tag (empty for none).
    Text {
        lexical: Box<str>,
        lang: Box<str>,
    },
    /// The value of a literal of a datatype the reasoner does not know: the literal itself.
    Opaque(Literal),
    /// A value of `xsd:anyURI`, `xsd:duration` or a binary datatype, in a canonical form.
    Canonical {
        datatype: DatatypeId,
        form: Box<str>,
    },
    /// A date or time.
    Time(time::Moment),
    /// An `xsd:float` or `xsd:double` as its IEEE bits, one canonical `NaN`. `-0` and `+0` are
    /// different values, as in Pellet.
    Float {
        double: bool,
        bits: u64,
    },
}

impl Value {
    /// A plain literal without a language tag, the value of an `xsd:string`.
    pub fn string(lexical: &str) -> Value {
        Value::Text {
            lexical: lexical.into(),
            lang: "".into(),
        }
    }
}

/// What to do with a datatype the reasoner does not know (Pellet `UndefinedDatatypeHandling`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum UndefinedDatatypeHandling {
    /// An infinite set of values, one per lexical form (Pellet's default).
    #[default]
    InfiniteString,
    /// An empty value space: every literal of the datatype is invalid.
    Empty,
    /// An error.
    Exception,
}

/// Why a data range could not be evaluated (Pellet's checked datatype exceptions).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DatatypeError {
    /// The lexical form is not in the lexical space of the datatype.
    InvalidLiteral {
        datatype: DatatypeId,
        lexical: Box<str>,
    },
    /// The facet does not apply to the datatype, or its value is not valid for it.
    InvalidFacet { facet: Box<str> },
    /// The datatype is not defined and undefined datatypes are an error.
    UnrecognizedDatatype(DatatypeId),
    /// A datatype defined in terms of itself.
    CyclicDefinition(DatatypeId),
    /// Not supported yet (Pellet throws `UnsupportedOperationException`).
    Unsupported(&'static str),
    /// The term is not a data range.
    NotADataRange,
    /// The run was stopped before there was an answer.
    Interrupted(Interruption),
}

impl From<Interruption> for DatatypeError {
    fn from(why: Interruption) -> Self {
        DatatypeError::Interrupted(why)
    }
}

impl std::fmt::Display for DatatypeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            DatatypeError::InvalidLiteral { lexical, .. } => {
                write!(f, "invalid literal \"{lexical}\"")
            }
            DatatypeError::InvalidFacet { facet } => {
                write!(f, "invalid constraining facet {facet}")
            }
            DatatypeError::UnrecognizedDatatype(d) => write!(f, "unrecognised datatype #{}", d.0),
            DatatypeError::CyclicDefinition(d) => {
                write!(f, "datatype #{} defined in terms of itself", d.0)
            }
            DatatypeError::Unsupported(what) => write!(f, "{what} is not supported"),
            DatatypeError::NotADataRange => write!(f, "not a data range"),
            DatatypeError::Interrupted(why) => write!(f, "{why}"),
        }
    }
}

impl std::error::Error for DatatypeError {}

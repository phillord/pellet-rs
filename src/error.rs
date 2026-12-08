//! Why a call gave no answer.

use std::fmt;

use crate::options::Interruption;

/// Why a call gave no answer. Nothing partial comes with it.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// The ontology has no model, so the query has no answer (Pellet's
    /// `InconsistentOntologyException`). [`PelletReasoner::is_consistent`] says so without an
    /// error, and [`explain`] with [`Entailment::Inconsistent`] says why.
    ///
    /// [`PelletReasoner::is_consistent`]: crate::PelletReasoner::is_consistent
    /// [`explain`]: crate::explain
    /// [`Entailment::Inconsistent`]: crate::Entailment::Inconsistent
    Inconsistent,
    /// The reasoner does not handle this ontology or query (an axiom it has no rules for, say).
    /// The message is for people, and may change in any release.
    Unsupported(String),
    /// The run was stopped by the timeout, the interrupt or the monitor: the ontology may well
    /// be supported, given more time.
    Interrupted(Interruption),
}

impl Error {
    pub(crate) fn unsupported(message: impl Into<String>) -> Self {
        Error::Unsupported(message.into())
    }

    /// Why the run was stopped, if it was.
    pub fn interruption(&self) -> Option<Interruption> {
        match self {
            Error::Interrupted(why) => Some(*why),
            _ => None,
        }
    }
}

impl From<Interruption> for Error {
    fn from(why: Interruption) -> Self {
        Error::Interrupted(why)
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Inconsistent => f.write_str("ontology is inconsistent"),
            Error::Unsupported(message) => write!(f, "unsupported: {message}"),
            Error::Interrupted(why) => write!(f, "run {why}"),
        }
    }
}

impl std::error::Error for Error {}

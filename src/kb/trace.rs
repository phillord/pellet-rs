//! The ontology axioms behind an unsatisfiability or inconsistency, from a tracing run
//! ([`Options::tracing`]): the glass box of Pellet's explanations (`USE_TRACING`,
//! `GlassBoxExplanation`), without the hitting set tree that makes all of them.
//!
//! A tracing run keeps, with each fact the tableau derives, the axioms it came from; the clash
//! that ends the last branch names the axioms the contradiction used. The ids are positions in
//! [`super::load::source_order`] of the ontology that was loaded, so the caller maps them back
//! to its own axioms. See `docs/architecture.md`, section 18, for what the tracing covers.

use horned_owl::model::ForIRI;

use super::KnowledgeBase;
use crate::reasoner::Unsupported;
use crate::tableau::depset::DepSet;
use crate::terms::TermId;

/// The ontology axioms behind a contradiction.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Trace {
    /// The axioms, as positions in [`super::load::source_order`], increasing. One justification
    /// (the first the tableau found), not the only one; it entails the contradiction, though
    /// it need not be minimal.
    pub axioms: Vec<u32>,
    /// False if a path the tracing does not cover took part, so that `axioms` may be too small
    /// (the axioms of a derivation that used it are missing).
    pub complete: bool,
}

impl Trace {
    fn of(clash: Option<DepSet>) -> Option<Trace> {
        let clash = clash?;
        let complete = !clash.axioms().any(|a| a == DepSet::UNTRACED);
        Some(Trace {
            axioms: clash.axioms().filter(|&a| a != DepSet::UNTRACED).collect(),
            complete,
        })
    }
}

impl<A: ForIRI> KnowledgeBase<A> {
    fn require_tracing(&self) -> Result<(), Unsupported> {
        match self.tracing() {
            true => Ok(()),
            false => Err(Unsupported::new(
                "tracing is off: set Options::tracing".to_string(),
            )),
        }
    }

    /// The axioms behind the unsatisfiability of `c`, or `None` if `c` is satisfiable. Needs
    /// [`Options::tracing`]. Once the ABox is known to be inconsistent, a test that would start
    /// from it (nominals about) names the inconsistency's axioms.
    pub fn trace_unsatisfiable(&mut self, c: TermId) -> Result<Option<Trace>, Unsupported> {
        self.require_tracing()?;
        let (_, clash) = self.satisfiable_with_clash(c, false)?;
        Ok(Trace::of(clash))
    }

    /// The axioms behind `sub subClassOf sup` (the unsatisfiability of `sub and not(sup)`), or
    /// `None` if it does not hold.
    pub fn trace_subclass(
        &mut self,
        sub: TermId,
        sup: TermId,
    ) -> Result<Option<Trace>, Unsupported> {
        self.require_tracing()?;
        let (sub, sup) = (self.terms.nnf(sub), self.terms.nnf(sup));
        let not_sup = self.terms.not(sup);
        let test = self.terms.and([sub, not_sup]);
        self.trace_unsatisfiable(test)
    }

    /// The axioms behind the inconsistency of the ontology (TBox, RBox and ABox), or `None` if
    /// it is consistent.
    pub fn trace_inconsistent(&mut self) -> Result<Option<Trace>, Unsupported> {
        self.require_tracing()?;
        self.check_rules_supported()?;
        self.ensure_prepared();
        if let Some(clash) = self.known_inconsistency() {
            return Ok(Trace::of(Some(clash)));
        }
        let (consistent, graph) = self.abox_tableau(&[])?;
        let clash = graph
            .filter(|_| !consistent)
            .and_then(|g| g.clash().map(|c| c.ds.clone()));
        Ok(Trace::of(clash))
    }
}

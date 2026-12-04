//! whelk-rs behind the conformance adapter. whelk is an EL reasoner whose one question is
//! subsumption, between any class expressions it can translate: a goal is asked as a subsumption
//! between probe classes, with individuals as nominals. What has no such form, or uses a
//! construct whelk does not translate, is unsupported. Premise axioms whelk does not translate
//! are dropped by whelk itself, so its negative answers carry no completeness claim.

use std::process::ExitCode;

use adapter_common::{Answer, Engine, Goal, Ontology, extended, nothing, some};
use horned_owl::model::{
    Build, ClassExpression as CE, Component as C, DeclareClass, EquivalentClasses, Individual,
    NamedIndividual, ObjectPropertyExpression as OPE, RcStr,
};
use whelk::whelk::{
    model::{ConceptData, ConceptId, Interner},
    owl::{convert_expression, translate_ontology},
    reasoner::{ReasonerState, assert},
};

const SUB: &str = "urn:adapter:Sub";
const SUP: &str = "urn:adapter:Sup";
const FRESH: &str = "urn:adapter:Fresh";

struct Whelk(Ontology);

fn class(iri: &str) -> CE<RcStr> {
    CE::Class(Build::new_rc().class(iri))
}

fn nominal(i: &NamedIndividual<RcStr>) -> CE<RcStr> {
    CE::ObjectOneOf(vec![Individual::Named(i.clone())])
}

fn atomic(state: &ReasonerState, iri: &str) -> Option<ConceptId> {
    state
        .interner
        .find_concept(&ConceptData::AtomicConcept(iri.to_string()))
}

impl Whelk {
    fn subclass(&self, sub: CE<RcStr>, sup: CE<RcStr>) -> Result<Answer, String> {
        for side in [&sub, &sup] {
            if convert_expression(side, &mut Interner::new()).is_none() {
                return Ok(Answer::Unsupported(
                    "class expression whelk does not translate".into(),
                ));
            }
        }
        let define = |iri, ce| C::EquivalentClasses(EquivalentClasses(vec![class(iri), ce]));
        let probed = extended(&self.0, [define(SUB, sub), define(SUP, sup)]);
        let state = assert(&translate_ontology(&probed));
        let id = |iri| atomic(&state, iri).ok_or("probe class lost in translation");
        let (sub, sup) = (id(SUB)?, id(SUP)?);
        let holds =
            state.is_subclass_of(sub, sup) || state.is_subclass_of(sub, state.interner.bottom());
        Ok(holds.into())
    }
}

impl Engine for Whelk {
    fn new(premise: Ontology) -> Self {
        Whelk(premise)
    }

    /// Inconsistent iff some individual, or a fresh class standing for `owl:Thing`, is
    /// unsatisfiable.
    fn consistent(&self) -> Result<bool, String> {
        let fresh = C::DeclareClass(DeclareClass(Build::new_rc().class(FRESH)));
        let translated = translate_ontology(&extended(&self.0, [fresh]));
        let state = assert(&translated);
        let nominals = translated
            .concept_inclusions
            .iter()
            .flat_map(|ci| [ci.subclass, ci.superclass])
            .filter(|&c| matches!(state.interner.concept_data(c), ConceptData::Nominal(_)));
        let bottom = state.interner.bottom();
        let mut must_be_satisfiable = nominals
            .chain(atomic(&state, FRESH))
            .chain([state.interner.top()]);
        Ok(!must_be_satisfiable.any(|c| state.is_subclass_of(c, bottom)))
    }

    fn holds(&self, goal: &Goal) -> Result<Answer, String> {
        // Edges of the nominal encoding run forwards: an inverse swaps the ends.
        let edge = |p: &OPE<RcStr>, a: &NamedIndividual<RcStr>, b: &NamedIndividual<RcStr>| {
            let (p, a, b) = match p {
                OPE::ObjectProperty(_) => (p.clone(), a, b),
                OPE::InverseObjectProperty(q) => (OPE::ObjectProperty(q.clone()), b, a),
            };
            (nominal(a), some(&p, nominal(b)))
        };
        let both = |a, b| CE::ObjectIntersectionOf(vec![a, b]);
        let (sub, sup) = match goal {
            Goal::SubClass(a, b) => (a.clone(), b.clone()),
            Goal::Range(p, c) => (
                some(p, class(FRESH)),
                some(p, both(class(FRESH), c.clone())),
            ),
            Goal::Instance(i, c) => (nominal(i), c.clone()),
            Goal::Same(a, b) => (nominal(a), nominal(b)),
            Goal::Different(a, b) => (both(nominal(a), nominal(b)), nothing()),
            Goal::Value(p, a, b) => edge(p, a, b),
            Goal::SubProperty(chain, sup) => (
                chain
                    .iter()
                    .rev()
                    .fold(class(FRESH), |filler, p| some(p, filler)),
                some(sup, class(FRESH)),
            ),
            Goal::NotValue(..)
            | Goal::DisjointProperties(..)
            | Goal::DataValue(..)
            | Goal::NotDataValue(..)
            | Goal::SubDataProperty(..)
            | Goal::DisjointDataProperties(..) => {
                return Ok(Answer::Unsupported(
                    "goal with no subsumption form (negative, disjoint or data property)".into(),
                ));
            }
        };
        // whelk derives little from a complement, but `C ⊑ ¬D` is also `C ⊓ D ⊑ ⊥`, which it
        // can often answer. Both forms are sound, so either saying yes settles it.
        if let CE::ObjectComplementOf(negated) = &sup {
            let refuted = self.subclass(both(sub.clone(), (**negated).clone()), nothing())?;
            if let Answer::Yes = refuted {
                return Ok(refuted);
            }
        }
        self.subclass(sub, sup)
    }
}

fn main() -> ExitCode {
    adapter_common::run::<Whelk>()
}

//! A model of the ABox, to answer instance questions without a tableau run each (Pellet's
//! "obvious types" and "obvious non-types", `ABox.getObviousTypes`).
//!
//! One consistency run over the ABox leaves a completed, clash-free graph. What it says of a
//! named individual:
//! - a named class in the node's label whose dependency set is independent of every choice is
//!   in every model, so the individual is an instance;
//! - `not(C)` in the label with an independent dependency set means it is not an instance;
//! - the graph is a model, and a *primitive* class (no equivalence definition) holds in it
//!   exactly where the label says so, so an individual whose label lacks `C` is not an
//!   instance, whatever the dependency sets (the argument of the cache's `isType`).
//!
//! A defined class absent from a label proves nothing (its definition may hold without the
//! label saying so) and is left to a test.

use std::collections::HashMap;
use std::sync::Arc;

use super::KnowledgeBase;
use crate::reasoner::Unsupported;
use crate::tableau::graph::Graph;
use crate::terms::{IndividualId, Term, TermId, Terms};
use horned_owl::model::ForIRI;

/// The classes and negated classes in the label of each named individual's node, each with
/// whether it holds independently of every choice the run made.
#[derive(Debug, Default)]
pub(crate) struct AboxModel {
    labels: HashMap<IndividualId, HashMap<TermId, bool>>,
}

/// A named class, or the negation of one.
fn is_class_or_negation(terms: &Terms, t: TermId) -> bool {
    match terms.get(t) {
        Term::Not(inner) => terms.is_class(*inner),
        _ => terms.is_class(t),
    }
}

impl AboxModel {
    fn from_graph(terms: &Terms, graph: &Graph, individuals: usize) -> Self {
        let mut labels = HashMap::new();
        for i in (0..individuals as u32).map(IndividualId) {
            let Some(node) = graph.node_by_name(i) else {
                continue;
            };
            let rep = graph.same(node);
            // An individual merged into another by a choice has the other's types only under it.
            let merged_independent =
                rep == node || graph.merge_dependency(node, true).is_independent();
            let label = graph.node(rep).label();
            let held = label
                .types()
                .filter(|&c| is_class_or_negation(terms, c))
                .map(|c| {
                    let independent = merged_independent
                        && label.depends(c).is_some_and(|ds| ds.is_independent());
                    (c, independent)
                })
                .collect();
            labels.insert(i, held);
        }
        AboxModel { labels }
    }
}

impl<A: ForIRI> KnowledgeBase<A> {
    /// A model of the ABox, found by the first call (`None` for an inconsistent ontology). `Err`
    /// when stopped; a tableau that declines gives `None`, and so no shortcuts.
    fn abox_model(&mut self) -> Result<Option<Arc<AboxModel>>, Unsupported> {
        self.ensure_prepared();
        let stamp = self.abox.len();
        if let Some((s, model)) = self.prepared.as_ref().and_then(|p| p.abox_model.as_ref()) {
            if *s == stamp {
                return Ok(model.clone());
            }
        }
        let model = match self.abox_tableau(None) {
            Ok((true, Some(graph))) => Some(Arc::new(AboxModel::from_graph(
                &self.terms,
                &graph,
                self.individual_count(),
            ))),
            Ok(_) => None,
            Err(_) => {
                self.control.check()?;
                None
            }
        };
        if let Some(p) = self.prepared.as_mut() {
            p.abox_model = Some((stamp, model.clone()));
        }
        Ok(model)
    }

    /// Whether the model of the ABox settles `individual : class` (see the module): `Some(true)`
    /// or `Some(false)`, or `None` for a test to decide. Only a named class is looked at.
    pub(crate) fn known_instance_of(
        &mut self,
        individual: IndividualId,
        class: TermId,
    ) -> Result<Option<bool>, Unsupported> {
        if !self.terms.is_class(class) {
            return Ok(None);
        }
        let Some(model) = self.abox_model()? else {
            return Ok(None);
        };
        let Some(label) = model.labels.get(&individual) else {
            return Ok(None);
        };
        let not_class = self.terms.find_complement(class);
        let p = self.prepared.as_ref().expect("prepared by the model");
        Ok(
            match (label.get(&class), not_class.and_then(|n| label.get(&n))) {
                (Some(true), _) => Some(true),
                (_, Some(true)) => Some(false),
                (None, _) if p.unfolder.is_primitive(&self.terms, class) => Some(false),
                _ => None,
            },
        )
    }
}

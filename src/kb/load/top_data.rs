//! `owl:topDataProperty`, which relates every individual to every literal: no finite set of
//! edges does, so the axioms and restrictions that have a meaning are translated here, and the
//! loader warns of any other use.

use horned_owl::model::{ClassExpression, Component, DataProperty, DataRange, ForIRI, Kinded};

use super::Loader;
use crate::datatypes::DataExpr;
use crate::kb::TOP_DATA_PROPERTY;
use crate::tbox::Axiom;
use crate::terms::TermId;

/// A data restriction over `owl:topDataProperty`.
#[derive(Clone, Copy)]
enum TopRestriction {
    Some,
    All,
    Min(u32),
    Max(u32),
}

fn is_top_data<A: ForIRI>(dp: &DataProperty<A>) -> bool {
    dp.0.as_ref() == TOP_DATA_PROPERTY
}

impl<A: ForIRI> Loader<A> {
    /// Load an axiom about `owl:topDataProperty` that has a meaning; false for any other
    /// component.
    pub(super) fn top_data_axiom(&mut self, component: &Component<A>) -> bool {
        let kind = component.kind();
        match component {
            // Everything is below the top data property.
            Component::SubDataPropertyOf(ax) if ax.sup.0.as_ref() == TOP_DATA_PROPERTY => {
                self.data_property(&ax.sub);
            }
            // Every individual is in the domain of the top data property.
            Component::DataPropertyDomain(ax) if is_top_data(&ax.dp) => {
                if let Some(ts) = self.terms(kind, [&ax.ce]) {
                    let sub = self.kb.terms.top();
                    self.kb.tbox.add(Axiom::SubClassOf { sub, sup: ts[0] });
                    self.kb.has_data_restrictions = true;
                }
            }
            Component::DataPropertyRange(ax) if is_top_data(&ax.dp) => {
                match self.top_data_restriction(TopRestriction::All, &ax.dr) {
                    Ok(holds) if holds == self.kb.terms.top() => {}
                    Ok(_) => self.top_data_contradiction(),
                    Err(why) => self.skip(kind, why),
                }
            }
            // It relates every individual to every literal: there are two for each.
            Component::FunctionalDataProperty(p) if is_top_data(&p.0) => {
                self.top_data_contradiction();
            }
            Component::DataPropertyAssertion(ax) if is_top_data(&ax.dp) => {
                let from = self.kb.individual(&ax.from);
                self.asserted_value(kind, from, &ax.to);
            }
            Component::NegativeDataPropertyAssertion(ax) if is_top_data(&ax.dp) => {
                let from = self.kb.individual(&ax.from);
                if self.asserted_value(kind, from, &ax.to).is_some() {
                    self.top_data_contradiction();
                }
            }
            _ => return false,
        }
        true
    }

    /// The term of a restriction over `owl:topDataProperty`, `None` for any other class
    /// expression.
    pub(super) fn top_data_expression(
        &mut self,
        ce: &ClassExpression<A>,
    ) -> Result<Option<TermId>, String> {
        use ClassExpression::*;
        Ok(Some(match ce {
            DataMinCardinality { n, dp, dr } if is_top_data(dp) => {
                self.top_data_restriction(TopRestriction::Min(*n), dr)?
            }
            DataMaxCardinality { n, dp, dr } if is_top_data(dp) => {
                self.top_data_restriction(TopRestriction::Max(*n), dr)?
            }
            DataExactCardinality { n, dp, dr } if is_top_data(dp) => {
                let (min, max) = (
                    self.top_data_restriction(TopRestriction::Min(*n), dr)?,
                    self.top_data_restriction(TopRestriction::Max(*n), dr)?,
                );
                self.kb.terms.and([min, max])
            }
            DataSomeValuesFrom { dp, dr } if is_top_data(dp) => {
                self.top_data_restriction(TopRestriction::Some, dr)?
            }
            DataAllValuesFrom { dp, dr } if is_top_data(dp) => {
                self.top_data_restriction(TopRestriction::All, dr)?
            }
            DataHasValue { dp, l } if is_top_data(dp) => {
                self.data_value(l)?;
                self.kb.terms.top()
            }
            _ => return Ok(None),
        }))
    }

    /// `owl:topDataProperty` relates every individual to every literal, so a restriction over it
    /// holds of all individuals or of none, by what the data range has: `some` needs a value,
    /// `all` needs every literal, `min n` needs `n` values and `max n` at most `n`. (Pellet
    /// treats it as a plain data property, the super-property of the others, so it finds
    /// `all(top, xsd:integer)` satisfiable.)
    fn top_data_restriction(
        &mut self,
        which: TopRestriction,
        dr: &DataRange<A>,
    ) -> Result<TermId, String> {
        self.kb.has_data_restrictions = true;
        let range = self.data_range(dr)?;
        let expr = DataExpr::from_term(&self.kb.terms, range).map_err(|e| e.to_string())?;
        let datatypes = &self.kb.datatypes;
        let err = |e: crate::datatypes::DatatypeError| e.to_string();
        let holds = match which {
            TopRestriction::Some => datatypes.is_satisfiable(&[expr]).map_err(err)?,
            TopRestriction::All => {
                let not = self.kb.terms.not(range);
                let not = DataExpr::from_term(&self.kb.terms, not).map_err(err)?;
                !self.kb.datatypes.is_satisfiable(&[not]).map_err(err)?
            }
            TopRestriction::Min(n) => datatypes
                .contains_at_least(n as usize, &[expr])
                .map_err(err)?,
            TopRestriction::Max(n) => !datatypes
                .contains_at_least(n as usize + 1, &[expr])
                .map_err(err)?,
        };
        Ok(if holds {
            self.kb.terms.top()
        } else {
            self.kb.terms.bottom()
        })
    }

    /// An axiom that no individual can satisfy: with `owl:topDataProperty` a functional or
    /// negative-assertion axiom, or a range that leaves a literal out.
    fn top_data_contradiction(&mut self) {
        self.kb.has_data_restrictions = true;
        let (sub, sup) = (self.kb.terms.top(), self.kb.terms.bottom());
        self.kb.tbox.add(Axiom::SubClassOf { sub, sup });
    }
}

//! Data range expressions with negation normal form and DNF (Pellet `DNF`,
//! `NamedDataRangeExpander`, and the `ATermUtils` data range terms).

use crate::datatypes::DatatypeError;
use crate::terms::{DatatypeId, Facet, Literal, Term, TermId, Terms};

/// A data range as an expression.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum DataExpr {
    /// `rdfs:Literal`: every value.
    Top,
    /// The complement of `rdfs:Literal`: no value.
    Bottom,
    /// A named datatype (core, defined or unknown).
    Named(DatatypeId),
    /// `DataOneOf` with one literal.
    Value(Literal),
    /// `DatatypeRestriction(base, facets...)`, the facets applied in order.
    Restricted(DatatypeId, Vec<Facet>),
    Not(Box<DataExpr>),
    And(Vec<DataExpr>),
    Or(Vec<DataExpr>),
}

impl DataExpr {
    /// Read a data range from a term of the arena: the data range leaves, `And`, `Or` and `Not`.
    /// `Top` and `Bottom` are `rdfs:Literal` and its complement here, as the loader reads them.
    pub fn from_term(terms: &Terms, t: TermId) -> Result<DataExpr, DatatypeError> {
        let all = |ts: &[TermId]| {
            ts.iter()
                .map(|&t| Self::from_term(terms, t))
                .collect::<Result<Vec<_>, _>>()
        };
        Ok(match terms.get(t) {
            Term::Top => DataExpr::Top,
            Term::Bottom => DataExpr::Bottom,
            Term::Datatype(d) => DataExpr::Named(*d),
            Term::DataValue(l) => DataExpr::Value(l.clone()),
            Term::RestrictedDatatype(d, facets) => DataExpr::Restricted(*d, facets.to_vec()),
            Term::Not(t) => DataExpr::Not(Box::new(Self::from_term(terms, *t)?)),
            Term::And(ts) => DataExpr::And(all(ts)?),
            Term::Or(ts) => DataExpr::Or(all(ts)?),
            _ => return Err(DatatypeError::NotADataRange),
        })
    }

    /// `ATermUtils.makeAnd`: no operand is `Top`, one is itself.
    pub(super) fn and(mut ops: Vec<DataExpr>) -> DataExpr {
        match ops.len() {
            0 => DataExpr::Top,
            1 => ops.remove(0),
            _ => DataExpr::And(ops),
        }
    }

    /// `ATermUtils.makeOr`: no operand is `Bottom`, one is itself.
    pub(super) fn or(mut ops: Vec<DataExpr>) -> DataExpr {
        match ops.len() {
            0 => DataExpr::Bottom,
            1 => ops.remove(0),
            _ => DataExpr::Or(ops),
        }
    }

    /// Negation normal form: negation only in front of a named datatype, a value or a
    /// restriction. `Not(Top)` is [`DataExpr::Bottom`] and the other way round.
    pub(super) fn nnf(self) -> DataExpr {
        match self {
            DataExpr::Not(inner) => match *inner {
                DataExpr::Top => DataExpr::Bottom,
                DataExpr::Bottom => DataExpr::Top,
                DataExpr::Not(x) => x.nnf(),
                DataExpr::And(ops) => Self::or(Self::negate(ops)),
                DataExpr::Or(ops) => Self::and(Self::negate(ops)),
                atom => DataExpr::Not(Box::new(atom)),
            },
            DataExpr::And(ops) => DataExpr::And(ops.into_iter().map(Self::nnf).collect()),
            DataExpr::Or(ops) => DataExpr::Or(ops.into_iter().map(Self::nnf).collect()),
            atom => atom,
        }
    }

    fn negate(ops: Vec<DataExpr>) -> Vec<DataExpr> {
        ops.into_iter()
            .map(|o| DataExpr::Not(Box::new(o)).nnf())
            .collect()
    }

    /// Disjunctive normal form (Pellet `DNF.dnf`): the disjuncts, each an atom or a
    /// conjunction of atoms (without nested conjunctions), without repeats.
    pub(super) fn dnf(self) -> Vec<DataExpr> {
        match self.nnf().dnf_of_nnf() {
            DataExpr::Or(ds) => ds,
            d => vec![d],
        }
    }

    fn dnf_of_nnf(self) -> DataExpr {
        match self {
            DataExpr::And(ops) if ops.is_empty() => DataExpr::Top,
            DataExpr::And(ops) => {
                // Flatten nested conjunctions, then distribute the disjunctions.
                let mut conjuncts = Vec::new();
                let mut todo: Vec<DataExpr> = ops.into_iter().rev().collect();
                while let Some(a) = todo.pop() {
                    match a {
                        DataExpr::And(inner) => todo.extend(inner.into_iter().rev()),
                        a => conjuncts.push(a.dnf_of_nnf()),
                    }
                }
                let mut disjuncts: Vec<DataExpr> = Vec::new();
                for (k, a) in conjuncts.into_iter().enumerate() {
                    let alternatives = match a {
                        DataExpr::Or(ds) => ds,
                        a => vec![a],
                    };
                    if k == 0 {
                        disjuncts = alternatives;
                        continue;
                    }
                    let mut next = Vec::new();
                    for a1 in alternatives {
                        for b in &disjuncts {
                            let mut list = Self::conjuncts_of(a1.clone());
                            list.extend(Self::conjuncts_of(b.clone()));
                            next.push(Self::and(dedup(list)));
                        }
                    }
                    disjuncts = next;
                }
                Self::or(dedup(disjuncts))
            }
            DataExpr::Or(ops) => {
                let mut args = Vec::new();
                let mut todo: Vec<DataExpr> = ops.into_iter().rev().collect();
                while let Some(a) = todo.pop() {
                    match a {
                        DataExpr::Or(inner) => todo.extend(inner.into_iter().rev()),
                        // A conjunction becomes a disjunction of conjunctions: its disjuncts
                        // are ours (a nested disjunction is no disjunct).
                        a => match a.dnf_of_nnf() {
                            DataExpr::Or(ds) => args.extend(ds),
                            d => args.push(d),
                        },
                    }
                }
                Self::or(dedup(args))
            }
            atom => atom,
        }
    }

    fn conjuncts_of(e: DataExpr) -> Vec<DataExpr> {
        match e {
            DataExpr::And(ops) => ops,
            e => vec![e],
        }
    }

    /// The operands of a conjunction, or the expression alone.
    pub(super) fn conjuncts(&self) -> &[DataExpr] {
        match self {
            DataExpr::And(ops) => ops,
            e => std::slice::from_ref(e),
        }
    }
}

fn dedup(v: Vec<DataExpr>) -> Vec<DataExpr> {
    let mut out: Vec<DataExpr> = Vec::with_capacity(v.len());
    for e in v {
        if !out.contains(&e) {
            out.push(e);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn n(i: u32) -> DataExpr {
        DataExpr::Named(DatatypeId(i))
    }
    fn not(e: DataExpr) -> DataExpr {
        DataExpr::Not(Box::new(e))
    }

    #[test]
    fn negation_normal_form() {
        assert_eq!(not(not(n(1))).nnf(), n(1));
        assert_eq!(not(DataExpr::Top).nnf(), DataExpr::Bottom);
        assert_eq!(
            not(DataExpr::And(vec![n(1), not(n(2))])).nnf(),
            DataExpr::Or(vec![not(n(1)), n(2)])
        );
        assert_eq!(
            not(DataExpr::Or(vec![n(1), n(2)])).nnf(),
            DataExpr::And(vec![not(n(1)), not(n(2))])
        );
    }

    #[test]
    fn distributes_conjunction_over_disjunction() {
        // (1 or 2) and (3 or 4) has four disjuncts.
        let e = DataExpr::And(vec![
            DataExpr::Or(vec![n(1), n(2)]),
            DataExpr::Or(vec![n(3), n(4)]),
        ]);
        let d = e.dnf();
        assert_eq!(d.len(), 4);
        assert!(d.iter().all(|c| c.conjuncts().len() == 2));
        // A disjunction of a conjunction over a disjunction is flat: (1 and (2 or 3)) or 4.
        let e = DataExpr::Or(vec![
            DataExpr::And(vec![n(1), DataExpr::Or(vec![n(2), n(3)])]),
            n(4),
        ]);
        let d = e.dnf();
        assert_eq!(d.len(), 3);
        assert!(d.iter().all(|c| !matches!(c, DataExpr::Or(_))));
        // A nested conjunction is flattened and repeats go.
        let e = DataExpr::And(vec![n(1), DataExpr::And(vec![n(1), n(2)])]);
        let d = e.dnf();
        assert_eq!(d.len(), 1);
        assert!(d[0].conjuncts().contains(&n(1)) && d[0].conjuncts().contains(&n(2)));
        assert_eq!(d[0].conjuncts().len(), 2);
    }

    #[test]
    fn disjunction_of_a_disjunction_flattens() {
        let e = DataExpr::Or(vec![n(1), DataExpr::Or(vec![n(2), n(1)])]);
        assert_eq!(e.dnf(), vec![n(1), n(2)]);
        assert_eq!(DataExpr::Or(vec![]).dnf(), vec![DataExpr::Bottom]);
    }
}

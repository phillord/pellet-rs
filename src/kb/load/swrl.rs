//! DL-safe SWRL rules in the loader: the translation of a rule's atoms, and the expansion of
//! the data variables of a rule.
//!
//! Pellet binds a data variable (`p(?x, ?v)`) to the literals that are values of `p` in the
//! ABox: a literal is a node of its own there, and the binding helper walks the literal
//! neighbours of the individuals. The rule engine here binds individuals only, so a rule with a
//! data variable is put off until every assertion is loaded ([`Loader::expand_data_rule`]) and
//! then becomes one rule for each combination of the literals its variables can take, in which
//! `p(?x, "v")` is the class atom `DataHasValue(p "v")(?x)` (see [`Loader::rule_atom`]). Such an
//! atom is decided by choice like any class atom, whether or not the value is asserted (docs/
//! deviations.md).

use horned_owl::model::{Atom as SwrlAtom, ClassExpression, DArgument, ForIRI, IArgument, IRI};

use super::Loader;
use crate::datatypes::{DataExpr, Value};
use crate::rules::{Arg, Atom, Rule};
use crate::terms::{RoleExpr, TermId};

/// The most rules a rule with data variables is expanded to.
const MAX_DATA_RULE_INSTANCES: usize = 10_000;

/// An atom of a rule over a data variable (numbered from 0, apart from the individual
/// variables).
#[derive(Clone, Copy, Debug)]
pub(super) enum DataAtom {
    /// `role(subject, value)`.
    Property {
        role: RoleExpr,
        subject: Arg,
        value: usize,
    },
    /// `range(value)`.
    Range { value: usize, range: TermId },
}

/// A rule with data variables, to be expanded once the literals are known. The atoms of
/// `data` are in the body or the head, as `in_head` says.
#[derive(Debug)]
pub(super) struct DataRule {
    body: Vec<Atom>,
    head: Vec<Atom>,
    data: Vec<(bool, DataAtom)>,
    vars: usize,
    values: usize,
}

/// The variables of a rule being translated.
struct Variables<A: ForIRI> {
    individuals: Vec<IRI<A>>,
    data: Vec<IRI<A>>,
}

fn position<A: ForIRI>(list: &mut Vec<IRI<A>>, iri: &IRI<A>) -> usize {
    list.iter().position(|w| w == iri).unwrap_or_else(|| {
        list.push(iri.clone());
        list.len() - 1
    })
}

impl<A: ForIRI> Loader<A> {
    /// A DL-safe rule (Pellet `PelletVisitor.visit(SWRLRule)`). A rule with an atom or a
    /// variable the engine does not handle is recorded as unsupported, with a warning.
    pub(super) fn rule(&mut self, head: &[SwrlAtom<A>], body: &[SwrlAtom<A>]) {
        let mut vars = Variables {
            individuals: Vec::new(),
            data: Vec::new(),
        };
        let mut data = Vec::new();
        let mut translate = |loader: &mut Self, in_head: bool, list: &[SwrlAtom<A>]| {
            let mut atoms = Vec::new();
            for atom in list {
                match loader.rule_atom(atom, &mut vars)? {
                    Ok(atom) => atoms.push(atom),
                    Err(atom) => data.push((in_head, atom)),
                }
            }
            Ok::<_, String>(atoms)
        };
        let translated =
            translate(self, false, body).and_then(|body| Ok((body, translate(self, true, head)?)));
        let (body, head) = match translated {
            Ok(rule) => rule,
            Err(why) => return self.decline_rule(why),
        };
        let (vars, values) = (vars.individuals.len(), vars.data.len());
        if data.is_empty() {
            return self.add_rule(Ok(Rule { body, head, vars }));
        }
        // Pellet does not use a rule with a data range atom in its head.
        if data
            .iter()
            .any(|(in_head, atom)| *in_head && matches!(atom, DataAtom::Range { .. }))
        {
            return self.kb.rules.add_ignored(
                "a data range atom in a rule head (Pellet ignores such a rule)".into(),
            );
        }
        self.pending_data_rules.push(DataRule {
            body,
            head,
            data,
            vars,
            values,
        });
    }

    /// The atom, or for one over a data variable what is left to expand.
    fn rule_atom(
        &mut self,
        atom: &SwrlAtom<A>,
        vars: &mut Variables<A>,
    ) -> Result<Result<Atom, DataAtom>, String> {
        let mut arg = |a: &IArgument<A>, kb: &mut crate::kb::KnowledgeBase<A>| match a {
            IArgument::Individual(i) => Arg::Individual(kb.individual(i)),
            IArgument::Variable(v) => Arg::Var(position(&mut vars.individuals, &v.0)),
        };
        Ok(Ok(match atom {
            SwrlAtom::ClassAtom { pred, arg: a } => {
                let class = self.class_expression(pred)?;
                Atom::Class {
                    class,
                    arg: arg(a, &mut self.kb),
                }
            }
            SwrlAtom::ObjectPropertyAtom { pred, args } => Atom::Role {
                role: self.role_expr(pred),
                from: arg(&args.0, &mut self.kb),
                to: arg(&args.1, &mut self.kb),
            },
            SwrlAtom::SameIndividualAtom(a, b) => {
                Atom::Same(arg(a, &mut self.kb), arg(b, &mut self.kb))
            }
            SwrlAtom::DifferentIndividualsAtom(a, b) => {
                Atom::Different(arg(a, &mut self.kb), arg(b, &mut self.kb))
            }
            // horned-owl types the subject of a data property atom as a data argument too, so it
            // can only be a variable here.
            SwrlAtom::DataPropertyAtom { pred, args } => {
                let DArgument::Variable(subject) = &args.0 else {
                    return Err("a data property atom has a literal as its subject".into());
                };
                let subject = arg(&IArgument::Variable(subject.clone()), &mut self.kb);
                match &args.1 {
                    // `p(x, "v")` says what the class atom `DataHasValue(p "v")(x)` does.
                    DArgument::Literal(value) => {
                        let class = self.class_expression(&ClassExpression::DataHasValue {
                            dp: pred.clone(),
                            l: value.clone(),
                        })?;
                        Atom::Class {
                            class,
                            arg: subject,
                        }
                    }
                    DArgument::Variable(v) => {
                        let role = self.data_property(pred);
                        let value = position(&mut vars.data, &v.0);
                        return Ok(Err(DataAtom::Property {
                            role,
                            subject,
                            value,
                        }));
                    }
                }
            }
            SwrlAtom::DataRangeAtom {
                pred,
                arg: DArgument::Variable(v),
            } => {
                let range = self.data_range(pred)?;
                let value = position(&mut vars.data, &v.0);
                return Ok(Err(DataAtom::Range { value, range }));
            }
            SwrlAtom::DataRangeAtom { .. } => {
                return Err("a data range atom over a literal is not supported".into())
            }
            SwrlAtom::BuiltInAtom { pred, .. } => {
                return Err(format!("built-in atom {pred:?} is not supported"))
            }
        }))
    }

    /// The values of `role` that are known: asserted of an individual, or named by a
    /// `DataHasValue` (Pellet's literals that are nodes of the ABox), of the role or a role below
    /// it. Each value once, whatever its datatype, by its term.
    fn known_values(&self, role: RoleExpr) -> Vec<(Value, TermId)> {
        let below = self.reachable_roles([role].into(), false);
        let asserted = self.kb.abox.iter().filter_map(|a| match a {
            super::Assertion::Data { role, value, .. } => Some((*role, *value)),
            _ => None,
        });
        let mut terms: Vec<TermId> = asserted
            .chain(self.valued.iter().copied())
            .filter(|(r, _)| below.contains(r))
            .map(|(_, term)| term)
            .collect();
        terms.sort();
        let mut seen = std::collections::HashSet::new();
        terms
            .into_iter()
            .map(|term| (self.literal_value(term), term))
            .filter(|(value, _)| seen.insert(value.clone()))
            .collect()
    }

    /// Replace a rule with data variables by the rules that have a literal for each: those that
    /// are values of every property the variable is the value of in the body (what Pellet's
    /// `DatavaluePropertyBindingHelper` finds), and in every range the body gives it.
    pub(super) fn expand_data_rule(&mut self, rule: &DataRule) {
        let in_body = |v: usize| {
            rule.data.iter().any(|(in_head, atom)| {
                !in_head && matches!(atom, DataAtom::Property { value, .. } if *value == v)
            })
        };
        let in_head = |v: usize| {
            rule.data.iter().any(|(in_head, atom)| {
                *in_head && matches!(atom, DataAtom::Property { value, .. } if *value == v)
            })
        };
        let mut candidates: Vec<Option<Vec<(Value, TermId)>>> = vec![None; rule.values];
        for (in_head, atom) in &rule.data {
            if let (false, DataAtom::Property { role, value, .. }) = (in_head, atom) {
                let known = self.known_values(*role);
                candidates[*value] = Some(match candidates[*value].take() {
                    None => known,
                    Some(prev) => prev
                        .into_iter()
                        .filter(|(v, _)| known.iter().any(|(w, _)| w == v))
                        .collect(),
                });
            }
        }
        if let Some(v) = (0..rule.values).find(|&v| !in_body(v)) {
            return if in_head(v) {
                self.kb.rules.add_ignored(
                    "a head atom has a variable that is not in the body, so the rule is not DL-safe (Pellet ignores such a rule)".into(),
                )
            } else {
                self.decline_rule(
                    "a data range atom over a variable no data property atom in the body gives a value".into(),
                )
            };
        }
        for (in_head, atom) in &rule.data {
            if let (false, DataAtom::Range { value, range }) = (in_head, atom) {
                let expr = match DataExpr::from_term(&self.kb.terms, *range) {
                    Ok(expr) => expr,
                    Err(e) => return self.decline_rule(e.to_string()),
                };
                let mut kept = Vec::new();
                for (v, term) in candidates[*value].take().into_iter().flatten() {
                    match self
                        .kb
                        .datatypes
                        .is_satisfiable_with(std::slice::from_ref(&expr), &v)
                    {
                        Ok(true) => kept.push((v, term)),
                        Ok(false) => {}
                        Err(e) => return self.decline_rule(e.to_string()),
                    }
                }
                candidates[*value] = Some(kept);
            }
        }
        let candidates: Vec<Vec<TermId>> = candidates
            .into_iter()
            .map(|c| c.unwrap_or_default().into_iter().map(|(_, t)| t).collect())
            .collect();
        let count = candidates
            .iter()
            .fold(1usize, |n, c| n.saturating_mul(c.len()));
        if count > MAX_DATA_RULE_INSTANCES {
            return self.decline_rule(format!(
                "a rule with data variables has {count} instances (more than {MAX_DATA_RULE_INSTANCES})"
            ));
        }
        let mut chosen = vec![0usize; rule.values];
        for _ in 0..count {
            let literal = |value: usize| candidates[value][chosen[value]];
            let mut instance = Rule {
                body: rule.body.clone(),
                head: rule.head.clone(),
                vars: rule.vars,
            };
            for (in_head, atom) in &rule.data {
                if let DataAtom::Property {
                    role,
                    subject,
                    value,
                } = atom
                {
                    let atom = Atom::Class {
                        class: self.kb.terms.some(*role, literal(*value)),
                        arg: *subject,
                    };
                    if *in_head {
                        instance.head.push(atom);
                    } else {
                        instance.body.push(atom);
                    }
                }
            }
            self.add_rule(Ok(instance));
            // The next combination: the digits in turn, as `next_digits` of the tableau.
            for (digit, c) in chosen.iter_mut().zip(&candidates) {
                *digit += 1;
                if *digit < c.len() {
                    break;
                }
                *digit = 0;
            }
        }
    }
}

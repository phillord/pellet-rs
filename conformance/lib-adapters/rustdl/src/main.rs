//! rustdl behind the conformance adapter. rustdl's own entry point is used wherever it has one
//! for the question (`is_consistent`, `is_subclass_of`, `class_expression_entailed_subclass`,
//! `is_instance_of`, `class_expression_instances`, `justify::entails`); the rest are asked as the
//! usual refutation.

use std::process::ExitCode;

use adapter_common::{Answer, Engine, Goal, Ontology, extended, thing};
use horned_owl::model::{
    Build, ClassAssertion, ClassExpression as CE, Component as C, DataPropertyAssertion,
    Individual, NamedIndividual, NegativeDataPropertyAssertion, ObjectPropertyAssertion,
    ObjectPropertyExpression as OPE, RcStr,
};
use owl_dl_reasoner::{
    ReasonError, class_expression_entailed_subclass, class_expression_instances, dropped_axioms,
    is_consistent, is_instance_of, is_subclass_of,
    justify::{Entailment, entails},
};

struct Rustdl(Ontology);

fn message(e: ReasonError) -> String {
    e.to_string()
}

/// The IRI of a named property, if `p` is not an inverse.
fn atomic(p: &OPE<RcStr>) -> Option<String> {
    match p {
        OPE::ObjectProperty(p) => Some(p.0.to_string()),
        OPE::InverseObjectProperty(_) => None,
    }
}

fn assertion(ope: &OPE<RcStr>, from: Individual<RcStr>, to: Individual<RcStr>) -> C<RcStr> {
    C::ObjectPropertyAssertion(ObjectPropertyAssertion {
        ope: ope.clone(),
        from,
        to,
    })
}

impl Rustdl {
    /// Whether the premise with `extra` has no model: the negation of what `extra` denies.
    fn refutes(&self, extra: impl IntoIterator<Item = C<RcStr>>) -> Result<Answer, String> {
        let consistent = is_consistent(&extended(&self.0, extra)).map_err(message)?;
        Ok((!consistent).into())
    }

    fn ask(&self, query: Entailment) -> Result<Answer, String> {
        entails(&self.0, &query).map(Answer::from).map_err(message)
    }

    /// rustdl's instance query (named class or class expression); where it does not say yes,
    /// the refutation, since either is sound.
    fn instance(&self, i: &NamedIndividual<RcStr>, class: &CE<RcStr>) -> Result<Answer, String> {
        let found = match class {
            CE::Class(c) => match is_instance_of(&self.0, &c.0, &i.0) {
                // A class the premise never mentions.
                Err(ReasonError::UnknownClass(_)) => false,
                r => r.map_err(message)?,
            },
            _ => class_expression_instances(&self.0, class)
                .map_err(message)?
                .individuals()
                .iter()
                .any(|x| x.as_str() == i.0.as_ref()),
        };
        if found {
            return Ok(Answer::Yes);
        }
        self.refutes([C::ClassAssertion(ClassAssertion {
            ce: CE::ObjectComplementOf(Box::new(class.clone())),
            i: Individual::Named(i.clone()),
        })])
    }

    fn subclass(&self, sub: &CE<RcStr>, sup: &CE<RcStr>) -> Result<Answer, String> {
        if let (CE::Class(a), CE::Class(b)) = (sub, sup) {
            match is_subclass_of(&self.0, &a.0, &b.0) {
                // A class the premise never mentions: ask through probe classes instead.
                Err(ReasonError::UnknownClass(_)) => {}
                r => return r.map(Answer::from).map_err(message),
            }
        }
        class_expression_entailed_subclass(&self.0, sub, sup)
            .map(|v| v.holds().into())
            .map_err(message)
    }
}

/// Whether `onto` entails the edge `p(a, b)`.
fn value(onto: &Ontology, p: &OPE<RcStr>, a: &str, b: &str) -> Result<Answer, String> {
    let (prop, source, target) = match p {
        OPE::ObjectProperty(p) => (p, a, b),
        OPE::InverseObjectProperty(p) => (p, b, a),
    };
    let query = Entailment::ObjectPropertyAssertion {
        source: source.to_string(),
        prop: prop.0.to_string(),
        target: target.to_string(),
    };
    entails(onto, &query).map(Answer::from).map_err(message)
}

impl Engine for Rustdl {
    fn new(premise: Ontology) -> Self {
        Rustdl(premise)
    }

    fn left_out(&self) -> Option<String> {
        let dropped = dropped_axioms(&self.0).ok().filter(|d| !d.is_empty())?;
        let kinds: Vec<String> = dropped
            .by_kind()
            .iter()
            .map(|(kind, n)| format!("{kind} x{n}"))
            .collect();
        Some(kinds.join(", "))
    }

    fn consistent(&self) -> Result<bool, String> {
        is_consistent(&self.0).map_err(message)
    }

    fn holds(&self, goal: &Goal) -> Result<Answer, String> {
        let named = |n: &NamedIndividual<RcStr>| Individual::Named(n.clone());
        match goal {
            Goal::SubClass(a, b) => self.subclass(a, b),
            Goal::Range(p, class) => self.subclass(
                &thing(),
                &CE::ObjectAllValuesFrom {
                    ope: p.clone(),
                    bce: Box::new(class.clone()),
                },
            ),
            Goal::Instance(i, class) => self.instance(i, class),
            Goal::Same(a, b) => self.ask(Entailment::SameIndividual {
                a: a.0.to_string(),
                b: b.0.to_string(),
            }),
            Goal::Different(a, b) => self.ask(Entailment::DifferentIndividuals {
                a: a.0.to_string(),
                b: b.0.to_string(),
            }),
            Goal::Value(p, a, b) => value(&self.0, p, &a.0, &b.0),
            Goal::NotValue(p, a, b) => self.refutes([assertion(p, named(a), named(b))]),
            Goal::SubProperty(chain, sup) => {
                if let ([p], Some(sup)) = (chain.as_slice(), atomic(sup))
                    && let Some(sub) = atomic(p)
                {
                    return self.ask(Entailment::SubObjectProperty { sub, sup });
                }
                // Along a path of fresh individuals, is there a `sup` edge from end to end?
                let build = Build::new_rc();
                let node = |n: usize| build.named_individual(format!("urn:adapter:node{n}"));
                let path = chain.iter().enumerate().map(|(n, p)| {
                    assertion(
                        p,
                        Individual::Named(node(n)),
                        Individual::Named(node(n + 1)),
                    )
                });
                let onto = extended(&self.0, path);
                value(&onto, sup, &node(0).0, &node(chain.len()).0)
            }
            Goal::DisjointProperties(p, q) => {
                if let (Some(a), Some(b)) = (atomic(p), atomic(q)) {
                    return self.ask(Entailment::DisjointObjectProperties { a, b });
                }
                let build = Build::new_rc();
                let a = Individual::Named(build.named_individual("urn:adapter:a"));
                let b = Individual::Named(build.named_individual("urn:adapter:b"));
                self.refutes([assertion(p, a.clone(), b.clone()), assertion(q, a, b)])
            }
            // `Entailment::DataPropertyValue` drops language tags, so refute with the literal.
            Goal::DataValue(dp, i, value) => self.refutes([C::NegativeDataPropertyAssertion(
                NegativeDataPropertyAssertion {
                    dp: dp.clone(),
                    from: named(i),
                    to: value.clone(),
                },
            )]),
            Goal::NotDataValue(dp, i, value) => {
                self.refutes([C::DataPropertyAssertion(DataPropertyAssertion {
                    dp: dp.clone(),
                    from: named(i),
                    to: value.clone(),
                })])
            }
            Goal::SubDataProperty(a, b) => self.ask(Entailment::SubDataProperty {
                sub: a.0.to_string(),
                sup: b.0.to_string(),
            }),
            Goal::DisjointDataProperties(a, b) => self.ask(Entailment::DisjointDataProperties {
                a: a.0.to_string(),
                b: b.0.to_string(),
            }),
        }
    }
}

fn main() -> ExitCode {
    adapter_common::run::<Rustdl>()
}

//! Conclusions of entailment tests, and how to decide them with a `Reasoner` that only
//! classifies.
//!
//! A conclusion is a set of axioms; each becomes a [`Check`]. A check on named classes is read
//! off the classification of the premise. Any other check is reduced to one on named classes by
//! extending the premise with fresh names, which is conservative, so the reasoner's verdict on
//! the extension is the verdict on the original:
//!
//! - `C SubClassOf D`: fresh `X`, `Y` with `X EquivalentTo C`, `Y EquivalentTo D`; is `X SubClassOf Y`?
//! - `DisjointClasses(C D)`: fresh `X EquivalentTo (C and D)`; is `X` unsatisfiable?
//! - `ClassAssertion(C a)` for a named individual `a`: fresh `X EquivalentTo C`; is `a : X`?
//! - `SameIndividual`, `DifferentIndividuals` and `ObjectPropertyAssertion` between named
//!   individuals are the reasoner's own queries (`is_same_individual`, `is_different_individual`,
//!   `has_object_property_value`; an inverse property is turned round); a reasoner without them
//!   leaves the case a counted skip.
//! - `r1 o ... o rn SubPropertyOf s`: fresh `A0 .. An`, with `Ai-1 SubClassOf r_i some Ai` and
//!   fresh `X EquivalentTo s some An`; is `A0 SubClassOf X`? A role chain is entailed exactly when
//!   it holds along a path of fresh nodes, so this is sound and complete for EL role axioms.
//!
//! - `ObjectPropertyDomain(r C)` is `r some Thing SubClassOf C`; `ObjectPropertyRange(r C)` is
//!   `Thing SubClassOf r only C`.
//! - Role characteristics: `Reflexive(r)` is `Thing SubClassOf r some Self`; `Irreflexive(r)` is
//!   `r some Self` disjoint from `Thing`; `Functional(r)` is `Thing SubClassOf r max 1 Thing` (with
//!   `r` inverted for `InverseFunctional`); `Symmetric(r)` is `r SubPropertyOf inverse r`;
//!   `InverseObjectProperties(r s)` is `r SubPropertyOf inverse s` and the converse. `r` and `s` are
//!   disjoint exactly when a fresh role `t` with `t SubPropertyOf r` and `t SubPropertyOf s` makes
//!   `t some Thing` unsatisfiable (a counter-model's common edges can be named `t`). `Asymmetric(r)`
//!   is the same with a fresh symmetric `t SubPropertyOf r` (TASK-139: the tableau finds the clash on a
//!   sub-role of both `r` and `inverse r`, which Pellet's `checkReflexivitySymmetry` misses).
//!
//! Annotation axioms (annotation assertions, annotation property axioms) have no semantics under
//! the OWL 2 Direct Semantics, so they constrain no model and are entailed by every ontology:
//! they contribute no checks, as for the other reasoners behind the W3C direct-semantics tests.
//! A conclusion left with no checks (only declarations and annotations) is therefore entailed
//! trivially; the runner counts it as entailed. Anything else (individual assertions other than
//! class assertions, data properties, ...) is reported as not checkable, and the case is a
//! counted skip.
use std::collections::{BTreeMap, BTreeSet};

use horned_owl::model::{
    AnnotatedComponent, Build, ClassExpression, Component, Individual, Kinded, MutableOntology,
    ObjectPropertyExpression, RcStr, SubObjectPropertyExpression,
};
use pellet::reasoner::{Classification, Ontology, Reasoner, Unsupported, OWL_NOTHING, OWL_THING};

type Ce = ClassExpression<RcStr>;
type Ope = ObjectPropertyExpression<RcStr>;

/// One axiom of a conclusion, split into elementary claims.
#[derive(Debug, Clone)]
pub enum Check {
    Sub(Ce, Ce),
    Disjoint(Ce, Ce),
    /// `chain SubPropertyOf sup`; a plain sub-property is a chain of one.
    RoleSub(Vec<Ope>, Ope),
    /// The two roles have no edge in common.
    DisjointRoles(Ope, Ope),
    /// The role has no edge back along itself.
    Asymmetric(Ope),
    /// `individual : class`, for a named individual (an anonymous one in a conclusion is
    /// existential, which negation cannot decide).
    Type(String, Ce),
    /// The two named individuals are the same.
    Same(String, String),
    /// The two named individuals are different.
    Different(String, String),
    /// `property(individual, value)`, the property not inverted.
    PropertyValue(String, String, String),
    /// Some individual is in the class: an existential pattern of anonymous individuals that no
    /// named individual points at (the premise with the class made empty is inconsistent).
    Exists(Ce),
}

fn thing() -> Ce {
    ClassExpression::Class(Build::new_rc().class(OWL_THING))
}

fn inverse(r: &Ope) -> Ope {
    match r {
        Ope::ObjectProperty(p) => Ope::InverseObjectProperty(p.clone()),
        Ope::InverseObjectProperty(p) => Ope::ObjectProperty(p.clone()),
    }
}

/// `Thing SubClassOf r max 1 Thing`.
fn at_most_one(r: &Ope) -> Check {
    Check::Sub(
        thing(),
        ClassExpression::ObjectMaxCardinality {
            n: 1,
            ope: r.clone(),
            bce: Box::new(thing()),
        },
    )
}

fn named(ce: &Ce) -> Option<&str> {
    match ce {
        ClassExpression::Class(c) => Some(&c.0),
        _ => None,
    }
}

/// The checks that make up the conclusion `o`, or why it cannot be checked. Empty if `o` has
/// no logical content, which every ontology entails.
pub fn checks(o: &Ontology) -> Result<Vec<Check>, String> {
    let mut out = Vec::new();
    let mut anon = AnonPattern::default();
    for ac in o.iter() {
        match &ac.component {
            Component::SubClassOf(s) => out.push(Check::Sub(s.sub.clone(), s.sup.clone())),
            Component::EquivalentClasses(e) => {
                for (a, b) in ordered_pairs(&e.0) {
                    out.push(Check::Sub(a.clone(), b.clone()));
                }
            }
            Component::DisjointClasses(d) => {
                for (i, a) in d.0.iter().enumerate() {
                    out.extend(
                        d.0[i + 1..]
                            .iter()
                            .map(|b| Check::Disjoint(a.clone(), b.clone())),
                    );
                }
            }
            Component::SubObjectPropertyOf(s) => {
                let chain = match &s.sub {
                    SubObjectPropertyExpression::ObjectPropertyChain(c) => c.clone(),
                    SubObjectPropertyExpression::ObjectPropertyExpression(p) => vec![p.clone()],
                };
                out.push(Check::RoleSub(chain, s.sup.clone()));
            }
            Component::ObjectPropertyDomain(d) => {
                out.push(Check::Sub(some(&d.ope, &thing()), d.ce.clone()))
            }
            Component::ObjectPropertyRange(r) => out.push(Check::Sub(
                thing(),
                ClassExpression::ObjectAllValuesFrom {
                    ope: r.ope.clone(),
                    bce: Box::new(r.ce.clone()),
                },
            )),
            Component::ReflexiveObjectProperty(r) => out.push(Check::Sub(
                thing(),
                ClassExpression::ObjectHasSelf(r.0.clone()),
            )),
            Component::IrreflexiveObjectProperty(r) => out.push(Check::Disjoint(
                ClassExpression::ObjectHasSelf(r.0.clone()),
                thing(),
            )),
            Component::FunctionalObjectProperty(r) => out.push(at_most_one(&r.0)),
            Component::InverseFunctionalObjectProperty(r) => out.push(at_most_one(&inverse(&r.0))),
            Component::SymmetricObjectProperty(r) => {
                out.push(Check::RoleSub(vec![r.0.clone()], inverse(&r.0)))
            }
            Component::AsymmetricObjectProperty(r) => out.push(Check::Asymmetric(r.0.clone())),
            Component::InverseObjectProperties(i) => {
                let (a, b) = (
                    Ope::ObjectProperty(i.0.clone()),
                    Ope::ObjectProperty(i.1.clone()),
                );
                out.push(Check::RoleSub(vec![a.clone()], inverse(&b)));
                out.push(Check::RoleSub(vec![b], inverse(&a)));
            }
            Component::DisjointObjectProperties(d) => {
                for (i, a) in d.0.iter().enumerate() {
                    out.extend(
                        d.0[i + 1..]
                            .iter()
                            .map(|b| Check::DisjointRoles(a.clone(), b.clone())),
                    );
                }
            }
            Component::EquivalentObjectProperties(e) => {
                for (a, b) in ordered_pairs(&e.0) {
                    out.push(Check::RoleSub(vec![a.clone()], b.clone()));
                }
            }
            Component::TransitiveObjectProperty(t) => {
                out.push(Check::RoleSub(vec![t.0.clone(), t.0.clone()], t.0.clone()))
            }
            Component::ClassAssertion(a) => match &a.i {
                Individual::Named(i) => out.push(Check::Type(i.0.to_string(), a.ce.clone())),
                Individual::Anonymous(b) => anon.add_class(&b.0, a.ce.clone()),
            },
            Component::DataPropertyRange(r) => out.push(Check::Sub(
                thing(),
                ClassExpression::DataAllValuesFrom {
                    dp: r.dp.clone(),
                    dr: r.dr.clone(),
                },
            )),
            Component::DataPropertyAssertion(a) => {
                let has = ClassExpression::DataHasValue {
                    dp: a.dp.clone(),
                    l: a.to.clone(),
                };
                match &a.from {
                    Individual::Named(i) => out.push(Check::Type(i.0.to_string(), has)),
                    Individual::Anonymous(b) => anon.add_class(&b.0, has),
                }
            }
            Component::SameIndividual(s) => {
                for (a, b) in named_pairs(&s.0)? {
                    out.push(Check::Same(a, b));
                }
            }
            Component::DifferentIndividuals(s) => {
                for (a, b) in named_pairs(&s.0)? {
                    out.push(Check::Different(a, b));
                }
            }
            Component::ObjectPropertyAssertion(a) => {
                let (Individual::Named(from), Individual::Named(to)) = (&a.from, &a.to) else {
                    anon.edges
                        .push((a.ope.clone(), a.from.clone(), a.to.clone()));
                    continue;
                };
                let (from, to) = (from.0.to_string(), to.0.to_string());
                out.push(match &a.ope {
                    Ope::ObjectProperty(p) => Check::PropertyValue(p.0.to_string(), from, to),
                    Ope::InverseObjectProperty(p) => {
                        Check::PropertyValue(p.0.to_string(), to, from)
                    }
                });
            }
            // Declarations carry no content, and annotations have no direct semantics.
            Component::AnnotationAssertion(_)
            | Component::SubAnnotationPropertyOf(_)
            | Component::AnnotationPropertyDomain(_)
            | Component::AnnotationPropertyRange(_)
            | Component::DeclareClass(_)
            | Component::DeclareObjectProperty(_)
            | Component::DeclareDataProperty(_)
            | Component::DeclareAnnotationProperty(_)
            | Component::DeclareNamedIndividual(_)
            | Component::DeclareDatatype(_)
            | Component::OntologyID(_) => {}
            other => return Err(format!("conclusion has a {:?} axiom", other.kind())),
        }
    }
    out.extend(anon.checks()?);
    Ok(out)
}

/// The assertions of a conclusion that involve anonymous individuals. Each is existential, so
/// they are read as class expressions: an anonymous individual is the conjunction of its class
/// assertions and of `some` (or `value`, for a named target) over the edges leaving it. That is
/// exact when the anonymous individuals form a forest hanging off named individuals or off
/// roots of their own; a cycle or an individual with two incoming edges is declined.
#[derive(Default)]
struct AnonPattern {
    classes: BTreeMap<String, Vec<Ce>>,
    /// Property assertions with an anonymous end, as written.
    edges: Vec<(Ope, Individual<RcStr>, Individual<RcStr>)>,
    /// Edges leaving each anonymous individual, the property not inverted.
    out_edges: BTreeMap<String, Vec<(Ope, Individual<RcStr>)>>,
    seen: BTreeSet<String>,
}

const CYCLE: &str = "conclusion: a cycle of anonymous individuals";

impl AnonPattern {
    fn add_class(&mut self, b: &str, ce: Ce) {
        self.classes.entry(b.to_string()).or_default().push(ce);
    }

    fn checks(mut self) -> Result<Vec<Check>, String> {
        let mut incoming: BTreeMap<String, usize> = BTreeMap::new();
        let mut from_named = Vec::new();
        for (ope, from, to) in std::mem::take(&mut self.edges) {
            let (ope, from, to) = match ope {
                Ope::InverseObjectProperty(p) => (Ope::ObjectProperty(p), to, from),
                o => (o, from, to),
            };
            if let Individual::Anonymous(t) = &to {
                *incoming.entry(t.0.to_string()).or_default() += 1;
            }
            match from {
                Individual::Anonymous(f) => self
                    .out_edges
                    .entry(f.0.to_string())
                    .or_default()
                    .push((ope, to)),
                Individual::Named(n) => from_named.push((n.0.to_string(), ope, to)),
            }
        }
        if incoming.values().any(|&n| n > 1) {
            return Err("conclusion: an anonymous individual with two incoming edges".into());
        }
        let mut checks = Vec::new();
        for (n, ope, to) in from_named {
            checks.push(Check::Type(n, self.restriction(&ope, &to)?));
        }
        let all: BTreeSet<String> = self
            .classes
            .keys()
            .chain(self.out_edges.keys())
            .chain(incoming.keys())
            .cloned()
            .collect();
        for b in all.iter().filter(|b| !incoming.contains_key(*b)) {
            checks.push(Check::Exists(self.anon_class(b)?));
        }
        if all.iter().any(|b| !self.seen.contains(b)) {
            return Err(CYCLE.into());
        }
        Ok(checks)
    }

    /// `ope value to` for a named target, else `ope some (the class of the anonymous target)`.
    fn restriction(&mut self, ope: &Ope, to: &Individual<RcStr>) -> Result<Ce, String> {
        Ok(match to {
            Individual::Named(_) => ClassExpression::ObjectHasValue {
                ope: ope.clone(),
                i: to.clone(),
            },
            Individual::Anonymous(b) => some(ope, &self.anon_class(&b.0)?),
        })
    }

    /// The class an anonymous individual in a conclusion stands for.
    fn anon_class(&mut self, b: &str) -> Result<Ce, String> {
        if !self.seen.insert(b.to_string()) {
            return Err(CYCLE.into());
        }
        let mut parts: Vec<Ce> = self.classes.get(b).cloned().unwrap_or_default();
        for (ope, to) in self.out_edges.get(b).cloned().unwrap_or_default() {
            parts.push(self.restriction(&ope, &to)?);
        }
        Ok(match parts.len() {
            0 => thing(),
            1 => parts.remove(0),
            _ => ClassExpression::ObjectIntersectionOf(parts),
        })
    }
}

/// Each pair of the named individuals `inds` (an anonymous one is refused: it is existential in
/// a conclusion, which these queries cannot decide).
fn named_pairs(inds: &[Individual<RcStr>]) -> Result<Vec<(String, String)>, String> {
    let names: Vec<String> = inds
        .iter()
        .map(|i| match i {
            Individual::Named(n) => Ok(n.0.to_string()),
            Individual::Anonymous(_) => {
                Err("conclusion relates an anonymous individual".to_string())
            }
        })
        .collect::<Result<_, _>>()?;
    Ok(names
        .iter()
        .enumerate()
        .flat_map(|(i, a)| names[i + 1..].iter().map(move |b| (a.clone(), b.clone())))
        .collect())
}

/// Every ordered pair of distinct positions.
fn ordered_pairs<T>(xs: &[T]) -> impl Iterator<Item = (&T, &T)> {
    xs.iter().enumerate().flat_map(move |(i, a)| {
        xs.iter()
            .enumerate()
            .filter(move |(j, _)| *j != i)
            .map(move |(_, b)| (a, b))
    })
}

impl Check {
    /// A readable form for failure messages.
    pub fn describe(&self) -> String {
        match self {
            Check::Sub(a, b) => format!("SubClassOf({a:?} {b:?})"),
            Check::Disjoint(a, b) => format!("DisjointClasses({a:?} {b:?})"),
            Check::RoleSub(c, s) => format!("SubObjectPropertyOf({c:?} {s:?})"),
            Check::Asymmetric(r) => format!("AsymmetricObjectProperty({r:?})"),
            Check::DisjointRoles(r, s) => format!("DisjointObjectProperties({r:?} {s:?})"),
            Check::Type(i, c) => format!("ClassAssertion({c:?} {i})"),
            Check::Same(a, b) => format!("SameIndividual({a} {b})"),
            Check::Different(a, b) => format!("DifferentIndividuals({a} {b})"),
            Check::PropertyValue(p, a, b) => format!("ObjectPropertyAssertion({p} {a} {b})"),
            Check::Exists(c) => format!("some individual is in {c:?}"),
        }
    }

    /// Is this check entailed by `premise`? `base` is its classification, when the reasoner
    /// could classify it; without one, named subsumptions and the extensions below go to the
    /// reasoner's own queries.
    pub fn entailed(
        &self,
        reasoner: &mut dyn Reasoner,
        premise: &Ontology,
        base: Option<&Classification>,
    ) -> Result<bool, Unsupported> {
        if let Check::Sub(a, b) = self {
            if let (Some(a), Some(b)) = (named(a), named(b)) {
                return match base {
                    Some(base) => Ok(base.entails_subclass(a, b)),
                    None => reasoner.is_subclass_of(premise, a, b),
                };
            }
        }
        if let Check::Type(i, c) = self {
            if let (Some(base), Some(c)) = (base, named(c)) {
                return Ok(base.entails_type(i, c));
            }
        }
        match self {
            Check::Same(a, b) => return reasoner.is_same_individual(premise, a, b),
            Check::Different(a, b) => return reasoner.is_different_individual(premise, a, b),
            Check::PropertyValue(p, a, b) => {
                return reasoner.has_object_property_value(premise, a, p, b)
            }
            _ => {}
        }
        let mut ext = Extension::new(premise);
        let probe = match self {
            Check::Sub(a, b) => {
                let (x, y) = (ext.define(a), ext.define(b));
                Probe::Sub(x, y)
            }
            Check::Disjoint(a, b) => {
                Probe::Unsat(ext.define(&ClassExpression::ObjectIntersectionOf(vec![
                    a.clone(),
                    b.clone(),
                ])))
            }
            Check::Type(i, c) => Probe::Type(i.clone(), ext.define(c)),
            Check::Asymmetric(r) => {
                let t = ext.fresh_role();
                ext.sub_role(&t, r);
                ext.sub_role(&t, &inverse(&t));
                Probe::Unsat(ext.define(&some(&t, &thing())))
            }
            Check::DisjointRoles(r, s) => {
                let t = ext.fresh_role();
                ext.sub_role(&t, r);
                ext.sub_role(&t, s);
                Probe::Unsat(ext.define(&some(&t, &thing())))
            }
            Check::Exists(c) => {
                // Some individual is in `c` unless the premise stays consistent with `c` empty.
                let x = ext.define(c);
                let nothing = ClassExpression::Class(ext.build.class(OWL_NOTHING));
                let x = ClassExpression::Class(ext.build.class(x));
                ext.sub(x, nothing);
                return reasoner.is_consistent(&ext.ontology).map(|ok| !ok);
            }
            Check::Same(..) | Check::Different(..) | Check::PropertyValue(..) => unreachable!(),
            Check::RoleSub(chain, sup) => {
                let nodes: Vec<Ce> = (0..=chain.len()).map(|_| ext.fresh()).collect();
                for (i, r) in chain.iter().enumerate() {
                    ext.sub(nodes[i].clone(), some(r, &nodes[i + 1]));
                }
                let x = ext.define(&some(sup, nodes.last().unwrap()));
                Probe::Sub(named_iri(&nodes[0]), x)
            }
        };
        match probe {
            Probe::Sub(a, b) => reasoner.is_subclass_of(&ext.ontology, &a, &b),
            Probe::Unsat(x) => reasoner.is_unsatisfiable(&ext.ontology, &x),
            Probe::Type(i, x) => reasoner.is_instance_of(&ext.ontology, &i, &x),
        }
    }
}

enum Probe {
    Sub(String, String),
    Unsat(String),
    Type(String, String),
}

fn some(r: &Ope, filler: &Ce) -> Ce {
    ClassExpression::ObjectSomeValuesFrom {
        ope: r.clone(),
        bce: Box::new(filler.clone()),
    }
}

fn named_iri(ce: &Ce) -> String {
    named(ce).unwrap().to_string()
}

/// A copy of the premise being extended with fresh class names.
struct Extension {
    ontology: Ontology,
    build: Build<RcStr>,
    next: usize,
}

impl Extension {
    fn new(premise: &Ontology) -> Self {
        let mut ontology = Ontology::default();
        for ac in premise.iter() {
            ontology.insert(ac.clone());
        }
        Self {
            ontology,
            build: Build::new_rc(),
            next: 0,
        }
    }

    fn fresh(&mut self) -> Ce {
        self.next += 1;
        let iri = format!("urn:pellet-rs:w3c-check#F{}", self.next);
        ClassExpression::Class(self.build.class(iri))
    }

    fn fresh_role(&mut self) -> Ope {
        self.next += 1;
        let iri = format!("urn:pellet-rs:w3c-check#t{}", self.next);
        Ope::ObjectProperty(self.build.object_property(iri))
    }

    fn sub_role(&mut self, sub: &Ope, sup: &Ope) {
        self.ontology
            .insert(AnnotatedComponent::from(Component::from(
                horned_owl::model::SubObjectPropertyOf {
                    sub: SubObjectPropertyExpression::ObjectPropertyExpression(sub.clone()),
                    sup: sup.clone(),
                },
            )));
    }

    fn sub(&mut self, sub: Ce, sup: Ce) {
        self.ontology
            .insert(AnnotatedComponent::from(Component::from(
                horned_owl::model::SubClassOf { sub, sup },
            )));
    }

    /// A fresh class equivalent to `ce`; its IRI.
    fn define(&mut self, ce: &Ce) -> String {
        let x = self.fresh();
        self.ontology
            .insert(AnnotatedComponent::from(Component::from(
                horned_owl::model::EquivalentClasses(vec![x.clone(), ce.clone()]),
            )));
        named_iri(&x)
    }
}

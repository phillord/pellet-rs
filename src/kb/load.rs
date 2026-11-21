//! Loader: horned-owl components to knowledge base (Pellet `PelletVisitor`).
//!
//! One pass over the ontology. Declarations and the class axioms
//! `SubClassOf`, `EquivalentClasses`, `DisjointClasses` and `DisjointUnion` are
//! loaded; everything else is looked up in [`coverage`], the explicit matrix
//! over every [`ComponentKind`]. A component that is not loaded is either
//! recorded as a [`LoadWarning`] or, for annotations and ontology metadata with
//! no logical content, deliberately ignored. Nothing is dropped silently.

use horned_owl::model::{
    AnnotatedComponent, ClassExpression, Component, ComponentKind, DeclareClass,
    DeclareNamedIndividual, DeclareObjectProperty, ForIRI, Individual, Kinded,
    ObjectPropertyExpression, Ontology,
};

use super::KnowledgeBase;
use crate::tbox::Axiom;
use crate::terms::{RoleExpr, TermId};

/// What the loader does with a kind of component.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Coverage {
    /// Translated into the knowledge base.
    Loaded,
    /// No logical content; skipped without a warning.
    Ignored(&'static str),
    /// Has logical content that is not loaded yet; skipped with a warning.
    Deferred(&'static str),
}

/// The coverage matrix: the loader's treatment of every component kind.
/// The match is exhaustive, so a new horned-owl kind fails to compile here.
pub fn coverage(kind: ComponentKind) -> Coverage {
    use ComponentKind::*;
    use Coverage::*;
    const ROLE: &str = "role axioms are loaded by the role/ABox loader task";
    const ABOX: &str = "individual axioms are loaded by the role/ABox loader task";
    const DATA: &str = "datatypes and data properties wait for the DL phase";
    match kind {
        DeclareClass
        | DeclareObjectProperty
        | DeclareNamedIndividual
        | SubClassOf
        | EquivalentClasses
        | DisjointClasses
        | DisjointUnion => Loaded,

        OntologyID
        | DocIRI
        | OntologyAnnotation
        | DeclareAnnotationProperty
        | AnnotationAssertion
        | SubAnnotationPropertyOf
        | AnnotationPropertyDomain
        | AnnotationPropertyRange => Ignored("annotations do not affect reasoning"),

        Import => Deferred("imports are not resolved by the loader"),

        SubObjectPropertyOf
        | EquivalentObjectProperties
        | DisjointObjectProperties
        | InverseObjectProperties
        | ObjectPropertyDomain
        | ObjectPropertyRange
        | FunctionalObjectProperty
        | InverseFunctionalObjectProperty
        | ReflexiveObjectProperty
        | IrreflexiveObjectProperty
        | SymmetricObjectProperty
        | AsymmetricObjectProperty
        | TransitiveObjectProperty => Deferred(ROLE),

        SameIndividual
        | DifferentIndividuals
        | ClassAssertion
        | ObjectPropertyAssertion
        | NegativeObjectPropertyAssertion
        | HasKey => Deferred(ABOX),

        DeclareDataProperty
        | DeclareDatatype
        | SubDataPropertyOf
        | EquivalentDataProperties
        | DisjointDataProperties
        | DataPropertyDomain
        | DataPropertyRange
        | FunctionalDataProperty
        | DatatypeDefinition
        | DataPropertyAssertion
        | NegativeDataPropertyAssertion => Deferred(DATA),

        Rule => Deferred("SWRL rules wait for the DL phase"),
    }
}

/// A component that was not (fully) loaded, and why.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoadWarning {
    pub kind: ComponentKind,
    pub message: String,
}

/// The result of loading: the knowledge base and what was left out.
#[derive(Debug)]
pub struct Loaded<A: ForIRI> {
    pub kb: KnowledgeBase<A>,
    pub warnings: Vec<LoadWarning>,
}

/// Load `ontology` into a fresh knowledge base.
pub fn load<A: ForIRI, O: Ontology<A>>(ontology: &O) -> Loaded<A> {
    let mut loader = Loader {
        kb: KnowledgeBase::new(),
        warnings: Vec::new(),
    };
    for ac in ontology.iter() {
        loader.component(ac);
    }
    Loaded {
        kb: loader.kb,
        warnings: loader.warnings,
    }
}

struct Loader<A: ForIRI> {
    kb: KnowledgeBase<A>,
    warnings: Vec<LoadWarning>,
}

impl<A: ForIRI> Loader<A> {
    fn warn(&mut self, kind: ComponentKind, message: impl Into<String>) {
        self.warnings.push(LoadWarning {
            kind,
            message: message.into(),
        });
    }

    fn component(&mut self, ac: &AnnotatedComponent<A>) {
        let kind = ac.component.kind();
        match &ac.component {
            Component::DeclareClass(DeclareClass(c)) => {
                if !(c.is_thing() || c.is_nothing()) {
                    self.kb.class(&c.0);
                }
            }
            Component::DeclareObjectProperty(DeclareObjectProperty(p)) => {
                self.kb.role(&p.0);
            }
            Component::DeclareNamedIndividual(DeclareNamedIndividual(i)) => {
                self.kb.individual(&Individual::Named(i.clone()));
            }
            Component::SubClassOf(ax) => {
                if let Some(ts) = self.terms(kind, [&ax.sub, &ax.sup]) {
                    self.kb.tbox.add(Axiom::SubClassOf {
                        sub: ts[0],
                        sup: ts[1],
                    });
                }
            }
            Component::EquivalentClasses(ces) => {
                if let Some(ts) = self.terms(kind, &ces.0) {
                    for pair in ts.windows(2) {
                        self.kb.tbox.add(Axiom::EquivalentClasses(pair[0], pair[1]));
                    }
                }
            }
            Component::DisjointClasses(ces) => {
                if let Some(ts) = self.terms(kind, &ces.0) {
                    self.add_disjoint(ts);
                }
            }
            // Pellet: C = or(C1..Cn) plus pairwise disjoint C1..Cn.
            Component::DisjointUnion(ax) => {
                let named = ClassExpression::Class(ax.0.clone());
                if let Some(mut ts) = self.terms(kind, ax.1.iter().chain([&named])) {
                    let c = ts.pop().expect("the named class was appended");
                    let union = self.kb.terms.or(ts.iter().copied());
                    self.kb.tbox.add(Axiom::EquivalentClasses(c, union));
                    self.add_disjoint(ts);
                }
            }
            _ => match coverage(kind) {
                Coverage::Deferred(why) => self.warn(kind, format!("not loaded: {why}")),
                Coverage::Ignored(_) => {}
                Coverage::Loaded => unreachable!("{kind:?} is marked Loaded but has no arm"),
            },
        }
    }

    fn add_disjoint(&mut self, ts: Vec<TermId>) {
        if ts.len() >= 2 {
            self.kb.tbox.add(Axiom::DisjointClasses(ts));
        }
    }

    /// Convert all of `ces`, or warn once and return `None` if any is not
    /// supported (the whole axiom is then skipped).
    fn terms<'c, C>(&mut self, kind: ComponentKind, ces: C) -> Option<Vec<TermId>>
    where
        C: IntoIterator<Item = &'c ClassExpression<A>>,
        A: 'c,
    {
        let mut out = Vec::new();
        for ce in ces {
            match self.class_expression(ce) {
                Ok(t) => out.push(t),
                Err(why) => {
                    self.warn(kind, format!("axiom skipped: {why}"));
                    return None;
                }
            }
        }
        Some(out)
    }

    fn role_expr(&mut self, ope: &ObjectPropertyExpression<A>) -> RoleExpr {
        match ope {
            ObjectPropertyExpression::ObjectProperty(p) => RoleExpr::Named(self.kb.role(&p.0)),
            ObjectPropertyExpression::InverseObjectProperty(p) => {
                RoleExpr::Inverse(self.kb.role(&p.0))
            }
        }
    }

    /// Translate a class expression; `Err` names the unsupported construct.
    fn class_expression(&mut self, ce: &ClassExpression<A>) -> Result<TermId, String> {
        use ClassExpression::*;
        Ok(match ce {
            Class(c) if c.is_thing() => self.kb.terms.top(),
            Class(c) if c.is_nothing() => self.kb.terms.bottom(),
            Class(c) => {
                let id = self.kb.class(&c.0);
                self.kb.terms.class(id)
            }
            ObjectIntersectionOf(ops) => {
                let ts = self.operands(ops)?;
                self.kb.terms.and(ts)
            }
            ObjectUnionOf(ops) => {
                let ts = self.operands(ops)?;
                self.kb.terms.or(ts)
            }
            ObjectComplementOf(c) => {
                let t = self.class_expression(c)?;
                self.kb.terms.not(t)
            }
            ObjectOneOf(inds) => {
                let ts: Vec<_> = inds.iter().map(|i| self.nominal(i)).collect();
                self.kb.terms.or(ts)
            }
            ObjectSomeValuesFrom { ope, bce } => {
                let (r, f) = (self.role_expr(ope), self.class_expression(bce)?);
                self.kb.terms.some(r, f)
            }
            ObjectAllValuesFrom { ope, bce } => {
                let (r, f) = (self.role_expr(ope), self.class_expression(bce)?);
                self.kb.terms.all(r, f)
            }
            ObjectHasValue { ope, i } => {
                let (r, n) = (self.role_expr(ope), self.nominal(i));
                self.kb.terms.some(r, n)
            }
            ObjectHasSelf(ope) => {
                let r = self.role_expr(ope);
                self.kb.terms.self_restriction(r)
            }
            ObjectMinCardinality { n, ope, bce } => {
                let (r, f) = (self.role_expr(ope), self.class_expression(bce)?);
                self.kb.terms.min(*n, r, f)
            }
            ObjectMaxCardinality { n, ope, bce } => {
                let (r, f) = (self.role_expr(ope), self.class_expression(bce)?);
                self.kb.terms.max(*n, r, f)
            }
            ObjectExactCardinality { n, ope, bce } => {
                let (r, f) = (self.role_expr(ope), self.class_expression(bce)?);
                let (lo, hi) = (self.kb.terms.min(*n, r, f), self.kb.terms.max(*n, r, f));
                self.kb.terms.and([lo, hi])
            }
            DataSomeValuesFrom { .. }
            | DataAllValuesFrom { .. }
            | DataHasValue { .. }
            | DataMinCardinality { .. }
            | DataMaxCardinality { .. }
            | DataExactCardinality { .. } => {
                return Err("data restrictions wait for the DL phase".into())
            }
        })
    }

    fn operands(&mut self, ops: &[ClassExpression<A>]) -> Result<Vec<TermId>, String> {
        ops.iter().map(|o| self.class_expression(o)).collect()
    }

    fn nominal(&mut self, i: &Individual<A>) -> TermId {
        let id = self.kb.individual(i);
        self.kb.terms.nominal(id)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::terms::Term;
    use horned_owl::model::{
        ArcStr, Build, DataProperty, DeclareAnnotationProperty, DisjointClasses, DisjointUnion,
        EquivalentClasses, InverseObjectProperties, Literal, MutableOntology,
        ReflexiveObjectProperty, SubClassOf, TransitiveObjectProperty,
    };
    use horned_owl::ontology::set::SetOntology;

    use crate::tbox::Axiom;

    type Onto = SetOntology<ArcStr>;

    fn b() -> Build<ArcStr> {
        Build::new()
    }

    fn cls(b: &Build<ArcStr>, n: &str) -> ClassExpression<ArcStr> {
        ClassExpression::Class(b.class(format!("http://e.org/{n}")))
    }

    fn some(b: &Build<ArcStr>, r: &str, f: ClassExpression<ArcStr>) -> ClassExpression<ArcStr> {
        ClassExpression::ObjectSomeValuesFrom {
            ope: ObjectPropertyExpression::ObjectProperty(
                b.object_property(format!("http://e.org/{r}")),
            ),
            bce: Box::new(f),
        }
    }

    #[test]
    fn declarations_register_names() {
        let b = b();
        let mut o = Onto::default();
        o.insert(DeclareClass(b.class("http://e.org/A")));
        o.insert(DeclareClass(b.class("http://www.w3.org/2002/07/owl#Thing")));
        o.insert(DeclareObjectProperty(b.object_property("http://e.org/r")));
        o.insert(DeclareNamedIndividual(b.named_individual("http://e.org/i")));
        let l = load(&o);
        assert!(l.warnings.is_empty());
        assert_eq!(l.kb.classes().count(), 1);
        assert_eq!(l.kb.role_count(), 1);
        assert_eq!(l.kb.individual_count(), 1);
        assert!(l.kb.tbox.is_empty());
    }

    #[test]
    fn subclass_with_complex_expressions() {
        let b = b();
        let mut o = Onto::default();
        let sub = cls(&b, "A");
        let sup =
            ClassExpression::ObjectIntersectionOf(vec![cls(&b, "B"), some(&b, "r", cls(&b, "C"))]);
        o.insert(SubClassOf { sub, sup });
        let l = load(&o);
        assert!(l.warnings.is_empty());
        let axioms: Vec<_> = l.kb.tbox.iter().collect();
        let [Axiom::SubClassOf { sub, sup }] = axioms[..] else {
            panic!("{axioms:?}")
        };
        assert!(l.kb.terms.is_class(*sub));
        let Term::And(ops) = l.kb.terms.get(*sup) else {
            panic!()
        };
        assert_eq!(ops.len(), 2);
        assert!(ops
            .iter()
            .any(|&t| matches!(l.kb.terms.get(t), Term::Some(RoleExpr::Named(_), _))));
        assert_eq!(l.kb.classes().count(), 3);
        assert_eq!(l.kb.role_count(), 1);
    }

    #[test]
    fn thing_and_nothing_map_to_top_and_bottom() {
        let b = b();
        let mut o = Onto::default();
        let thing = ClassExpression::Class(b.class("http://www.w3.org/2002/07/owl#Thing"));
        let nothing = ClassExpression::Class(b.class("http://www.w3.org/2002/07/owl#Nothing"));
        o.insert(SubClassOf {
            sub: thing,
            sup: nothing,
        });
        let l = load(&o);
        assert_eq!(
            l.kb.tbox.iter().next(),
            Some(&Axiom::SubClassOf {
                sub: l.kb.terms.top(),
                sup: l.kb.terms.bottom()
            })
        );
        assert_eq!(l.kb.classes().count(), 0);
    }

    #[test]
    fn equivalent_classes_chain_pairwise() {
        let b = b();
        let mut o = Onto::default();
        o.insert(EquivalentClasses(vec![
            cls(&b, "A"),
            cls(&b, "B"),
            cls(&b, "C"),
        ]));
        let l = load(&o);
        let pairs: Vec<_> = l.kb.tbox.iter().collect();
        assert_eq!(pairs.len(), 2);
        let (Axiom::EquivalentClasses(a, bb), Axiom::EquivalentClasses(bb2, c)) =
            (pairs[0], pairs[1])
        else {
            panic!()
        };
        assert_eq!(bb, bb2);
        assert!(a != c && a != bb);
    }

    #[test]
    fn disjoint_classes_and_union() {
        let b = b();
        let mut o = Onto::default();
        o.insert(DisjointClasses(vec![
            cls(&b, "A"),
            cls(&b, "B"),
            cls(&b, "C"),
        ]));
        let l = load(&o);
        assert!(matches!(
            l.kb.tbox.iter().next(),
            Some(Axiom::DisjointClasses(ts)) if ts.len() == 3
        ));

        let mut o = Onto::default();
        o.insert(DisjointUnion(
            b.class("http://e.org/U"),
            vec![cls(&b, "A"), cls(&b, "B")],
        ));
        let l = load(&o);
        let axioms: Vec<_> = l.kb.tbox.iter().collect();
        assert_eq!(axioms.len(), 2);
        let Axiom::EquivalentClasses(u, or) = axioms[0] else {
            panic!()
        };
        assert!(l.kb.terms.is_class(*u));
        assert!(matches!(l.kb.terms.get(*or), Term::Or(ops) if ops.len() == 2));
        assert!(matches!(axioms[1], Axiom::DisjointClasses(ts) if ts.len() == 2));
    }

    #[test]
    fn other_expression_forms_translate() {
        let b = b();
        let r =
            ObjectPropertyExpression::InverseObjectProperty(b.object_property("http://e.org/r"));
        let one_of = ClassExpression::ObjectOneOf(vec![Individual::Named(
            b.named_individual("http://e.org/i"),
        )]);
        let has_value = ClassExpression::ObjectHasValue {
            ope: r.clone(),
            i: Individual::Named(b.named_individual("http://e.org/i")),
        };
        let exact = ClassExpression::ObjectExactCardinality {
            n: 2,
            ope: r,
            bce: Box::new(cls(&b, "A")),
        };
        let neg = ClassExpression::ObjectComplementOf(Box::new(cls(&b, "A")));
        let mut o = Onto::default();
        o.insert(DisjointClasses(vec![one_of, has_value, exact, neg]));
        let l = load(&o);
        assert!(l.warnings.is_empty());
        let Some(Axiom::DisjointClasses(ts)) = l.kb.tbox.iter().next() else {
            panic!()
        };
        assert!(matches!(l.kb.terms.get(ts[0]), Term::Nominal(_)));
        assert!(matches!(
            l.kb.terms.get(ts[1]),
            Term::Some(RoleExpr::Inverse(_), _)
        ));
        assert!(matches!(l.kb.terms.get(ts[2]), Term::And(ops) if ops.len() == 2));
        assert!(matches!(l.kb.terms.get(ts[3]), Term::Not(_)));
    }

    #[test]
    fn data_restriction_skips_axiom_with_warning() {
        let b = b();
        let mut o = Onto::default();
        let dp: DataProperty<ArcStr> = b.data_property("http://e.org/d");
        o.insert(SubClassOf {
            sub: cls(&b, "A"),
            sup: ClassExpression::DataHasValue {
                dp,
                l: Literal::Simple {
                    literal: "x".into(),
                },
            },
        });
        let l = load(&o);
        assert!(l.kb.tbox.is_empty());
        assert_eq!(l.warnings.len(), 1);
        assert_eq!(l.warnings[0].kind, ComponentKind::SubClassOf);
        assert!(l.warnings[0].message.contains("data restrictions"));
    }

    #[test]
    fn deferred_components_warn_and_annotations_do_not() {
        let b = b();
        let mut o = Onto::default();
        let r = ObjectPropertyExpression::ObjectProperty(b.object_property("http://e.org/r"));
        o.insert(TransitiveObjectProperty(r.clone()));
        o.insert(ReflexiveObjectProperty(r));
        o.insert(InverseObjectProperties(
            b.object_property("http://e.org/r"),
            b.object_property("http://e.org/s"),
        ));
        o.insert(DeclareAnnotationProperty(
            b.annotation_property("http://e.org/p"),
        ));
        let l = load(&o);
        let mut kinds: Vec<_> = l.warnings.iter().map(|w| w.kind).collect();
        kinds.sort();
        assert_eq!(
            kinds,
            vec![
                ComponentKind::InverseObjectProperties,
                ComponentKind::ReflexiveObjectProperty,
                ComponentKind::TransitiveObjectProperty,
            ]
        );
        assert!(l
            .warnings
            .iter()
            .all(|w| w.message.starts_with("not loaded")));
    }

    #[test]
    fn coverage_matrix_is_complete_and_consistent() {
        let kinds = ComponentKind::all_kinds();
        assert_eq!(kinds.len(), 47);
        let loaded: Vec<_> = kinds
            .iter()
            .filter(|&&k| coverage(k) == Coverage::Loaded)
            .collect();
        assert_eq!(loaded.len(), 7);
        let ignored = kinds
            .iter()
            .filter(|&&k| matches!(coverage(k), Coverage::Ignored(_)))
            .count();
        assert_eq!(ignored, 8);
        // Role and ABox axioms are deferred, never loaded or ignored.
        assert!(matches!(
            coverage(ComponentKind::TransitiveObjectProperty),
            Coverage::Deferred(_)
        ));
        assert!(matches!(
            coverage(ComponentKind::ClassAssertion),
            Coverage::Deferred(_)
        ));
    }
}

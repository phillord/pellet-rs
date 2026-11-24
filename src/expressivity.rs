//! Expressivity of a knowledge base (Pellet `expressivity` package and
//! `ELExpressivityChecker`).
//!
//! [`el_expressivity`] decides whether an ontology is within EL, so that the
//! EL classifier is used only then, and reports the features it found. It
//! collects the flags Pellet's `ELExpressivityChecker` sets; the flags the
//! full `DLExpressivityChecker` adds (negation, universal restrictions,
//! cardinalities, datatypes and so on, which drive strategy and blocking
//! selection) arrive with the DL phase.
//!
//! One deliberate difference from Pellet: its `Expressivity.isEL()` is false
//! when the ontology has individuals, and the tableau then classifies it.
//! Here individuals do not make [`el_expressivity`] fail (the EL saturation
//! gives the same answers, see `el::classifier`); they are reported in
//! [`Expressivity::individual`], and [`Expressivity::is_el`] follows Pellet.

use std::fmt;

use crate::kb::abox::Assertion;
use crate::kb::rbox::{RoleAxiom, RoleBox};
use crate::kb::{KnowledgeBase, BOTTOM_OBJECT_PROPERTY, TOP_OBJECT_PROPERTY};
use crate::tbox::Axiom;
use crate::terms::{RoleExpr, Term, TermId, Terms};
use horned_owl::model::ForIRI;

/// An expression or axiom outside EL was found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NotEl(pub String);

/// The features found in an EL ontology (Pellet `Expressivity`, the flags
/// `ELExpressivityChecker` sets).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Expressivity {
    /// `DisjointClasses`, or a class subsumed by or equivalent to `Nothing`.
    pub disjoint_classes: bool,
    /// An inverse role anywhere in the role axioms or role assertions.
    pub inverse: bool,
    pub transitivity: bool,
    pub reflexivity: bool,
    /// Some role has a sub-role chain that is not just `s o s`.
    pub complex_sub_roles: bool,
    /// Some user role has a proper sub-role.
    pub role_hierarchy: bool,
    /// A role domain or range.
    pub domain: bool,
    pub range: bool,
    /// The ontology has individuals.
    pub individual: bool,
    /// A class expression mentions an individual (`ObjectOneOf`,
    /// `ObjectHasValue`).
    pub nominal: bool,
}

impl Expressivity {
    /// Pellet's `isEL()`: within EL, with no individuals.
    pub fn is_el(&self) -> bool {
        !self.inverse && !self.individual && !self.nominal
    }
}

/// The DL name Pellet prints, restricted to the flags collected so far:
/// `EL`, `ELH` or `EL+` when [`Self::is_el`], else `NotEL`.
impl fmt::Display for Expressivity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if !self.is_el() {
            return f.write_str("NotEL");
        }
        f.write_str("EL")?;
        if self.complex_sub_roles
            || self.reflexivity
            || self.domain
            || self.range
            || self.disjoint_classes
        {
            f.write_str("+")
        } else if self.role_hierarchy {
            f.write_str("H")
        } else {
            Ok(())
        }
    }
}

/// Pellet's `ELSyntaxUtils.isEL`: classes, `Nothing`, `Top`, conjunction and
/// existential restriction over a named role.
fn is_el_term(terms: &Terms, t: TermId) -> bool {
    match terms.get(t) {
        Term::Top | Term::Bottom | Term::Class(_) => true,
        Term::And(operands) => operands.iter().all(|&o| is_el_term(terms, o)),
        Term::Some(RoleExpr::Named(_), filler) => is_el_term(terms, *filler),
        _ => false,
    }
}

/// Pellet's `simplify(t)` is `Nothing`: the term reduces to `Nothing` by
/// removing `Top` and propagating `Nothing` through `And` (already done by
/// [`Terms::and`]) and `Some`.
fn is_bottom(terms: &Terms, t: TermId) -> bool {
    match terms.get(t) {
        Term::Bottom => true,
        Term::Some(_, filler) => is_bottom(terms, *filler),
        _ => false,
    }
}

fn is_inverse(r: &RoleExpr) -> bool {
    matches!(r, RoleExpr::Inverse(_))
}

/// Whether a role axiom mentions an inverse role.
fn has_inverse(axiom: &RoleAxiom) -> bool {
    match axiom {
        RoleAxiom::SubRole { sub, sup } | RoleAxiom::EquivalentRoles(sub, sup) => {
            is_inverse(sub) || is_inverse(sup)
        }
        RoleAxiom::SubRoleChain { chain, sup } => is_inverse(sup) || chain.iter().any(is_inverse),
        RoleAxiom::Disjoint(r, s) => is_inverse(r) || is_inverse(s),
        RoleAxiom::Transitive(r)
        | RoleAxiom::Reflexive(r)
        | RoleAxiom::Irreflexive(r)
        | RoleAxiom::Asymmetric(r)
        | RoleAxiom::Functional(r) => is_inverse(r),
        RoleAxiom::Domain { role, .. } | RoleAxiom::Range { role, .. } => is_inverse(role),
    }
}

fn not_el_term(terms: &Terms, t: TermId) -> Result<(), NotEl> {
    if is_el_term(terms, t) {
        Ok(())
    } else {
        Err(NotEl(format!("{:?} is not an EL expression", terms.get(t))))
    }
}

/// Check the class axioms and collect `disjoint_classes`.
fn check_tbox<A: ForIRI>(kb: &KnowledgeBase<A>, ex: &mut Expressivity) -> Result<(), NotEl> {
    let terms = &kb.terms;
    for axiom in kb.tbox.iter() {
        match axiom {
            Axiom::SubClassOf { sub, sup } => {
                not_el_term(terms, *sub)?;
                not_el_term(terms, *sup)?;
                ex.disjoint_classes |= is_bottom(terms, *sup);
            }
            Axiom::EquivalentClasses(a, b) => {
                not_el_term(terms, *a)?;
                not_el_term(terms, *b)?;
                ex.disjoint_classes |= is_bottom(terms, *a) || is_bottom(terms, *b);
            }
            Axiom::DisjointClasses(members) => {
                ex.disjoint_classes = true;
                members.iter().try_for_each(|&m| not_el_term(terms, m))?;
            }
        }
    }
    Ok(())
}

/// Check the role axioms and collect the role flags. `roles` is the prepared
/// closure of `kb`'s role axioms.
fn check_rbox<A: ForIRI>(
    kb: &KnowledgeBase<A>,
    roles: &RoleBox,
    ex: &mut Expressivity,
) -> Result<(), NotEl> {
    for axiom in kb.rbox.iter() {
        if has_inverse(axiom) {
            return Err(NotEl("inverse roles are not EL".into()));
        }
        match axiom {
            RoleAxiom::Functional(_) => return Err(NotEl("functional roles are not EL".into())),
            RoleAxiom::Irreflexive(_) => {
                return Err(NotEl("irreflexive roles are not EL".into()));
            }
            RoleAxiom::Asymmetric(_) => return Err(NotEl("asymmetric roles are not EL".into())),
            RoleAxiom::Disjoint(..) => return Err(NotEl("disjoint roles are not EL".into())),
            RoleAxiom::Domain { class, .. } => {
                not_el_term(&kb.terms, *class)?;
                ex.domain = true;
            }
            RoleAxiom::Range { class, .. } => {
                not_el_term(&kb.terms, *class)?;
                ex.range = true;
            }
            _ => {}
        }
    }
    let built_in = [TOP_OBJECT_PROPERTY, BOTTOM_OBJECT_PROPERTY].map(|iri| kb.role_named(iri));
    for (id, _) in kb.roles().filter(|(id, _)| !built_in.contains(&Some(*id))) {
        let r = RoleExpr::Named(id);
        ex.transitivity |= roles.is_transitive(r);
        ex.reflexivity |= roles.is_reflexive(r);
        ex.complex_sub_roles |= roles.has_complex_sub_role(r);
        // The sub-roles include the role itself, and the bottom role if used.
        ex.role_hierarchy |= roles.sub_roles(r).iter().any(|&s| match s {
            RoleExpr::Named(n) => n != id && built_in[1] != Some(n),
            RoleExpr::Inverse(_) => true,
        });
    }
    Ok(())
}

/// Decide whether `kb` is within EL and collect the features found (Pellet
/// `ELExpressivityChecker.compute`). `roles` is [`KnowledgeBase::prepare_roles`].
///
/// Individuals are accepted (see the module documentation) when their types
/// are EL. Irreflexive, asymmetric and disjoint roles are refused; data properties are not
/// representable in the knowledge base yet.
pub fn el_expressivity<A: ForIRI>(
    kb: &KnowledgeBase<A>,
    roles: &RoleBox,
) -> Result<Expressivity, NotEl> {
    if kb.has_nominal_expressions {
        return Err(NotEl("nominals are not EL".into()));
    }
    let mut ex = Expressivity {
        individual: kb.individual_count() > 0,
        ..Expressivity::default()
    };
    for assertion in kb.abox.iter() {
        match assertion {
            Assertion::Class { class, .. } => not_el_term(&kb.terms, *class)?,
            Assertion::Role { role, .. } if is_inverse(role) => {
                return Err(NotEl("inverse roles are not EL".into()));
            }
            _ => {}
        }
    }
    check_tbox(kb, &mut ex)?;
    check_rbox(kb, roles, &mut ex)?;
    Ok(ex)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kb::load::load;
    use crate::test_support::parse_ofn;

    fn check(body: &str) -> Result<Expressivity, NotEl> {
        let kb = load(&parse_ofn(body)).kb;
        el_expressivity(&kb, &kb.prepare_roles())
    }

    fn name(body: &str) -> String {
        check(body).unwrap().to_string()
    }

    #[test]
    fn plain_el() {
        let body = "SubClassOf(:A ObjectSomeValuesFrom(:r ObjectIntersectionOf(:B :C)))";
        assert_eq!(name(body), "EL");
        assert!(check(body).unwrap().is_el());
    }

    #[test]
    fn role_hierarchy_is_elh() {
        assert_eq!(name("SubObjectPropertyOf(:s :r)"), "ELH");
    }

    #[test]
    fn el_plus_features() {
        assert_eq!(name("ObjectPropertyDomain(:r :A)"), "EL+");
        assert_eq!(name("DisjointClasses(:A :B)"), "EL+");
        assert_eq!(
            name("SubClassOf(:A <http://www.w3.org/2002/07/owl#Nothing>)"),
            "EL+"
        );
        assert_eq!(
            name("SubClassOf(:A ObjectSomeValuesFrom(:r <http://www.w3.org/2002/07/owl#Nothing>))"),
            "EL+"
        );
        assert_eq!(name("ReflexiveObjectProperty(:r)"), "EL+");
        let transitive = check("TransitiveObjectProperty(:r)").unwrap();
        assert!(transitive.transitivity && !transitive.reflexivity);
        let chain = check("SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t)").unwrap();
        assert!(chain.complex_sub_roles);
        assert_eq!(chain.to_string(), "EL+");
    }

    #[test]
    fn range_is_reported() {
        let ex = check("ObjectPropertyRange(:r :A)").unwrap();
        assert!(ex.range && !ex.domain);
    }

    #[test]
    fn plain_equivalence_is_not_disjointness() {
        assert!(!check("EquivalentClasses(:A :B)").unwrap().disjoint_classes);
        assert!(
            check("EquivalentClasses(:A <http://www.w3.org/2002/07/owl#Nothing>)")
                .unwrap()
                .disjoint_classes
        );
    }

    #[test]
    fn individuals_are_accepted_but_not_pellet_el() {
        let ex = check("ClassAssertion(:A :i)").unwrap();
        assert!(ex.individual && !ex.is_el());
        assert_eq!(ex.to_string(), "NotEL");
    }

    #[test]
    fn non_el_class_expressions_are_refused() {
        for sup in [
            "ObjectComplementOf(:B)",
            "ObjectUnionOf(:B :C)",
            "ObjectAllValuesFrom(:r :B)",
            "ObjectMinCardinality(2 :r :B)",
            "ObjectSomeValuesFrom(ObjectInverseOf(:r) :B)",
            "ObjectHasSelf(:r)",
        ] {
            assert!(check(&format!("SubClassOf(:A {sup})")).is_err(), "{sup}");
        }
        assert!(check("DisjointClasses(:A ObjectComplementOf(:B))").is_err());
        assert!(check("ObjectPropertyDomain(:r ObjectUnionOf(:A :B))").is_err());
        assert!(check("ClassAssertion(ObjectUnionOf(:A :B) :i)").is_err());
    }

    #[test]
    fn nominals_are_refused() {
        assert!(check("SubClassOf(:A ObjectOneOf(:i))").is_err());
        assert!(check("SubClassOf(:A ObjectHasValue(:r :i))").is_err());
    }

    #[test]
    fn inverse_roles_are_refused() {
        assert!(check("SubObjectPropertyOf(ObjectInverseOf(:s) :r)").is_err());
        assert!(check("ObjectPropertyAssertion(ObjectInverseOf(:r) :a :b)").is_err());
    }

    #[test]
    fn top_and_bottom_roles_are_not_a_hierarchy() {
        let body = "SubClassOf(:A ObjectSomeValuesFrom(<http://www.w3.org/2002/07/owl#bottomObjectProperty> :B))";
        assert_eq!(name(body), "EL");
    }
}

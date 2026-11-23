//! Knowledge base, ABox and RBox (Pellet `org.mindswap.pellet`).
//!
//! The knowledge base owns the term arena, the interned names and the
//! asserted axioms. Names are interned into the `u32` ids of [`crate::terms`],
//! so everything downstream is independent of the IRI representation `A`.
//! [`load`] fills it from a horned-owl ontology.

use std::collections::HashMap;
use std::hash::Hash;

use horned_owl::model::{ForIRI, Individual, IRI};

use crate::reasoner::Unsupported;
use crate::tableau::session;
use crate::tbox::unfolder::Unfolder;
use crate::tbox::Axioms;
use crate::terms::{ClassId, IndividualId, RoleExpr, RoleId, TermId, Terms};
use abox::Assertions;
use rbox::{RoleAxiom, RoleAxioms, RoleBox};

pub mod abox;
pub mod load;
pub mod rbox;

pub const TOP_OBJECT_PROPERTY: &str = "http://www.w3.org/2002/07/owl#topObjectProperty";
pub const BOTTOM_OBJECT_PROPERTY: &str = "http://www.w3.org/2002/07/owl#bottomObjectProperty";

/// Hands out dense `u32` ids to keys, in first-seen order.
#[derive(Debug)]
struct Interner<K> {
    keys: Vec<K>,
    index: HashMap<K, u32>,
}

impl<K> Default for Interner<K> {
    fn default() -> Self {
        Interner {
            keys: Vec::new(),
            index: HashMap::new(),
        }
    }
}

impl<K: Clone + Eq + Hash> Interner<K> {
    fn intern(&mut self, key: &K) -> u32 {
        if let Some(&id) = self.index.get(key) {
            return id;
        }
        let id = u32::try_from(self.keys.len()).expect("more than u32::MAX names");
        self.keys.push(key.clone());
        self.index.insert(key.clone(), id);
        id
    }
}

/// Knowledge base, generic over the IRI representation of the source ontology.
#[derive(Debug)]
pub struct KnowledgeBase<A: ForIRI> {
    pub terms: Terms,
    pub tbox: Axioms,
    pub rbox: RoleAxioms,
    pub abox: Assertions,
    /// Whether a class expression (not an assertion) mentions an individual,
    /// as `ObjectOneOf` or `ObjectHasValue` do. Neither is EL.
    pub has_nominal_expressions: bool,
    classes: Interner<IRI<A>>,
    roles: Interner<IRI<A>>,
    individuals: Interner<Individual<A>>,
    /// How many terms are closed under transitivity for the role axioms counted first (see
    /// [`session::is_satisfiable_closed`]); starts again when the role axioms change.
    transitivity_closed: (usize, usize),
}

impl<A: ForIRI> Default for KnowledgeBase<A> {
    fn default() -> Self {
        Self::new()
    }
}

impl<A: ForIRI> KnowledgeBase<A> {
    pub fn new() -> Self {
        Self {
            terms: Terms::new(),
            tbox: Axioms::default(),
            rbox: RoleAxioms::default(),
            abox: Assertions::default(),
            has_nominal_expressions: false,
            classes: Interner::default(),
            roles: Interner::default(),
            individuals: Interner::default(),
            transitivity_closed: (0, 0),
        }
    }

    /// Id of the named class `iri`, registering it if new. `owl:Thing` and
    /// `owl:Nothing` are not classes here; the loader maps them to `Top` and
    /// `Bottom`.
    pub fn class(&mut self, iri: &IRI<A>) -> ClassId {
        let c = ClassId(self.classes.intern(iri));
        self.terms.set_class_name(c, iri.as_ref());
        c
    }

    pub fn role(&mut self, iri: &IRI<A>) -> RoleId {
        let r = RoleId(self.roles.intern(iri));
        let name = match iri.as_ref() {
            TOP_OBJECT_PROPERTY => "_TOP_OBJECT_PROPERTY_",
            BOTTOM_OBJECT_PROPERTY => "_BOTTOM_OBJECT_PROPERTY_",
            other => other,
        };
        self.terms.set_role_name(r, name);
        r
    }

    pub fn individual(&mut self, i: &Individual<A>) -> IndividualId {
        let id = IndividualId(self.individuals.intern(i));
        self.terms.set_individual_name(id, &format!("{i:?}"));
        id
    }

    /// Named classes in registration order.
    pub fn classes(&self) -> impl Iterator<Item = (ClassId, &IRI<A>)> {
        (0..).map(ClassId).zip(&self.classes.keys)
    }

    pub fn class_iri(&self, c: ClassId) -> &IRI<A> {
        &self.classes.keys[c.0 as usize]
    }

    /// Named roles in registration order.
    pub fn roles(&self) -> impl Iterator<Item = (RoleId, &IRI<A>)> {
        (0..).map(RoleId).zip(&self.roles.keys)
    }

    /// The named role with this IRI, if the ontology mentions it.
    pub fn role_named(&self, iri: &str) -> Option<RoleId> {
        self.roles()
            .find(|(_, i)| i.as_ref() == iri)
            .map(|(r, _)| r)
    }

    pub fn role_count(&self) -> usize {
        self.roles.keys.len()
    }

    /// Role closure over the asserted role axioms (Pellet `rbox.prepare()`),
    /// plus what Pellet's `RBox` says of the built-in object properties
    /// (see [`Self::built_in_role_axioms`]).
    pub fn prepare_roles(&self) -> RoleBox {
        RoleBox::prepare(&self.built_in_role_axioms(), self.role_count())
    }

    /// The asserted role axioms with those Pellet's `RBox` gives the built-in
    /// roles when they occur: `owl:topObjectProperty` is reflexive and above
    /// every role; `owl:bottomObjectProperty` is below every role and has
    /// range `Nothing`, so it has no edges. (Pellet also makes the top role
    /// transitive, but its EL classifier ignores that unless the ontology has
    /// complex roles of its own, and the EL classifier declines the top role
    /// in restrictions, where it would matter.)
    fn built_in_role_axioms(&self) -> RoleAxioms {
        let mut axioms = self.rbox.clone();
        let top = self.role_named(TOP_OBJECT_PROPERTY).map(RoleExpr::Named);
        let bottom = self.role_named(BOTTOM_OBJECT_PROPERTY).map(RoleExpr::Named);
        for (r, _) in self.roles() {
            let r = RoleExpr::Named(r);
            if let Some(top) = top.filter(|&t| t != r) {
                axioms.add(RoleAxiom::SubRole { sub: r, sup: top });
            }
            if let Some(bottom) = bottom.filter(|&b| b != r) {
                axioms.add(RoleAxiom::SubRole {
                    sub: bottom,
                    sup: r,
                });
            }
        }
        if let Some(top) = top {
            axioms.add(RoleAxiom::Reflexive(top));
        }
        if let Some(role) = bottom {
            let class = self.terms.bottom();
            axioms.add(RoleAxiom::Range { role, class });
        }
        axioms
    }

    /// Is the class expression `c` satisfiable with respect to the TBox and role box? Builds the
    /// unfolding TBox on each call; caching it waits for the DL reasoner object. `Err` for what
    /// the tableau has no rules for yet (see [`session::is_satisfiable`]). Axioms the loader
    /// skipped with a warning are not part of the KB, so the answer holds for the loaded part.
    pub fn is_satisfiable(&mut self, c: TermId) -> Result<bool, Unsupported> {
        // Role absorption (Pellet `TgBox.absorbRole`): a general axiom `some(r, ..) and rest subClassOf Nothing` becomes
        // a domain of `r`, applied to every edge below `r`, unless `r` has a complex sub-role.
        let simple = self.prepare_roles();
        let simple_role = |r| !simple.has_complex_sub_role(r);
        let (unfolder, absorbed) =
            Unfolder::from_axioms(&mut self.terms, &self.tbox, Some(&simple_role));
        let mut role_axioms = self.built_in_role_axioms();
        for &(role, class) in &absorbed.domains {
            role_axioms.add(RoleAxiom::Domain { role, class });
        }
        let roles = RoleBox::prepare(&role_axioms, self.role_count());
        let c = self.terms.nnf(c);
        if self.transitivity_closed.0 != self.rbox.len() {
            self.transitivity_closed = (self.rbox.len(), 0);
        }
        session::is_satisfiable_closed(
            &mut self.terms,
            &unfolder,
            &roles,
            &absorbed.ranges,
            c,
            &mut self.transitivity_closed.1,
        )
    }

    /// Is the ontology consistent? Only the TBox and role box are reasoned over: with
    /// assertions or nominals this is `Err` until the ABox rules exist (TASK-26).
    pub fn is_consistent(&mut self) -> Result<bool, Unsupported> {
        if !self.abox.is_empty() || self.has_nominal_expressions {
            return Err(Unsupported("consistency with individuals".into()));
        }
        let top = self.terms.top();
        self.is_satisfiable(top)
    }

    /// Individuals in registration order, named and anonymous.
    pub fn individuals(&self) -> impl Iterator<Item = (IndividualId, &Individual<A>)> {
        (0..).map(IndividualId).zip(&self.individuals.keys)
    }

    pub fn individual_count(&self) -> usize {
        self.individuals.keys.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use horned_owl::model::{ArcStr, Build};

    #[test]
    fn builds_with_arcstr() {
        let _kb: KnowledgeBase<ArcStr> = KnowledgeBase::new();
    }

    #[test]
    fn interning_is_stable_and_separate_per_kind() {
        let b = Build::<ArcStr>::new();
        let mut kb = KnowledgeBase::new();
        let a = b.iri("http://e.org/a");
        let c1 = kb.class(&a);
        assert_eq!(c1, kb.class(&a));
        let c2 = kb.class(&b.iri("http://e.org/b"));
        assert_ne!(c1, c2);
        assert_eq!(kb.role(&a), RoleId(0));
        assert_eq!(kb.class_iri(c2), &b.iri("http://e.org/b"));
        let names: Vec<_> = kb.classes().map(|(c, _)| c).collect();
        assert_eq!(names, vec![c1, c2]);
        assert_eq!(kb.role_count(), 1);
        assert_eq!(kb.individual_count(), 0);
    }
}

//! Knowledge base, ABox and RBox (Pellet `org.mindswap.pellet`).
//!
//! The knowledge base owns the term arena, the interned names and the
//! asserted axioms. Names are interned into the `u32` ids of [`crate::terms`],
//! so everything downstream is independent of the IRI representation `A`.
//! [`load`] fills it from a horned-owl ontology.

use std::collections::HashMap;
use std::hash::Hash;

use horned_owl::model::{ForIRI, Individual, IRI};

use crate::tbox::Axioms;
use crate::terms::{ClassId, IndividualId, RoleId, Terms};
use abox::Assertions;
use rbox::{RoleAxioms, RoleBox};

pub mod abox;
pub mod load;
pub mod rbox;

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
        }
    }

    /// Id of the named class `iri`, registering it if new. `owl:Thing` and
    /// `owl:Nothing` are not classes here; the loader maps them to `Top` and
    /// `Bottom`.
    pub fn class(&mut self, iri: &IRI<A>) -> ClassId {
        ClassId(self.classes.intern(iri))
    }

    pub fn role(&mut self, iri: &IRI<A>) -> RoleId {
        RoleId(self.roles.intern(iri))
    }

    pub fn individual(&mut self, i: &Individual<A>) -> IndividualId {
        IndividualId(self.individuals.intern(i))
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

    pub fn role_count(&self) -> usize {
        self.roles.keys.len()
    }

    /// Role closure over the asserted role axioms (Pellet `rbox.prepare()`).
    pub fn prepare_roles(&self) -> RoleBox {
        RoleBox::prepare(&self.rbox, self.role_count())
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

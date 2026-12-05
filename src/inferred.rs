//! What a classification entails, as horned-owl axioms a caller can serialise.
//!
//! The categories, their names and the defaults follow ROBOT `reason`
//! (`--axiom-generators`, `--include-indirect`). Only named classes and named individuals
//! appear. Tautologies are left out (`C SubClassOf owl:Thing`, `owl:Nothing SubClassOf C`,
//! `a : owl:Thing`), but an axiom is given whether or not the ontology already asserts it.
//!
//! An unsatisfiable class `C` is stated once, not as a subclass of every class:
//! `C SubClassOf owl:Nothing` among the subclass axioms, and as a member of the
//! `owl:Nothing` set among the equivalences. An inconsistent ontology entails every axiom,
//! so it has no useful set of them and the answer is `None`, as for
//! [`ClassHierarchy::to_tree`].

use std::collections::BTreeSet;

use horned_owl::model::{
    AnnotatedComponent, Build, Class, ClassAssertion, ClassExpression, Component, DeclareClass,
    DeclareNamedIndividual, EquivalentClasses, ForIRI, Individual, MutableOntology,
    NamedIndividual, SubClassOf, IRI,
};
use horned_owl::ontology::set::SetOntology;

use crate::api::ClassHierarchy;
use crate::reasoner::{OWL_NOTHING, OWL_THING};

/// A category of inferred axiom (ROBOT's axiom generators).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum AxiomGenerator {
    /// `SubClassOf` between named classes, not counting equivalent ones.
    SubClass,
    /// One `EquivalentClasses` for each set of two or more equivalent named classes.
    EquivalentClass,
    /// `ClassAssertion` of a named class for a named individual.
    ClassAssertion,
}

/// Which inferred axioms to give. The default is ROBOT's: direct subclass axioms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AxiomSelection {
    pub generators: BTreeSet<AxiomGenerator>,
    /// Give every superclass and type, not only the direct (most specific) ones.
    pub include_indirect: bool,
}

impl Default for AxiomSelection {
    fn default() -> Self {
        Self::new([AxiomGenerator::SubClass])
    }
}

impl AxiomSelection {
    /// The direct axioms of `generators`.
    pub fn new(generators: impl IntoIterator<Item = AxiomGenerator>) -> Self {
        AxiomSelection {
            generators: generators.into_iter().collect(),
            include_indirect: false,
        }
    }

    /// The direct axioms of every category.
    pub fn every_category() -> Self {
        use AxiomGenerator::*;
        Self::new([SubClass, EquivalentClass, ClassAssertion])
    }

    /// This selection with the indirect axioms too.
    pub fn with_indirect(mut self) -> Self {
        self.include_indirect = true;
        self
    }
}

impl<A: ForIRI> ClassHierarchy<A> {
    /// The entailed axioms of the categories in `selection`, without annotations, in a fixed
    /// order. `None` if the ontology is inconsistent.
    pub fn inferred_axioms(
        &self,
        selection: &AxiomSelection,
    ) -> Option<BTreeSet<AnnotatedComponent<A>>> {
        if !self.is_consistent() {
            return None;
        }
        let build = Build::<A>::new();
        let thing = build.iri(OWL_THING);
        let nothing = build.iri(OWL_NOTHING);
        let class = |iri: &IRI<A>| ClassExpression::Class(Class(iri.clone()));
        let unsatisfiable = self.unsatisfiable();
        let direct = !selection.include_indirect;
        let mut axioms = BTreeSet::new();
        let mut add = |component: Component<A>| {
            axioms.insert(AnnotatedComponent::from(component));
        };
        for generator in &selection.generators {
            match generator {
                AxiomGenerator::SubClass => {
                    for sub in self.classes().filter(|&c| *c != nothing) {
                        let sups = if unsatisfiable.contains(sub) {
                            BTreeSet::from([nothing.clone()])
                        } else {
                            self.subsumers(sub, direct).unwrap_or_default()
                        };
                        for sup in sups.iter().filter(|&c| *c != thing) {
                            add(SubClassOf {
                                sub: class(sub),
                                sup: class(sup),
                            }
                            .into());
                        }
                    }
                }
                AxiomGenerator::EquivalentClass => {
                    for c in self.classes() {
                        let mut set = self.equivalents(c).unwrap_or_default();
                        // Once for each set, from its first member.
                        if set.first().is_some_and(|first| c < first) {
                            set.insert(c.clone());
                            add(EquivalentClasses(set.iter().map(class).collect()).into());
                        }
                    }
                }
                AxiomGenerator::ClassAssertion => {
                    for individual in self.individuals() {
                        for t in self.types(individual, direct).unwrap_or_default() {
                            if t != thing {
                                add(ClassAssertion {
                                    ce: class(&t),
                                    i: Individual::Named(NamedIndividual(individual.clone())),
                                }
                                .into());
                            }
                        }
                    }
                }
            }
        }
        Some(axioms)
    }

    /// [`inferred_axioms`](Self::inferred_axioms) as an ontology of their own, with a
    /// declaration of each class and individual they mention (which the RDF syntaxes need to
    /// read them back). To write the input together with what it entails, insert the axioms
    /// into it instead.
    pub fn inferred_ontology(&self, selection: &AxiomSelection) -> Option<SetOntology<A>> {
        let axioms = self.inferred_axioms(selection)?;
        let build = Build::<A>::new();
        let built_in = [build.iri(OWL_THING), build.iri(OWL_NOTHING)];
        let mut ontology = SetOntology::default();
        for ac in axioms {
            let classes: Vec<&ClassExpression<A>> = match &ac.component {
                Component::SubClassOf(SubClassOf { sub, sup }) => vec![sub, sup],
                Component::EquivalentClasses(EquivalentClasses(set)) => set.iter().collect(),
                Component::ClassAssertion(ClassAssertion { ce, i }) => {
                    if let Individual::Named(i) = i {
                        ontology.insert(DeclareNamedIndividual(i.clone()));
                    }
                    vec![ce]
                }
                _ => unreachable!("not a generated kind of axiom"),
            };
            for ce in classes {
                match ce {
                    ClassExpression::Class(c) if !built_in.contains(&c.0) => {
                        ontology.insert(DeclareClass(c.clone()));
                    }
                    _ => {}
                }
            }
            ontology.insert(ac);
        }
        Some(ontology)
    }
}

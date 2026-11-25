//! Which intersections each concept is a conjunct of.
//!
//! When `sub` gains the super class `sup`, every intersection that has `sup`
//! as a conjunct is checked: `sub` is a subclass of it if it has all the
//! other conjuncts too. A hub concept can be a conjunct of very many
//! intersections, so the other conjuncts are stored as concept ids, ready to
//! test, rather than found through the terms on every check.

use rustc_hash::FxHashMap as HashMap;

use super::concept::ConceptId;

/// An intersection, seen from one of its conjuncts.
#[derive(Debug, PartialEq, Eq)]
pub struct Conjunction {
    /// The concept of the whole intersection.
    pub whole: ConceptId,
    /// The concepts of its other conjuncts.
    pub others: Box<[ConceptId]>,
}

#[derive(Debug, Default)]
pub struct Conjunctions {
    by_conjunct: HashMap<ConceptId, Vec<Conjunction>>,
}

impl Conjunctions {
    /// Record that `whole` is the intersection of `conjuncts`.
    pub fn add(&mut self, whole: ConceptId, conjuncts: &[ConceptId]) {
        for &conjunct in conjuncts {
            let others = conjuncts.iter().copied().filter(|&c| c != conjunct);
            self.by_conjunct
                .entry(conjunct)
                .or_default()
                .push(Conjunction {
                    whole,
                    others: others.collect(),
                });
        }
    }

    /// The intersections that have `conjunct` as a conjunct.
    pub fn containing(&self, conjunct: ConceptId) -> &[Conjunction] {
        self.by_conjunct.get(&conjunct).map_or(&[], Vec::as_slice)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::el::concept::Concepts;
    use crate::terms::{ClassId, Terms};

    #[test]
    fn each_conjunct_sees_the_others() {
        let mut terms = Terms::new();
        let mut concepts = Concepts::new(false);
        let [a, b, c, ab, abc] = [0, 1, 2, 3, 4].map(|i| {
            let t = terms.class(ClassId(i));
            concepts.intern(t)
        });
        let mut conjunctions = Conjunctions::default();
        conjunctions.add(ab, &[a, b]);
        conjunctions.add(abc, &[a, b, c]);
        assert_eq!(
            conjunctions.containing(a),
            [
                Conjunction {
                    whole: ab,
                    others: [b].into()
                },
                Conjunction {
                    whole: abc,
                    others: [b, c].into()
                },
            ]
        );
        assert_eq!(
            conjunctions.containing(c),
            [Conjunction {
                whole: abc,
                others: [a, b].into()
            }]
        );
        assert!(conjunctions.containing(ab).is_empty());
    }
}

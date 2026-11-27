//! Which intersections each concept is a conjunct of.
//!
//! When `sub` gains the super class `sup`, the intersections that have `sup`
//! as a conjunct are checked: `sub` is a subclass of one if it has all the
//! other conjuncts too. A hub concept can be a conjunct of very many
//! intersections (on FTC, 650 per new fact, 3 billion checks in all, most of
//! the saturation time), so the work is bounded by the smaller of two sets.
//!
//! Intersections of two classes, nearly all of them, are also indexed by the
//! pair of conjuncts: `sub` then looks up each of its own super classes
//! together with `sup`, instead of testing every intersection of `sup`.
//! Other intersections (one or three or more distinct conjuncts) are tested
//! in full, with the other conjuncts stored as concept ids, ready to test.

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

/// An unordered pair of conjuncts.
type Pair = (ConceptId, ConceptId);

fn pair(a: ConceptId, b: ConceptId) -> Pair {
    if a <= b {
        (a, b)
    } else {
        (b, a)
    }
}

#[derive(Debug, Default)]
pub struct Conjunctions {
    /// The intersections with other than one other conjunct, by conjunct.
    by_conjunct: HashMap<ConceptId, Vec<Conjunction>>,
    /// The wholes of the intersections of exactly two conjuncts, by the pair.
    by_pair: HashMap<Pair, Vec<ConceptId>>,
    /// The same intersections by conjunct, as `(the other conjunct, the whole)`.
    partners: HashMap<ConceptId, Vec<(ConceptId, ConceptId)>>,
}

impl Conjunctions {
    /// Record that `whole` is the intersection of `conjuncts`.
    pub fn add(&mut self, whole: ConceptId, conjuncts: &[ConceptId]) {
        if let &[a, b] = conjuncts {
            if a != b {
                self.by_pair.entry(pair(a, b)).or_default().push(whole);
                self.partners.entry(a).or_default().push((b, whole));
                self.partners.entry(b).or_default().push((a, whole));
                return;
            }
        }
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

    /// Push onto `wholes` every intersection that `sub` is now in because it
    /// has the new super class `sup`: those whose other conjuncts all pass
    /// `has`. `supers` are the super classes of `sub` and `count` how many
    /// there are.
    pub fn completed(
        &self,
        sup: ConceptId,
        has: impl Fn(ConceptId) -> bool,
        supers: impl Iterator<Item = ConceptId>,
        count: usize,
        wholes: &mut Vec<ConceptId>,
    ) {
        for conjunction in self.by_conjunct.get(&sup).map_or(&[][..], Vec::as_slice) {
            if conjunction.others.iter().all(|&c| has(c)) {
                wholes.push(conjunction.whole);
            }
        }
        let partners = self.partners.get(&sup).map_or(&[][..], Vec::as_slice);
        if partners.len() <= count {
            // Few intersections with `sup`: test the other conjunct of each.
            wholes.extend(
                partners
                    .iter()
                    .filter(|&&(other, _)| has(other))
                    .map(|&(_, whole)| whole),
            );
        } else {
            for s in supers {
                if let Some(found) = self.by_pair.get(&pair(sup, s)) {
                    wholes.extend(found);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::el::concept::Concepts;
    use crate::terms::{ClassId, Terms};

    /// Concepts `a`, `b`, `c`, `d`, `e` and the intersections `ab = a and b`, `abc = a and b and c`.
    fn setup() -> (Conjunctions, [ConceptId; 7]) {
        let mut terms = Terms::new();
        let mut concepts = Concepts::new(false);
        let ids = [0, 1, 2, 3, 4, 5, 6].map(|i| {
            let t = terms.class(ClassId(i));
            concepts.intern(t)
        });
        let [a, b, c, _, _, ab, abc] = ids;
        let mut conjunctions = Conjunctions::default();
        conjunctions.add(ab, &[a, b]);
        conjunctions.add(abc, &[a, b, c]);
        (conjunctions, ids)
    }

    /// The intersections completed by the new super class `sup` of a concept that has `have`, by
    /// each way of working it out (few supers and many, in the second the pair index decides).
    fn completed(c: &Conjunctions, sup: ConceptId, have: &[ConceptId]) -> Vec<ConceptId> {
        let mut by_partner = Vec::new();
        c.completed(
            sup,
            |x| have.contains(&x),
            have.iter().copied(),
            usize::MAX,
            &mut by_partner,
        );
        let mut by_super = Vec::new();
        c.completed(
            sup,
            |x| have.contains(&x),
            have.iter().copied(),
            0,
            &mut by_super,
        );
        by_partner.sort();
        by_super.sort();
        assert_eq!(by_partner, by_super);
        by_partner
    }

    #[test]
    fn an_intersection_is_complete_when_the_last_conjunct_arrives() {
        let (conjunctions, [a, b, c, d, _, ab, abc]) = setup();
        assert_eq!(completed(&conjunctions, a, &[a]), []);
        assert_eq!(completed(&conjunctions, b, &[a, b]), [ab]);
        assert_eq!(completed(&conjunctions, a, &[a, b]), [ab]);
        assert_eq!(completed(&conjunctions, c, &[a, b, c]), [abc]);
        assert_eq!(completed(&conjunctions, b, &[a, b, c]), [ab, abc]);
        assert_eq!(completed(&conjunctions, d, &[a, b, c, d]), []);
        assert_eq!(completed(&conjunctions, c, &[c]), []);
    }
}

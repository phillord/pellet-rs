//! Asserted individual axioms (Pellet `ABox`, assertions only; the tableau's
//! node and edge graph is DL-phase work).

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::terms::{IndividualId, RoleExpr, TermId};

/// One asserted individual axiom.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Assertion {
    /// `individual : class`.
    Class {
        individual: IndividualId,
        class: TermId,
    },
    /// `from role to`.
    Role {
        role: RoleExpr,
        from: IndividualId,
        to: IndividualId,
    },
    /// `from role value`: the individual has the literal as a value of the data property; `value`
    /// is the `DataValue` term of the literal.
    Data {
        role: RoleExpr,
        from: IndividualId,
        value: TermId,
    },
    /// A pair; `SameIndividual(a1..an)` is stored as `n - 1` adjacent pairs.
    Same(IndividualId, IndividualId),
    /// Pairwise different, at least two members.
    Different(Vec<IndividualId>),
}

/// How big an ABox is. What is prepared is kept when individuals and assertions are added, so
/// what is made from the ABox (a completed one, a model) records this to know it is stale.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct AboxStamp {
    pub individuals: usize,
    pub assertions: usize,
}

/// The asserted individual axioms, in load order.
#[derive(Clone, Debug, Default)]
pub struct Assertions {
    assertions: Vec<Assertion>,
    /// Whether some assertion is more than a class or a difference.
    linked: bool,
}

impl Assertions {
    pub fn add(&mut self, assertion: Assertion) {
        self.linked |= matches!(
            assertion,
            Assertion::Role { .. } | Assertion::Data { .. } | Assertion::Same(..)
        );
        self.assertions.push(assertion);
    }

    /// Whether a role, data or `SameIndividual` assertion ties individuals to each other or to
    /// values. Without one each individual is on its own (nominals and rules aside).
    pub fn links_individuals(&self) -> bool {
        self.linked
    }

    pub fn iter(&self) -> impl Iterator<Item = &Assertion> {
        self.assertions.iter()
    }

    pub fn len(&self) -> usize {
        self.assertions.len()
    }

    pub fn is_empty(&self) -> bool {
        self.assertions.is_empty()
    }
}

/// Which individuals are the same and which are different, from the asserted
/// `SameIndividual` and `DifferentIndividuals` axioms.
///
/// With no functionality, nominals or cardinality, as in EL, nothing else
/// can make individuals the same or different, so the asserted axioms are
/// all there is: sameness is their transitive closure, and two individuals
/// are different when asserted so, or when each is the same as one of an
/// asserted different pair.
#[derive(Clone, Debug)]
pub struct Identities {
    /// Representative of each individual's same-as set.
    representative: Vec<u32>,
    /// The members, in order, of each same-as set of more than one, by representative.
    sets: HashMap<u32, Vec<IndividualId>>,
    /// Pairs of representatives asserted different, smaller first.
    different: HashSet<(u32, u32)>,
}

impl Identities {
    pub fn new(assertions: &Assertions, individual_count: usize) -> Self {
        let mut representative: Vec<u32> = (0..individual_count as u32).collect();
        fn find(rep: &mut [u32], mut i: u32) -> u32 {
            while rep[i as usize] != i {
                rep[i as usize] = rep[rep[i as usize] as usize];
                i = rep[i as usize];
            }
            i
        }
        for a in assertions.iter() {
            if let Assertion::Same(x, y) = a {
                let (rx, ry) = (
                    find(&mut representative, x.0),
                    find(&mut representative, y.0),
                );
                representative[rx.max(ry) as usize] = rx.min(ry);
            }
        }
        for i in 0..individual_count as u32 {
            representative[i as usize] = find(&mut representative, i);
        }
        let mut sets: HashMap<u32, Vec<IndividualId>> = HashMap::default();
        for (i, &r) in representative.iter().enumerate() {
            if r != i as u32 {
                let set = sets.entry(r).or_insert_with(|| vec![IndividualId(r)]);
                set.push(IndividualId(i as u32));
            }
        }
        let mut different = HashSet::default();
        for a in assertions.iter() {
            if let Assertion::Different(members) = a {
                for (n, x) in members.iter().enumerate() {
                    for y in &members[n + 1..] {
                        let (rx, ry) = (representative[x.0 as usize], representative[y.0 as usize]);
                        different.insert((rx.min(ry), rx.max(ry)));
                    }
                }
            }
        }
        Identities {
            representative,
            sets,
            different,
        }
    }

    /// Is some individual asserted different from itself, directly or through
    /// being the same as another? Then there is no model.
    pub fn is_contradictory(&self) -> bool {
        self.different.iter().any(|&(a, b)| a == b)
    }

    /// The individuals the same as `i`, not including it.
    pub fn same_as(&self, i: IndividualId) -> Vec<IndividualId> {
        let r = self.representative[i.0 as usize];
        self.sets
            .get(&r)
            .into_iter()
            .flatten()
            .copied()
            .filter(|&j| j != i)
            .collect()
    }

    pub fn is_same_as(&self, a: IndividualId, b: IndividualId) -> bool {
        self.representative[a.0 as usize] == self.representative[b.0 as usize]
    }

    pub fn is_different_from(&self, a: IndividualId, b: IndividualId) -> bool {
        let (ra, rb) = (
            self.representative[a.0 as usize],
            self.representative[b.0 as usize],
        );
        self.different.contains(&(ra.min(rb), ra.max(rb)))
    }

    /// The individuals different from `i`.
    pub fn different_from(&self, i: IndividualId) -> Vec<IndividualId> {
        (0..self.representative.len() as u32)
            .map(IndividualId)
            .filter(|&j| self.is_different_from(i, j))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ids(xs: &[u32]) -> Vec<IndividualId> {
        xs.iter().map(|&x| IndividualId(x)).collect()
    }

    #[test]
    fn sameness_is_transitive_and_difference_follows_it() {
        let mut a = Assertions::default();
        a.add(Assertion::Same(IndividualId(0), IndividualId(1)));
        a.add(Assertion::Same(IndividualId(1), IndividualId(2)));
        a.add(Assertion::Different(ids(&[2, 3])));
        let id = Identities::new(&a, 5);
        assert_eq!(id.same_as(IndividualId(0)), ids(&[1, 2]));
        assert!(id.same_as(IndividualId(4)).is_empty());
        assert!(id.is_different_from(IndividualId(0), IndividualId(3)));
        assert!(!id.is_different_from(IndividualId(0), IndividualId(4)));
        assert_eq!(id.different_from(IndividualId(3)), ids(&[0, 1, 2]));
        assert!(!id.is_contradictory());
    }

    #[test]
    fn same_and_different_together_are_contradictory() {
        let mut a = Assertions::default();
        a.add(Assertion::Same(IndividualId(0), IndividualId(1)));
        a.add(Assertion::Different(ids(&[0, 1])));
        assert!(Identities::new(&a, 2).is_contradictory());
    }
}

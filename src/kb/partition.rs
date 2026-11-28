//! Partition tests (Pellet `ABox.isType(List, c)` and `KnowledgeBase.binaryInstanceRetrieval`):
//! one tableau run over the ABox answers a question about a whole set of individuals, so
//! retrieving the `k` answers out of `n` candidates takes about `k log n` runs and not `n`.
//!
//! A retrieval asks, of a set, "is the query true of some member in every model?" by asserting
//! the negation of the query for all of them at once: an inconsistent result means some member
//! (under the query) holds in every model, a consistent one that no member is entailed. The first
//! is not exact for a set (the members may hold in different models), so the search narrows
//! down to single candidates, which are tested exactly. The result is the one the test of each
//! candidate on its own gives, in the order of the candidates.
//!
//! The sets are only worth it where each test is a tableau run over the whole ABox
//! ([`KnowledgeBase::needs_abox_tableau`]); otherwise each test is a cheap satisfiability check
//! of one individual's classes and the candidates are tested one by one.

use super::KnowledgeBase;
use crate::reasoner::Unsupported;
use crate::terms::{IndividualId, RoleExpr, TermId};
use horned_owl::model::ForIRI;

type SetTest<'a, A, T> = dyn FnMut(&mut KnowledgeBase<A>, &[T]) -> Result<bool, Unsupported> + 'a;

/// Whether `hits` of `of` members make a region where testing sets costs more than it saves: a
/// set test pays only when a good part of the sets it tests have nothing to find.
fn is_dense(hits: usize, of: usize) -> bool {
    hits * 4 > of
}

/// The members of `candidates` that `any` accepts as a one-element set, in order. `any(kb, set)`
/// false means no member of `set` is accepted alone, and true that some member may be (it is
/// exact for a one-element set).
fn narrow<A: ForIRI, T: Copy>(
    kb: &mut KnowledgeBase<A>,
    candidates: &[T],
    any: &mut SetTest<'_, A, T>,
) -> Result<Vec<T>, Unsupported> {
    let mut found = Vec::new();
    if !candidates.is_empty() && any(kb, candidates)? {
        descend(kb, candidates, Some(true), any, &mut found)?;
    }
    Ok(found)
}

/// Add to `found` the members of `set` accepted alone. `known`: what `any` said of `set`, if it
/// was asked. `None` means the members are tested one by one, as in a dense region, where the
/// set tests would be a cost and no saving.
fn descend<A: ForIRI, T: Copy>(
    kb: &mut KnowledgeBase<A>,
    set: &[T],
    known: Option<bool>,
    any: &mut SetTest<'_, A, T>,
    found: &mut Vec<T>,
) -> Result<(), Unsupported> {
    kb.control().check()?;
    if let [one] = set {
        if known.unwrap_or(false) || any(kb, set)? {
            found.push(*one);
        }
        return Ok(());
    }
    if known.is_none() {
        for one in set {
            descend(kb, std::slice::from_ref(one), None, any, found)?;
        }
        return Ok(());
    }
    let (left, right) = set.split_at(set.len() / 2);
    let before = found.len();
    let in_left = any(kb, left)?;
    if in_left {
        descend(kb, left, Some(true), any, found)?;
    }
    if is_dense(found.len() - before, left.len()) {
        // Many members of the left half are accepted: the right is probably as dense.
        descend(kb, right, None, any, found)
    } else if !in_left && known == Some(true) {
        // As Pellet does, take the right half to hold when the whole set did and the left did
        // not, and test its halves.
        descend(kb, right, Some(false), any, found)
    } else if any(kb, right)? {
        descend(kb, right, Some(true), any, found)
    } else {
        Ok(())
    }
}

/// The members of `set` accepted by `all`, which is exact for every set: true when every member
/// is accepted. One run accepts a whole set, so a retrieval of mostly accepted members is
/// cheap. `dense`: test the members one by one.
fn collect_all<A: ForIRI, T: Copy>(
    kb: &mut KnowledgeBase<A>,
    set: &[T],
    dense: bool,
    all: &mut SetTest<'_, A, T>,
    found: &mut Vec<T>,
) -> Result<(), Unsupported> {
    kb.control().check()?;
    if set.is_empty() {
        return Ok(());
    }
    if dense && set.len() > 1 {
        for one in set {
            collect_all(kb, std::slice::from_ref(one), false, all, found)?;
        }
    } else if all(kb, set)? {
        found.extend_from_slice(set);
    } else if set.len() > 1 {
        let (left, right) = set.split_at(set.len() / 2);
        let before = found.len();
        collect_all(kb, left, false, all, found)?;
        // Many members of the left half are not accepted: the right is probably as dense.
        let rejected = left.len() - (found.len() - before);
        collect_all(kb, right, is_dense(rejected, left.len()), all, found)?;
    }
    Ok(())
}

impl<A: ForIRI> KnowledgeBase<A> {
    /// Whether a test of `class` is a tableau run over the ABox, so a partition test is worth it.
    pub(super) fn partition_pays(&mut self, class: TermId) -> bool {
        let not_class = self.terms.not(class);
        self.needs_abox_tableau(&[not_class])
    }

    /// Is some one of `individuals` an instance of `class` (Pellet `isType(List, c)`)? False
    /// when the ontology with `not(class)` asserted of all of them is consistent, so none is.
    /// True means some may be: only for a single individual does it say so for certain.
    fn any_instance_of(
        &mut self,
        individuals: &[IndividualId],
        class: TermId,
    ) -> Result<bool, Unsupported> {
        let not_class = self.terms.not(class);
        let asserted: Vec<_> = individuals.iter().map(|&i| (i, not_class)).collect();
        self.is_consistent_with(&asserted).map(|c| !c)
    }

    /// The members of `candidates` that are instances of `class`, in order (see the module).
    pub(super) fn partition_instances(
        &mut self,
        candidates: &[IndividualId],
        class: TermId,
    ) -> Result<Vec<IndividualId>, Unsupported> {
        // The model of the ABox settles what it can of a named class.
        let mut unknown = Vec::new();
        let mut instances = Vec::new();
        for &i in candidates {
            match self.known_instance_of(i, class)? {
                Some(true) => instances.push(i),
                Some(false) => {}
                None => unknown.push(i),
            }
        }
        let found = narrow(self, &unknown, &mut |kb, set| {
            kb.any_instance_of(set, class)
        })?;
        instances.extend(found);
        instances.sort_by_key(|i| i.0);
        Ok(instances)
    }

    /// The members of `candidates` that `a` is entailed to be the same as, in order. `a` is the
    /// same as some member in every model exactly when `a : not(oneOf(set))` is inconsistent.
    pub(super) fn partition_sames(
        &mut self,
        a: IndividualId,
        candidates: &[IndividualId],
    ) -> Result<Vec<IndividualId>, Unsupported> {
        narrow(self, candidates, &mut |kb, set| match set {
            [b] => kb.is_same_individual(a, *b),
            _ => {
                let one_of = kb.one_of(set);
                kb.any_instance_of(&[a], one_of)
            }
        })
    }

    /// The members of `candidates` that `a` is entailed to be different from, in order. `a` is
    /// different from every member of a set exactly when `a : oneOf(set)` is inconsistent.
    pub(super) fn partition_differents(
        &mut self,
        a: IndividualId,
        candidates: &[IndividualId],
    ) -> Result<Vec<IndividualId>, Unsupported> {
        let mut found = Vec::new();
        collect_all(
            self,
            candidates,
            false,
            &mut |kb, set| {
                let one_of = kb.one_of(set);
                kb.is_consistent_with(&[(a, one_of)]).map(|c| !c)
            },
            &mut found,
        )?;
        Ok(found)
    }

    /// The members of `candidates` that `from` has as a value of `role`, entailed, in order.
    /// `from` has a value in the set in every model exactly when `from : not(some(role,
    /// oneOf(set)))` is inconsistent.
    pub(super) fn partition_property_values(
        &mut self,
        role: RoleExpr,
        from: IndividualId,
        candidates: &[IndividualId],
    ) -> Result<Vec<IndividualId>, Unsupported> {
        narrow(self, candidates, &mut |kb, set| match set {
            [to] => kb.has_property_value(role, from, *to),
            _ => {
                let one_of = kb.one_of(set);
                let some = kb.terms.some(role, one_of);
                kb.any_instance_of(&[from], some)
            }
        })
    }

    /// The class of the individuals `set`: one of them.
    fn one_of(&mut self, set: &[IndividualId]) -> TermId {
        let nominals: Vec<_> = set.iter().map(|&i| self.terms.nominal(i)).collect();
        self.terms.or(nominals)
    }
}

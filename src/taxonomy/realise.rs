//! ABox realisation: the named classes each individual is an instance of (Pellet
//! `KnowledgeBase.realize`, `getTypes`).
//!
//! For one individual this is a top-down search of the class taxonomy. A node is tested (is
//! the individual an instance of its name?) once all its direct supers passed; a node that
//! fails prunes everything below it, since an instance of a class is an instance of every
//! class above it. Each test is an instance check of the knowledge base, so a tableau run over
//! the ABox (a satisfiability check of the individual's classes alone, when the ABox does not
//! tie the individuals together). Individuals asserted the same share one search. The named
//! classes asserted of an individual (told types) and everything above them are types without a
//! test (Pellet's `getObviousTypes`, which also reads the completed ABox; only the asserted
//! ones are used here). A class that no axiom mentions ([`super::Node::is_isolated`]) is not
//! tested: no individual is entailed to be in it.

use std::collections::{HashMap, HashSet, VecDeque};

use horned_owl::model::{ForIRI, Individual};

use super::{NodeId, Taxonomy};
use crate::el::classifier::Types;
use crate::kb::abox::{Assertion, Identities};
use crate::kb::KnowledgeBase;
use crate::reasoner::Unsupported;
use crate::terms::{IndividualId, TermId};

/// The types of every named individual of `kb`, which must be consistent, as terms with `Top`
/// among them. `taxonomy` is the classification of `kb`. `Err` if the run is stopped or the
/// tableau declines.
pub fn realise<A: ForIRI>(
    kb: &mut KnowledgeBase<A>,
    taxonomy: &Taxonomy<TermId>,
) -> Result<Types, Unsupported> {
    let identities = Identities::new(&kb.abox, kb.individual_count());
    let named: Vec<IndividualId> = kb
        .individuals()
        .filter(|(_, i)| matches!(i, Individual::Named(_)))
        .map(|(id, _)| id)
        .collect();
    let mut asserted: HashMap<IndividualId, Vec<TermId>> = HashMap::new();
    for a in kb.abox.iter() {
        if let Assertion::Class { individual, class } = a {
            asserted.entry(*individual).or_default().push(*class);
        }
    }
    let mut types = Types::new();
    for individual in named {
        let same = identities.same_as(individual);
        // Told-same individuals have the same types: reuse an earlier search.
        let found = match same.iter().find_map(|s| types.get(s)) {
            Some(found) => found.clone(),
            None => {
                let classes = same
                    .iter()
                    .chain([&individual])
                    .filter_map(|i| asserted.get(i))
                    .flatten();
                types_of(kb, taxonomy, individual, &told_types(taxonomy, classes))?
            }
        };
        types.insert(individual, found);
    }
    Ok(types)
}

/// The nodes of the named classes among `asserted` (the classes asserted of individuals asserted
/// the same), and of everything above them. An asserted class that is unsatisfiable is left out: the
/// ontology is consistent, so nothing can be asserted to be in it.
fn told_types<'a>(
    taxonomy: &Taxonomy<TermId>,
    asserted: impl Iterator<Item = &'a TermId>,
) -> HashSet<NodeId> {
    let mut told = HashSet::from([taxonomy.top()]);
    for class in asserted {
        if let Some(n) = taxonomy.node_of(class).filter(|&n| n != taxonomy.bottom()) {
            told.insert(n);
            told.extend(taxonomy.supers(class, false));
        }
    }
    told
}

/// The names of the classes `individual` is an instance of, given the nodes known to be types.
fn types_of<A: ForIRI>(
    kb: &mut KnowledgeBase<A>,
    taxonomy: &Taxonomy<TermId>,
    individual: IndividualId,
    told: &HashSet<NodeId>,
) -> Result<std::collections::BTreeSet<TermId>, Unsupported> {
    let bottom = taxonomy.bottom();
    let mut positive: HashSet<NodeId> = told.clone();
    let mut tested = told.clone();
    let mut frontier: VecDeque<NodeId> = positive
        .iter()
        .flat_map(|&n| taxonomy.node(n).subs().iter().copied())
        // No individual is entailed to be in a class that no axiom mentions.
        .filter(|&n| !taxonomy.node(n).is_isolated())
        .collect();
    while let Some(n) = frontier.pop_front() {
        let node = taxonomy.node(n);
        // Not yet decided above, or an unsatisfiable class: nothing to test.
        if n == bottom || tested.contains(&n) || !node.supers().iter().all(|s| positive.contains(s))
        {
            continue;
        }
        tested.insert(n);
        kb.control().check()?;
        if kb.is_instance_of(individual, *node.name())? {
            positive.insert(n);
            frontier.extend(node.subs().iter().copied());
        }
    }
    Ok(positive
        .into_iter()
        .flat_map(|n| taxonomy.node(n).equivalents().iter().copied())
        .collect())
}

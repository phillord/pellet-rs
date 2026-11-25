//! `NominalRule`: a node with the concept `{o}` is the individual `o`, so merge it into the node
//! of `o` (Pellet `NominalRule`), or clash if the two are different.
//!
//! The merge is not a choice, so there is no branch (Pellet's `IndividualBranch` is only the
//! base of its guess branch). The node of an individual that no assertion mentions is made when
//! the first `{o}` asks for it ([`Completion::individual_node`]).

use crate::tableau::clash::Clash;
use crate::tableau::completion::strategy::Completion;
use crate::tableau::graph::NodeId;
use crate::tableau::label::Bucket;
use crate::terms::{Term, TermId};

pub fn apply(c: &mut Completion<'_>, x: NodeId) {
    super::apply_new(
        c,
        x,
        Bucket::Nom,
        |c| c.is_closed() || c.graph().node(x).is_merged() || c.graph().node(x).is_pruned(),
        |c, concept| apply_one(c, x, concept),
    );
}

fn apply_one(c: &mut Completion<'_>, x: NodeId, nominal: TermId) {
    let Term::Nominal(individual) = *c.terms().get(nominal) else {
        return;
    };
    let mut ds = c.graph().node(x).dependency(nominal);
    let mut z = c.individual_node(individual, nominal);
    // The individual may have been merged into another node since: that one stands for it.
    if c.graph().node(z).is_merged() {
        ds = ds.union(&c.graph().merge_dependency(z, true));
        z = c.graph().same(z);
    }
    if c.graph().is_same(x, z) {
        return;
    }
    if let Some(difference) = c.graph().node(x).difference_dependency(z) {
        let clash = Clash::nominal(x, ds.union(difference), z);
        c.graph_mut().set_clash(clash);
        return;
    }
    c.merge_to(x, z, ds);
}

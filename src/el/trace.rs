//! Which axioms each fact of an EL saturation came from (the glass box for EL, TASK-238).
//!
//! A traced run records, for each super class pair `sub SubClassOf sup` and each edge
//! `pred -p-> succ` at the moment it is first derived, the set of ontology axioms of that
//! derivation: the union of the sets of its premises, and the axiom itself for an asserted one.
//! Because a premise exists before the fact it gives, the sets are finite and the set of a
//! fact is a sufficient set (not a minimal one: the first derivation found, and role axioms
//! are named coarsely, see [`Tracer::role_axioms`]).
//!
//! An untraced run holds no [`Tracer`], so it pays one `Option` test per new fact.

use rustc_hash::FxHashMap as HashMap;

use super::concept::ConceptId;
use crate::tableau::depset::DepSet;
use crate::terms::RoleExpr;

/// An edge `pred -p-> succ`.
pub type Edge = (ConceptId, RoleExpr, ConceptId);

/// What a traced saturation knows: the axioms behind each fact. Absent facts hold by
/// structure alone (`C SubClassOf C`, an intersection and its conjuncts) and have the empty set.
#[derive(Debug)]
pub struct Tracer {
    /// The set naming each TBox axiom (by position), supplied by the caller.
    axiom_why: Vec<DepSet>,
    /// The set of the axiom being loaded.
    pub(super) current: DepSet,
    /// Every role axiom of the ontology. The role closure (domains, ranges, chains,
    /// transitivity, reflexivity) is not traced fact by fact: a derivation that uses it names
    /// them all. The sub-role steps are exact (`RoleBox::why_sub`). The caller shrinks the result.
    role_axioms: DepSet,
    pairs: HashMap<(ConceptId, ConceptId), DepSet>,
    edges: HashMap<Edge, DepSet>,
}

impl Tracer {
    /// A tracer for a TBox whose axiom `i` is named by `axiom_why[i]`, and whose role axioms
    /// are named by `role_axioms`.
    pub fn new(axiom_why: Vec<DepSet>, role_axioms: DepSet) -> Self {
        Tracer {
            axiom_why,
            current: DepSet::empty(),
            role_axioms,
            pairs: HashMap::default(),
            edges: HashMap::default(),
        }
    }

    /// Say that the TBox axiom at `index` is the one being loaded.
    pub(super) fn load_axiom(&mut self, index: usize) {
        self.current = self
            .axiom_why
            .get(index)
            .cloned()
            .unwrap_or_else(|| DepSet::axiom(DepSet::UNTRACED));
    }

    /// The set of the axiom being loaded.
    pub(super) fn asserted(&self) -> DepSet {
        self.current.clone()
    }

    /// The set naming every role axiom.
    pub(super) fn role_axioms(&self) -> DepSet {
        self.role_axioms.clone()
    }

    /// The axioms behind `sub SubClassOf sup`.
    pub fn pair(&self, sub: ConceptId, sup: ConceptId) -> DepSet {
        self.pairs.get(&(sub, sup)).cloned().unwrap_or_default()
    }

    /// The axioms behind the edge.
    pub fn edge(&self, (pred, p, succ): Edge) -> DepSet {
        self.edges
            .get(&(pred, p, succ))
            .cloned()
            .unwrap_or_default()
    }

    pub(super) fn set_pair(&mut self, sub: ConceptId, sup: ConceptId, why: DepSet) {
        self.pairs.entry((sub, sup)).or_insert(why);
    }

    pub(super) fn set_edge(&mut self, edge: Edge, why: DepSet) {
        self.edges.entry(edge).or_insert(why);
    }
}

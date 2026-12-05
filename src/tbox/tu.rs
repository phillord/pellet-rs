//! The unfoldable part of the TBox (Pellet `TuBox` and `TermDefinition`).
//!
//! A definition `A subClassOf D` or `A equivalentTo D` whose name `A` has no cyclic
//! dependency on itself can be applied lazily: when `A` (or, for an equivalence, `not A`)
//! appears in a node label, the tableau adds the unfolded body. A definition that would
//! make `A` depend on itself is refused, and the caller keeps it as a general axiom.
//!
//! Names are `Class` terms or `Top` (Pellet treats `owl:Thing` as a primitive name, which
//! is how `Top subClassOf all(r, C)` reaches range absorption). Bodies are stored and
//! unfolded in negation normal form ([`Terms::nnf`]), where Pellet uses its own
//! `normalize` (`some` as `not all not`, `or` as `not and not`).

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::tg::DomainRoles;
use crate::tableau::depset::DepSet;
use crate::terms::{RoleExpr, Term, TermId, Terms};

/// Which kind of definition an axiom is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefKind {
    SubClassOf,
    Equivalent,
}

/// One definition: the body, and the ontology axioms it comes from (empty unless tracing, see
/// [`Options::tracing`](crate::Options::tracing)).
#[derive(Clone, Debug)]
struct Def {
    body: TermId,
    why: DepSet,
}

/// All the definitions of one name (Pellet `TermDefinition`).
#[derive(Debug, Default)]
struct TermDefinition {
    sub: Vec<Def>,
    eq: Vec<Def>,
    /// Every name mentioned in any body, under restrictions too.
    dependencies: HashSet<TermId>,
}

impl TermDefinition {
    /// A new definition of kind `kind` is acceptable only while the name is primitive, or
    /// (for a subclass axiom) has only subclass definitions: an equivalence must be the only
    /// definition.
    fn accepts(&self, kind: DefKind) -> bool {
        self.eq.is_empty() && (self.sub.is_empty() || kind == DefKind::SubClassOf)
    }

    fn add(&mut self, kind: DefKind, body: TermId, why: DepSet) -> bool {
        let list = match kind {
            DefKind::SubClassOf => &mut self.sub,
            DefKind::Equivalent => &mut self.eq,
        };
        if list.iter().any(|d| d.body == body) {
            return false;
        }
        list.push(Def { body, why });
        true
    }
}

/// A range absorbed from `Top subClassOf all(r, C)`; the caller hands it to the role box.
pub type Range = (RoleExpr, TermId);

/// Unfoldable definitions and their normalised unfolding map (Pellet `TuBox`).
#[derive(Debug, Default)]
pub struct TuBox {
    defs: HashMap<TermId, TermDefinition>,
    /// Names whose definitions changed since the last [`TuBox::normalize`].
    dirty: HashSet<TermId>,
    unfolding: HashMap<TermId, Vec<TermId>>,
    /// Whether to keep the axioms behind each unfolded term, in `unfolding_why`.
    pub(super) traced: bool,
    /// For a tracing box, the axioms behind each term of `unfolding`, in the same order.
    unfolding_why: HashMap<TermId, Vec<DepSet>>,
}

impl TuBox {
    /// Number of names with a definition.
    pub fn len(&self) -> usize {
        self.defs.len()
    }

    pub fn is_empty(&self) -> bool {
        self.defs.is_empty()
    }

    pub fn contains(&self, name: TermId) -> bool {
        self.defs.contains_key(&name)
    }

    /// True if `name` has no equivalence definition (Pellet `TermDefinition.isPrimitive`).
    pub fn is_primitive(&self, name: TermId) -> bool {
        self.defs.get(&name).is_none_or(|d| d.eq.is_empty())
    }

    /// The first equivalence definition of `name`, if it has one, and the axioms it comes from.
    pub fn equivalent_body(&self, name: TermId) -> Option<(TermId, &DepSet)> {
        let d = self.defs.get(&name)?.eq.first()?;
        Some((d.body, &d.why))
    }

    /// Add the definition without any check (Pellet `addDef`; the absorption steps use this
    /// for definitions they know are safe). False if it was already present.
    pub fn add_def(
        &mut self,
        terms: &Terms,
        kind: DefKind,
        name: TermId,
        body: TermId,
        why: DepSet,
    ) -> bool {
        let td = self.defs.entry(name).or_default();
        let added = td.add(kind, body, why);
        if added {
            collect_names(terms, body, &mut td.dependencies);
            self.dirty.insert(name);
        }
        added
    }

    /// Add the definition if `name` is a primitive name that can take it and `name` does not
    /// end up depending on itself (Pellet `addIfUnfoldable`). Otherwise leave the TBox
    /// unchanged and return false.
    pub fn add_if_unfoldable(
        &mut self,
        terms: &Terms,
        kind: DefKind,
        name: TermId,
        body: TermId,
        why: DepSet,
    ) -> bool {
        if !is_name(terms, name) {
            return false;
        }
        if let Some(td) = self.defs.get(&name) {
            if !td.accepts(kind) {
                return false;
            }
        }
        let mut dependencies = HashSet::default();
        collect_names(terms, body, &mut dependencies);
        // Fast check: nothing new, and the existing dependencies passed the check already.
        let known = self.defs.get(&name).map(|d| &d.dependencies);
        if !known.is_some_and(|k| dependencies.is_subset(k)) {
            let mut seen = HashSet::default();
            if dependencies
                .iter()
                .any(|&d| self.reaches(d, name, &mut seen))
            {
                return false;
            }
        }
        self.add_def(terms, kind, name, body, why)
    }

    /// True if `target` is reachable from `start` through definition dependencies
    /// (Pellet `findTarget`). `seen` is shared between calls for the same target.
    fn reaches(&self, start: TermId, target: TermId, seen: &mut HashSet<TermId>) -> bool {
        let mut stack = vec![start];
        while let Some(current) = stack.pop() {
            if !seen.insert(current) {
                continue;
            }
            if current == target {
                return true;
            }
            if let Some(td) = self.defs.get(&current) {
                if td.dependencies.contains(&target) {
                    return true;
                }
                stack.extend(td.dependencies.iter().copied());
            }
        }
        false
    }

    /// The terms to add to a node containing `c`, after [`TuBox::normalize`].
    pub fn unfold(&self, c: TermId) -> &[TermId] {
        self.unfolding.get(&c).map_or(&[], Vec::as_slice)
    }

    /// Every name or negated name with something to unfold to, in no particular order.
    pub fn unfoldings(&self) -> impl Iterator<Item = (TermId, &[TermId])> {
        self.unfolding.iter().map(|(&t, v)| (t, v.as_slice()))
    }

    /// [`TuBox::unfold`] with the axioms behind each term; empty sets unless tracing.
    pub fn unfold_why(&self, c: TermId) -> impl Iterator<Item = (TermId, DepSet)> + '_ {
        let why = self.unfolding_why.get(&c).map_or(&[][..], Vec::as_slice);
        self.unfold(c)
            .iter()
            .enumerate()
            .map(|(i, &t)| (t, why.get(i).cloned().unwrap_or_default()))
    }

    /// Rebuild the unfolding map for the names changed since the last call (Pellet
    /// `normalize`). For `C equivalentTo D`, `C` unfolds to `D` and `not C` to `not D`; for
    /// `C subClassOf D`, `C` unfolds to `D`. Then `Top subClassOf all(r, C)` is absorbed into
    /// ranges: the returned list holds those ranges, and they are removed from the unfolding
    /// of `Top`. A range is applied to the edges the tableau builds, so a restriction over a
    /// role that `range_roles` refuses (one with edges a chain implies) stays where it is;
    /// without `range_roles` every restriction is absorbed.
    ///
    /// Pellet (`absorbRanges`) leaves an absorbed `all` in the unfolding of `Top` unless
    /// nothing else is there; where the range covers it that is redundant, so it is dropped.
    pub fn normalize(&mut self, terms: &mut Terms, range_roles: DomainRoles) -> Ranges {
        let mut dirty: Vec<TermId> = self.dirty.drain().collect();
        // Hash-set order would decide which terms get which ids, and so the operand order; use load order.
        dirty.sort_unstable();
        for name in dirty {
            let td = &self.defs[&name];
            let not_name = terms.not(name);
            let (sub, eq) = (td.sub.clone(), td.eq.clone());
            let mut unfold = Vec::new();
            let mut why = Vec::new();
            if eq.is_empty() {
                self.unfolding.remove(&not_name);
                self.unfolding_why.remove(&not_name);
            } else {
                let (mut unfold_not, mut why_not) = (Vec::new(), Vec::new());
                for Def { body, why: w } in eq {
                    let positive = terms.nnf(body);
                    unfold.push(positive);
                    let negated = terms.not(positive);
                    unfold_not.push(terms.nnf(negated));
                    why.push(w.clone());
                    why_not.push(w);
                }
                self.unfolding.insert(not_name, unfold_not);
                self.set_why(not_name, why_not);
            }
            for Def { body, why: w } in sub {
                unfold.push(terms.nnf(body));
                why.push(w);
            }
            if unfold.is_empty() {
                self.unfolding.remove(&name);
                self.unfolding_why.remove(&name);
            } else {
                self.unfolding.insert(name, unfold);
                self.set_why(name, why);
            }
        }
        self.absorb_ranges(terms, range_roles)
    }

    fn set_why(&mut self, name: TermId, why: Vec<DepSet>) {
        if self.traced {
            self.unfolding_why.insert(name, why);
        }
    }

    fn absorb_ranges(&mut self, terms: &mut Terms, range_roles: DomainRoles) -> Ranges {
        let top = terms.top();
        let mut absorbed = Ranges::default();
        let absorbable = |r| range_roles.is_none_or(|allowed| allowed(r));
        let Some(unfold_top) = self.unfolding.remove(&top) else {
            return absorbed;
        };
        let why_top = self.unfolding_why.remove(&top).unwrap_or_default();
        let (mut kept, mut kept_why) = (Vec::new(), Vec::new());
        for (i, term) in unfold_top.into_iter().enumerate() {
            let why = why_top.get(i).cloned().unwrap_or_default();
            match terms.get(term).clone() {
                Term::All(r, c) if absorbable(r) => absorbed.push((r, c), why),
                Term::And(operands) => {
                    let mut rest = Vec::new();
                    for &op in operands.iter() {
                        match *terms.get(op) {
                            Term::All(r, c) if absorbable(r) => absorbed.push((r, c), why.clone()),
                            _ => rest.push(op),
                        }
                    }
                    if !rest.is_empty() {
                        kept.push(terms.and(rest));
                        kept_why.push(why);
                    }
                }
                _ => {
                    kept.push(term);
                    kept_why.push(why);
                }
            }
        }
        if !kept.is_empty() {
            self.unfolding.insert(top, kept);
            self.set_why(top, kept_why);
        }
        absorbed
    }
}

/// The ranges [`TuBox::normalize`] took out of the unfolding of `Top`, and the axioms each comes
/// from (empty unless tracing).
#[derive(Debug, Default)]
pub struct Ranges {
    pub ranges: Vec<Range>,
    pub why: Vec<DepSet>,
}

impl Ranges {
    fn push(&mut self, range: Range, why: DepSet) {
        self.ranges.push(range);
        self.why.push(why);
    }
}

/// Names Pellet counts as primitive (arity 0 terms): classes and `Top`.
pub(super) fn is_name(terms: &Terms, t: TermId) -> bool {
    matches!(terms.get(t), Term::Class(_) | Term::Top)
}

/// Add every name in `t` to `out`, under restrictions too (Pellet `findPrimitives`).
/// `Bottom` is `not(Top)` in Pellet, so it contributes `Top`. Nominals, `Self` and data ranges have none (a datatype has no definition to unfold).
fn collect_names(terms: &Terms, t: TermId, out: &mut HashSet<TermId>) {
    match terms.get(t) {
        Term::Top | Term::Class(_) => {
            out.insert(t);
        }
        Term::Bottom => {
            out.insert(terms.top());
        }
        Term::Nominal(_)
        | Term::SelfRestriction(_)
        | Term::Datatype(_)
        | Term::DataValue(_)
        | Term::RestrictedDatatype(..) => {}
        Term::NeighbourIn(..) => unreachable!("only in labels"),
        Term::Not(c)
        | Term::Some(_, c)
        | Term::All(_, c)
        | Term::AllChain(_, c)
        | Term::Min(_, _, c)
        | Term::Max(_, _, c) => collect_names(terms, *c, out),
        Term::And(ops) | Term::Or(ops) => ops.iter().for_each(|&o| collect_names(terms, o, out)),
    }
}

//! The general part of the TBox and GCI absorption (Pellet `TgBox`).
//!
//! An axiom the [`TuBox`](super::tu::TuBox) cannot take as a definition is kept here as a
//! general concept inclusion. [`TgBox::absorb`] then rewrites each one as the set of concepts
//! that cannot all hold together (`C subClassOf D` is `{C, not D}`) and tries, in Pellet's
//! order, to move it into the `Tu` as a definition of one of the names in the set, or into a
//! role domain. What cannot be absorbed is left as a disjunction `not(c1) or ... or not(cn)`,
//! the universal concept `UC`, which every node must satisfy ([`TgBox::internalize`]).
//!
//! Steps ported from `TgBox.absorbTerm`: II (a name becomes a primitive definition), III
//! (a defined name is replaced by its body), V (conjunctions are split), VI (disjunctions
//! are split, one absorption per disjunct), role (domain absorption) and VII (leftover).
//! Nominal and has-value absorption (`absorbNominal`, tried first) put the rest of the set on
//! the individuals instead: `{a} subClassOf C` gives `a` the type `C`, and
//! `some(r, {a}) subClassOf C` gives `a` the type `all(r-, C)`. Not ported: rule absorption,
//! which is off by default in Pellet.
//!
//! Pellet keeps the set in a hash set, so which name step II picks is arbitrary there. Here
//! the set keeps insertion order, so the first name wins; the outcomes are equivalent but the
//! dumps can differ in which definition holds a conjunct.

use super::tu::{is_name, DefKind, TuBox};
use crate::tableau::depset::DepSet;
use crate::terms::{IndividualId, RoleExpr, Term, TermId, Terms};

/// A role domain absorbed from a general axiom; the caller hands it to the role box.
pub type Domain = (RoleExpr, TermId);

/// A class absorbed onto an individual from a general axiom with a nominal or a value
/// restriction on the left; the caller adds it to the ABox.
pub type Typing = (IndividualId, TermId);

/// What [`TgBox::absorb`] moved out of the general axioms besides definitions.
#[derive(Debug, Default)]
pub struct Absorption {
    pub domains: Vec<Domain>,
    /// The axioms behind each domain, typing and derived axiom (empty unless tracing).
    pub domain_why: Vec<DepSet>,
    pub individuals: Vec<Typing>,
    pub individual_why: Vec<DepSet>,
    /// The subclass axioms absorption made, `sub subClassOf sup`: a name's definition from
    /// step II, or the general axiom kept by step VII. Pellet adds them to the TBox's axioms
    /// (`addAxiomExplanation`), so the classifier's told information sees them.
    pub derived: Vec<(TermId, TermId)>,
}

/// Says whether a role may take an absorbed domain or range (it must have no complex sub-role).
pub type DomainRoles<'a> = Option<&'a dyn Fn(RoleExpr) -> bool>;

#[derive(Clone, Debug, PartialEq, Eq)]
enum General {
    Sub(TermId, TermId, DepSet),
    Equivalent(TermId, TermId, DepSet),
}

#[derive(Debug, Default)]
pub struct TgBox {
    axioms: Vec<General>,
    /// `not(C) or D` for each general axiom, built by [`TgBox::internalize`].
    uc: Vec<TermId>,
    /// The axioms behind each term of `uc` (empty sets unless tracing).
    uc_why: Vec<DepSet>,
}

impl TgBox {
    /// Add `sub subClassOf sup`, which comes from the ontology axioms `why`.
    pub fn add_sub(&mut self, sub: TermId, sup: TermId, why: DepSet) {
        self.axioms.push(General::Sub(sub, sup, why));
    }

    pub fn add_equivalent(&mut self, c1: TermId, c2: TermId, why: DepSet) {
        self.axioms.push(General::Equivalent(c1, c2, why));
    }

    /// Number of general axioms held (before or after absorption).
    pub fn len(&self) -> usize {
        self.axioms.len()
    }

    pub fn is_empty(&self) -> bool {
        self.axioms.is_empty()
    }

    /// The universal concept: one disjunction per leftover general axiom, after
    /// [`TgBox::internalize`].
    pub fn uc(&self) -> &[TermId] {
        &self.uc
    }

    /// The axioms behind each term of [`TgBox::uc`].
    pub fn uc_why(&self) -> &[DepSet] {
        &self.uc_why
    }

    /// Build `UC` (Pellet `internalize`): `not(C) or D` in negation normal form for each
    /// subclass axiom, and both directions for an equivalence.
    pub fn internalize(&mut self, terms: &mut Terms) {
        let mut uc = Vec::with_capacity(self.axioms.len());
        let mut uc_why = Vec::with_capacity(self.axioms.len());
        for axiom in &self.axioms {
            match axiom {
                General::Sub(c1, c2, why) => {
                    uc.push(gci_term(terms, *c1, *c2));
                    uc_why.push(why.clone());
                }
                General::Equivalent(c1, c2, why) => {
                    uc.push(gci_term(terms, *c1, *c2));
                    uc.push(gci_term(terms, *c2, *c1));
                    uc_why.extend([why.clone(), why.clone()]);
                }
            }
        }
        self.uc = uc;
        self.uc_why = uc_why;
    }

    /// Absorb the general axioms into `tu`, into the individuals they name and, where
    /// `domain_roles` allows, into role domains; the last two are returned. The axioms that
    /// could not be absorbed stay here.
    pub fn absorb(
        &mut self,
        terms: &mut Terms,
        tu: &mut TuBox,
        domain_roles: DomainRoles,
    ) -> Absorption {
        let mut absorber = Absorber {
            terms,
            tu,
            domain_roles,
            absorbed: Absorption::default(),
            left: Vec::new(),
        };
        for axiom in std::mem::take(&mut self.axioms) {
            match axiom {
                General::Sub(c1, c2, why) => absorber.absorb_sub(c1, c2, why),
                General::Equivalent(c1, c2, why) => {
                    absorber.absorb_sub(c1, c2, why.clone());
                    absorber.absorb_sub(c2, c1, why);
                }
            }
        }
        self.axioms = absorber.left;
        absorber.absorbed
    }
}

/// `not(sub) or sup` in negation normal form.
fn gci_term(terms: &mut Terms, sub: TermId, sup: TermId) -> TermId {
    let not_sub = terms.not(sub);
    let gci = terms.or([not_sub, sup]);
    terms.nnf(gci)
}

/// Concepts that cannot all hold: insertion ordered, no repeats.
type Set = Vec<TermId>;

fn insert(set: &mut Set, t: TermId) {
    if !set.contains(&t) {
        set.push(t);
    }
}

struct Absorber<'a> {
    terms: &'a mut Terms,
    tu: &'a mut TuBox,
    domain_roles: DomainRoles<'a>,
    absorbed: Absorption,
    left: Vec<General>,
}

impl Absorber<'_> {
    fn absorb_sub(&mut self, sub: TermId, sup: TermId, why: DepSet) {
        let not_sup = self.terms.not(sup);
        let mut set = Set::new();
        insert(&mut set, self.terms.nnf(sub));
        insert(&mut set, self.terms.nnf(not_sup));
        self.absorb_term(set, why);
    }

    /// `not(and(set))` in negation normal form.
    fn none_of(&mut self, set: &[TermId]) -> TermId {
        let all = self.terms.and(set.iter().copied());
        let not_all = self.terms.not(all);
        self.terms.nnf(not_all)
    }

    /// Absorb the set of concepts that cannot hold together, which follows from the axioms
    /// `why` (and from the definitions step III uses, which it adds).
    fn absorb_term(&mut self, mut set: Set, mut why: DepSet) {
        loop {
            if self.absorb_nominal(&mut set, &why) || self.absorb_named(&mut set, &why) {
                return;
            }
            if self.expand_defined(&mut set, &mut why) || self.split_and(&mut set) {
                continue;
            }
            if self.split_or(&set, &why) || self.absorb_domain(&mut set, &why) {
                return;
            }
            self.keep_general(&set, why);
            return;
        }
    }

    /// Nominal and has-value absorption (Pellet `absorbNominal`): a nominal, a `oneOf`, or
    /// `some(r, {a})` in the set means the rest cannot hold at those individuals: each gets
    /// `not(and(rest))`, or for a value restriction `all(r-, not(and(rest)))` at `a`.
    fn absorb_nominal(&mut self, set: &mut Set, why: &DepSet) -> bool {
        for i in 0..set.len() {
            let (individuals, inverse_of) = match self.terms.get(set[i]) {
                Term::Nominal(a) => (vec![*a], None),
                Term::Or(ops) => {
                    let named: Option<Vec<_>> = ops
                        .iter()
                        .map(|&o| match self.terms.get(o) {
                            Term::Nominal(a) => Some(*a),
                            _ => None,
                        })
                        .collect();
                    match named {
                        Some(named) => (named, None),
                        None => continue,
                    }
                }
                Term::Some(r, f) => match self.terms.get(*f) {
                    Term::Nominal(a) => (vec![*a], Some(r.inverse())),
                    _ => continue,
                },
                _ => continue,
            };
            set.remove(i);
            let rest = self.none_of(set);
            let class = match inverse_of {
                Some(inverse) => self.terms.all(inverse, rest),
                None => rest,
            };
            for a in individuals {
                self.absorbed.individuals.push((a, class));
                self.absorbed.individual_why.push(why.clone());
            }
            return true;
        }
        false
    }

    /// Step II: a name that has no equivalence definition gets `name subClassOf
    /// not(rest)` as a definition (without the cycle check). A name not yet defined is
    /// taken only if something else is in the set.
    fn absorb_named(&mut self, set: &mut Set, why: &DepSet) -> bool {
        let found = set.iter().position(|&t| {
            is_name(self.terms, t)
                && (self.tu.contains(t) || set.len() > 1)
                && self.tu.is_primitive(t)
        });
        let Some(i) = found else { return false };
        let name = set.remove(i);
        let body = self.none_of(set);
        self.tu
            .add_def(self.terms, DefKind::SubClassOf, name, body, why.clone());
        self.absorbed.derived.push((name, body));
        true
    }

    /// Step III: replace a name (or negated class) that has an equivalence definition by
    /// the definition (or its negation).
    fn expand_defined(&mut self, set: &mut Set, why: &mut DepSet) -> bool {
        for i in 0..set.len() {
            let t = set[i];
            let (name, negated) = match *self.terms.get(t) {
                Term::Not(n) if self.terms.is_class(n) => (n, true),
                _ => (t, false),
            };
            if !is_name(self.terms, name) || name == self.terms.top() {
                continue;
            }
            let Some((body, body_why)) = self.tu.equivalent_body(name) else {
                continue;
            };
            *why = why.union(body_why);
            set.remove(i);
            let replacement = if negated {
                let not_body = self.terms.not(body);
                self.terms.nnf(not_body)
            } else {
                body
            };
            insert(set, replacement);
            return true;
        }
        false
    }

    /// Step V: replace a conjunction by its conjuncts.
    fn split_and(&mut self, set: &mut Set) -> bool {
        for i in 0..set.len() {
            let t = self.terms.nnf(set[i]);
            if let Term::And(operands) = self.terms.get(t).clone() {
                set.remove(i);
                operands.iter().for_each(|&o| insert(set, o));
                return true;
            }
        }
        false
    }

    /// Step VI: absorb once per disjunct of a disjunction.
    fn split_or(&mut self, set: &Set, why: &DepSet) -> bool {
        for (i, &t) in set.iter().enumerate() {
            let t = self.terms.nnf(t);
            if let Term::Or(operands) = self.terms.get(t).clone() {
                let mut rest = set.clone();
                rest.remove(i);
                for &disjunct in operands.iter() {
                    let mut branch = rest.clone();
                    insert(&mut branch, disjunct);
                    self.absorb_term(branch, why.clone());
                }
                return true;
            }
        }
        false
    }

    /// Role absorption: `some(r, C)` (or `min(1, r, Top)`) in the set means that the
    /// subject has an `r` edge, so the rest holds as a domain of `r`. Like Pellet, a `some`
    /// stays in the set it negates; only `min(1, r, Top)` is dropped.
    fn absorb_domain(&mut self, set: &mut Set, why: &DepSet) -> bool {
        let Some(domain_roles) = self.domain_roles else {
            return false;
        };
        for i in 0..set.len() {
            match *self.terms.get(set[i]) {
                Term::Some(r, _) if domain_roles(r) => {
                    let domain = self.none_of(set);
                    self.absorbed.domains.push((r, domain));
                    self.absorbed.domain_why.push(why.clone());
                    return true;
                }
                Term::Min(1, r, filler) if filler == self.terms.top() && domain_roles(r) => {
                    set.remove(i);
                    let domain = self.none_of(set);
                    self.absorbed.domains.push((r, domain));
                    self.absorbed.domain_why.push(why.clone());
                    return true;
                }
                _ => {}
            }
        }
        false
    }

    /// Step VII: nothing absorbs, so keep `first subClassOf not(rest)`.
    fn keep_general(&mut self, set: &[TermId], why: DepSet) {
        let sub = self.terms.nnf(set[0]);
        let sup = if set.len() == 1 {
            self.terms.not(sub)
        } else {
            self.none_of(&set[1..])
        };
        let sup = self.terms.nnf(sup);
        self.absorbed.derived.push((sub, sup));
        self.left.push(General::Sub(sub, sup, why));
    }
}

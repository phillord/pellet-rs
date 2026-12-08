//! What unfolding puts where, as far as the shortcuts of CD classification care (TASK-344,
//! TASK-347): the walk over a term's parts that they share, and [`Closures`].
//!
//! CD classification leaves out two searches. Classes are placed in an order, and what has been
//! placed is classified completely before the next class goes in.
//!
//! # No bottom search for a primitive class `P`
//!
//! This loses nothing if no class placed before `P` is below it. `P` has no equivalence
//! definition, so a model of the class `A` can be read off a completion graph, with `P` holding
//! where a label has it: `A` is below `P` only if every graph for `A` has `P` at the root. A label
//! gets a name only out of the definitions of its names and negated names, the domains and ranges
//! of roles, and, if an edge can lead back to where it starts ([`edges_lead_back`]), what is under
//! the restrictions of those. The definition order puts `P` before `A` where `A`'s definitions
//! lead to `P`; where a domain, a range or the definition of a negated name does
//! ([`Closures::reached`]), `P` gets the search.
//!
//! # No top search for a completely defined class `C`
//!
//! `C` goes under its told subsumers. That loses nothing if every name above `C` that is already
//! placed is above one of them. Those names are primitive: the search is only skipped in the first
//! phase, and every class that phase places is. [`Closures::parts_are_independent`] accepts two
//! cases.
//!
//! *`C` is no more than one name.* Its definitions are names, nothing reads `C` (it is under no
//! complement and in no maximum, so making it hold of more elements keeps a model a model), and
//! all the names but one, `N`, are free the same way and have no definition. Take a model with an
//! element in `N` and not in `E`, and add it to `C` and the free names: it is still a model. So
//! `C` is below `E` only if `N` is, or `E` is one of the names.
//!
//! *Nothing is chosen at the root, and nothing comes back to it.* The root of a graph for `C` has
//! no disjunction and no negated defined name, and either no edge can lead back, or the root has
//! no neighbour and no universal restriction applies to its self loops. Then the root's label is
//! the same in every graph, and is the union of what each of `C`'s names gives alone, so a name
//! in it is above one of them.
//!
//! Anything else gets a top search. Pellet's `computeConceptFlags` skips it for more.
//!
//! [`edges_lead_back`]: super::definition::edges_lead_back

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::kb::rbox::RoleBox;
use crate::tbox::unfolder::Unfolder;
use crate::terms::{RoleExpr, Term, TermId, Terms};

/// Where in a term (in negation normal form) a part of it is.
#[derive(Clone, Copy, Default)]
struct Place {
    /// Under a restriction: not on the node that has the term.
    filler: bool,
    /// Under a union.
    disjunct: bool,
    /// Under a complement.
    negated: bool,
    /// Under a maximum cardinality, whose choose rule puts the filler or its complement on a
    /// neighbour.
    maximum: bool,
}

/// `visit` `term` and every part of it.
fn parts(terms: &Terms, term: TermId, place: Place, visit: &mut impl FnMut(TermId, Place)) {
    visit(term, place);
    let mut inside = place;
    match terms.get(term) {
        Term::Not(arg) => {
            inside.negated = true;
            parts(terms, *arg, inside, visit);
        }
        Term::And(args) => {
            args.iter().for_each(|&a| parts(terms, a, inside, visit));
        }
        Term::Or(args) => {
            inside.disjunct = true;
            args.iter().for_each(|&a| parts(terms, a, inside, visit));
        }
        Term::Some(_, f) | Term::All(_, f) | Term::AllChain(_, f) | Term::Min(_, _, f) => {
            inside.filler = true;
            parts(terms, *f, inside, visit);
        }
        Term::Max(_, _, f) => {
            inside.filler = true;
            inside.maximum = true;
            parts(terms, *f, inside, visit);
        }
        _ => {}
    }
}

/// The names `term` mentions (Pellet `ATermUtils.findPrimitives`):
/// `skip_restrictions` leaves out what is under a restriction, `skip_top_level` leaves out the
/// negated names directly in the term's conjunction.
pub(super) fn find_primitives(
    terms: &Terms,
    term: TermId,
    skip_restrictions: bool,
    skip_top_level: bool,
    found: &mut HashSet<TermId>,
) {
    parts(terms, term, Place::default(), &mut |t, at| {
        let top_level_negation = at.negated && !at.filler && !at.disjunct;
        if matches!(terms.get(t), Term::Top | Term::Class(_))
            && !(skip_restrictions && at.filler)
            && !(skip_top_level && top_level_negation)
        {
            found.insert(t);
        }
    });
}

/// Something that puts more on a node: a name or negated name with an unfolding, or an edge
/// over a role with a domain.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Source {
    Name(TermId),
    Domains(RoleExpr),
}

/// What a [`Source`] can bring to a node.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Brings {
    /// A choice, or the definition of a negated name: what told subsumers do not tell.
    untold: bool,
    /// An edge from the node, or a universal or maximum a reflexive role applies to the node.
    edge: bool,
}

impl Brings {
    fn add(&mut self, other: Brings) {
        self.untold |= other.untold;
        self.edge |= other.edge;
    }
}

pub(super) struct Closures<'a> {
    terms: &'a Terms,
    unfolder: &'a Unfolder,
    roles: &'a RoleBox,
    /// Whether an edge can lead back to the node it starts from.
    edges_back: bool,
    /// What each source puts on a node: the definitions of names and negated names, and the
    /// domains of roles, the ranges absorbed from the TBox among them.
    bodies: HashMap<Source, Vec<TermId>>,
    brings: HashMap<Source, Brings>,
    /// What every node has, from the domains and ranges of reflexive roles.
    everywhere: Brings,
    /// The names some body reads: under a complement or in a maximum.
    read: HashSet<TermId>,
}

impl<'a> Closures<'a> {
    /// `ranges` are the ones the TBox absorbed, which the role box does not hold.
    pub(super) fn new(
        terms: &'a Terms,
        unfolder: &'a Unfolder,
        roles: &'a RoleBox,
        ranges: &[(RoleExpr, TermId)],
        edges_back: bool,
    ) -> Self {
        let mut bodies: HashMap<Source, Vec<TermId>> = unfolder
            .tu()
            .unfoldings()
            .map(|(name, body)| (Source::Name(name), body.to_vec()))
            .collect();
        for r in roles.role_exprs() {
            let mut body = roles.domains(r).to_vec();
            // A range of `s` is on a node with an edge over a sub-role of the inverse of `s`.
            body.extend(
                ranges
                    .iter()
                    .filter(|&&(s, _)| roles.is_sub_role_of(r.inverse(), s))
                    .map(|&(_, c)| c),
            );
            if !body.is_empty() {
                bodies.insert(Source::Domains(r), body);
            }
        }
        let mut read = HashSet::default();
        for &t in bodies.values().flatten() {
            parts(terms, t, Place::default(), &mut |t, at| {
                if matches!(terms.get(t), Term::Class(_)) && (at.negated || at.maximum) {
                    read.insert(t);
                }
            });
        }
        let mut closures = Closures {
            terms,
            unfolder,
            roles,
            edges_back,
            bodies,
            brings: HashMap::default(),
            everywhere: Brings::default(),
            read,
        };
        closures.propagate();
        for &r in roles.entailed_reflexive_roles() {
            let r = RoleExpr::Named(r);
            for r in [r, r.inverse()] {
                let brings = closures.of(Source::Domains(r));
                closures.everywhere.add(brings);
            }
        }
        closures
    }

    fn of(&self, source: Source) -> Brings {
        self.brings.get(&source).copied().unwrap_or_default()
    }

    /// What each source brings itself, then what it gets from the sources it leads to.
    fn propagate(&mut self) {
        let mut users: HashMap<Source, Vec<Source>> = HashMap::default();
        let mut brings: HashMap<Source, Brings> = HashMap::default();
        for (&source, body) in &self.bodies {
            let mut own = Brings::default();
            let mut leads_to = Vec::new();
            for &t in body {
                self.on_node(t, &mut own, &mut leads_to);
            }
            brings.insert(source, own);
            for to in leads_to {
                users.entry(to).or_default().push(source);
            }
        }
        let mut pending: Vec<Source> = brings.keys().copied().collect();
        while let Some(source) = pending.pop() {
            let from = brings.get(&source).copied().unwrap_or_default();
            for &user in users.get(&source).map_or(&[][..], Vec::as_slice) {
                let to = brings.entry(user).or_default();
                let before = *to;
                to.add(from);
                if *to != before {
                    pending.push(user);
                }
            }
        }
        self.brings = brings;
    }

    /// What `term`, on a node, brings by itself, and the sources it leads to.
    fn on_node(&self, term: TermId, own: &mut Brings, leads_to: &mut Vec<Source>) {
        parts(self.terms, term, Place::default(), &mut |t, at| {
            if at.filler {
                return;
            }
            match self.terms.get(t) {
                Term::Class(_) if !at.negated => leads_to.push(Source::Name(t)),
                Term::Not(_) => own.untold |= !self.unfolder.tu().unfold(t).is_empty(),
                Term::Or(_) => own.untold = true,
                Term::Some(r, _) | Term::Min(_, r, _) => {
                    own.edge = true;
                    leads_to.push(Source::Domains(*r));
                }
                Term::SelfRestriction(r) if !at.negated => {
                    own.edge = true;
                    leads_to.extend([Source::Domains(*r), Source::Domains(r.inverse())]);
                }
                Term::All(..) | Term::AllChain(..) | Term::Max(..) => {
                    own.edge |= !self.roles.entailed_reflexive_roles().is_empty();
                }
                _ => {}
            }
        });
    }

    /// The names that a domain, a range or the definition of a negated name can put on a node
    /// (with edges back, on a node it leads back to), and the names their definitions can.
    pub(super) fn reached(&self) -> HashSet<TermId> {
        let mut pending: Vec<TermId> = self
            .bodies
            .iter()
            .filter(|&(&source, _)| match source {
                Source::Name(name) => matches!(self.terms.get(name), Term::Not(_)),
                Source::Domains(_) => true,
            })
            .flat_map(|(_, body)| body.iter().copied())
            .collect();
        let mut found = HashSet::default();
        while let Some(term) = pending.pop() {
            parts(self.terms, term, Place::default(), &mut |t, at| {
                if matches!(self.terms.get(t), Term::Class(_))
                    && (!at.negated || at.maximum)
                    && (!at.filler || self.edges_back)
                    && found.insert(t)
                {
                    pending.extend(self.unfolder.tu().unfold(t));
                }
            });
        }
        found
    }

    /// Whether nothing can follow from `c`'s definitions together that does not follow from
    /// one of the names in them alone: see the module notes.
    pub(super) fn parts_are_independent(&self, c: TermId) -> bool {
        if self.is_one_name(c) {
            return true;
        }
        let mut brings = self.of(Source::Name(c));
        brings.add(self.everywhere);
        !brings.untold && (!self.edges_back || !brings.edge)
    }

    /// Whether `c`'s definitions are names, nothing reads `c`, and at most one of the names has
    /// a definition or is read.
    fn is_one_name(&self, c: TermId) -> bool {
        if self.read.contains(&c) {
            return false;
        }
        let mut pending: Vec<TermId> = self.unfolder.unfold(self.terms, c).collect();
        let mut bound = HashSet::default();
        while let Some(t) = pending.pop() {
            match self.terms.get(t) {
                Term::And(args) => pending.extend(args.iter().copied()),
                Term::Class(_) => {
                    if !self.unfolder.tu().unfold(t).is_empty() || self.read.contains(&t) {
                        bound.insert(t);
                    }
                }
                _ => return false,
            }
        }
        bound.len() <= 1
    }
}

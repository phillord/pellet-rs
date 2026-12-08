//! What a node in a class gets from the class's definitions, as far as the shortcuts of CD
//! classification care (TASK-344).
//!
//! A completely defined class is put under its told subsumers with no test. That is complete
//! when a node in the class gets exactly what each of its told subsumers would give it alone,
//! so nothing new can follow from having them together. Three things break it:
//!
//! - a *choice*: a disjunction on the node, which another told subsumer can settle
//!   (`B1 <= C or E`, `B2 <= not E`);
//! - the definition of a negated name, which is not among the told subsumers
//!   (`A <= not N` and `N = not C` give `A <= C`);
//! - an *edge back* to the node, over which one told subsumer's successors or self loops meet
//!   another's universals (inverse roles, `ObjectHasSelf`, reflexive roles).
//!
//! Pellet's `computeConceptFlags` looks only at the class's own definition and misses them.
//!
//! [`Closures`] follows the names on the node through their unfoldings, and the domains of the
//! roles the node has edges over; restriction fillers are not on the node.

use rustc_hash::FxHashMap as HashMap;

use crate::kb::rbox::RoleBox;
use crate::tbox::unfolder::Unfolder;
use crate::terms::{RoleExpr, Term, TermId, Terms};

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
    brings: HashMap<Source, Brings>,
    /// Whether an edge can lead back to the node it starts from: inverse roles or self loops.
    edges_back: bool,
    /// A reflexive role has a domain or range with something untold, which every node then has.
    untold_everywhere: bool,
}

impl<'a> Closures<'a> {
    pub(super) fn new(
        terms: &'a Terms,
        unfolder: &'a Unfolder,
        roles: &'a RoleBox,
        edges_back: bool,
    ) -> Self {
        let mut closures = Closures {
            terms,
            unfolder,
            roles,
            brings: HashMap::default(),
            edges_back,
            untold_everywhere: false,
        };
        closures.propagate();
        closures.untold_everywhere = roles.entailed_reflexive_roles().iter().any(|&r| {
            let r = RoleExpr::Named(r);
            [r, r.inverse()]
                .iter()
                .any(|&r| closures.of(Source::Domains(r)).untold)
        });
        closures
    }

    fn of(&self, source: Source) -> Brings {
        self.brings.get(&source).copied().unwrap_or_default()
    }

    /// What each source brings itself, then what it gets from the sources it leads to.
    fn propagate(&mut self) {
        let names = self
            .unfolder
            .tu()
            .unfoldings()
            .map(|(name, body)| (Source::Name(name), body));
        let domains = self
            .roles
            .role_exprs()
            .map(|r| (Source::Domains(r), self.roles.domains(r)));
        let mut users: HashMap<Source, Vec<Source>> = HashMap::default();
        let mut brings: HashMap<Source, Brings> = HashMap::default();
        for (source, body) in names.chain(domains) {
            let mut own = Brings::default();
            let mut leads_to = Vec::new();
            for &t in body {
                self.walk(t, &mut own, &mut leads_to);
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

    /// What `t`, on a node, brings by itself, and the sources it leads to.
    fn walk(&self, t: TermId, own: &mut Brings, leads_to: &mut Vec<Source>) {
        match self.terms.get(t) {
            Term::Class(_) => leads_to.push(Source::Name(t)),
            Term::Not(_) => own.untold |= !self.unfolder.tu().unfold(t).is_empty(),
            Term::And(args) => args.iter().for_each(|&a| self.walk(a, own, leads_to)),
            Term::Or(_) => own.untold = true,
            Term::Some(r, _) | Term::Min(_, r, _) => {
                own.edge = true;
                leads_to.push(Source::Domains(*r));
            }
            Term::SelfRestriction(r) => {
                own.edge = true;
                leads_to.extend([Source::Domains(*r), Source::Domains(r.inverse())]);
            }
            Term::All(..) | Term::AllChain(..) | Term::Max(..) => {
                own.edge |= !self.roles.entailed_reflexive_roles().is_empty();
            }
            _ => {}
        }
    }

    /// Whether what `c`'s definitions put on a node can only give together what each part
    /// gives alone. With edges back, that is so only if nothing is put together: at most one
    /// told subsumer has anything to say, and `c` has no restriction of its own.
    pub(super) fn parts_are_independent(&self, c: TermId) -> bool {
        let brings = self.of(Source::Name(c));
        !self.untold_everywhere
            && !brings.untold
            && (!self.edges_back || !brings.edge || self.is_one_name(c))
    }

    /// Whether the conjuncts of `c`'s definitions that put more on a node are at most one name.
    fn is_one_name(&self, c: TermId) -> bool {
        let mut pending: Vec<TermId> = self.unfolder.unfold(self.terms, c).collect();
        let mut names = 0;
        while let Some(t) = pending.pop() {
            match self.terms.get(t) {
                Term::And(args) => pending.extend(args.iter().copied()),
                // A name with no definition adds nothing but itself.
                Term::Class(_) => names += usize::from(!self.unfolder.tu().unfold(t).is_empty()),
                // A negated name with a definition is already ruled out as untold.
                Term::Not(_) => {}
                _ => return false,
            }
        }
        names <= 1
    }
}

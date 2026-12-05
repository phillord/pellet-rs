//! What absorption made of the TBox, for the `PELLET_PROF` output (TASK-216): per role, the
//! absorbed domains and the unfolded disjunctions that wait on a neighbour, and the names with
//! the most of those. A disjunction with a [`guard`](super::rbox::guard) `all(r, not X)` is what
//! absorption makes of an axiom with `some(r, X)` on the left; a lazy rule would hold it back
//! until an `r`-neighbour is in `X`, as [`LazyRules`](super::lazy::LazyRules) do.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;

use super::rbox::{guards, RoleBox};
use crate::tbox::tg::Domain;
use crate::tbox::unfolder::Unfolder;
use crate::terms::{ClassId, RoleExpr, RoleId, Term, TermId, Terms};

/// How many (name, role) lines [`Absorption::report`] lists.
const LISTED: usize = 20;

/// A prepared TBox and what its absorption gave the role box.
pub struct Absorption<'a> {
    pub terms: &'a Terms,
    pub unfolder: &'a Unfolder,
    pub roles: &'a RoleBox,
    /// The domains absorbed from general axioms (asserted domains are not counted).
    pub domains: &'a [Domain],
    /// Whether the ontology as a whole rules out lazy rules.
    pub blocks_lazy: bool,
}

/// The counts for one role.
#[derive(Default)]
struct Role {
    domains: usize,
    guarded_domains: usize,
    lazy_domains: usize,
    /// Guarded disjunctions unfolded from names (and `Top`), those with a primitive filler, and
    /// the names they are on.
    on_names: usize,
    primitive: usize,
    names: BTreeSet<TermId>,
    /// Guarded disjunctions unfolded from negated names, and general ones.
    on_negations: usize,
    general: usize,
}

impl Absorption<'_> {
    /// The guard roles of `t`, each with whether one of its fillers is primitive.
    fn guard_roles(&self, t: TermId) -> HashMap<RoleExpr, bool> {
        let mut roles = HashMap::new();
        for (r, filler) in guards(self.terms, t) {
            *roles.entry(r).or_insert(false) |= self.unfolder.is_primitive(self.terms, filler);
        }
        roles
    }

    /// The report, one `absorption` line for the totals, one per role and one for each of the
    /// names with the most guarded disjunctions over a role.
    pub fn report(
        &self,
        class_name: impl Fn(ClassId) -> String,
        role_name: impl Fn(RoleId) -> String,
    ) -> String {
        let mut by_role: HashMap<RoleExpr, Role> = HashMap::new();
        let (mut names, mut name_terms, mut equivalences) = (0, 0, 0);
        let (mut negations, mut negation_terms) = (0, 0);
        // (name, role) to the guarded disjunctions, and those with a primitive filler.
        let mut pairs: BTreeMap<(TermId, RoleExpr), (usize, usize)> = BTreeMap::new();
        for (key, unfolded) in self.unfolder.tu().unfoldings() {
            let negated = matches!(self.terms.get(key), Term::Not(_));
            if negated {
                negations += 1;
                negation_terms += unfolded.len();
            } else {
                names += 1;
                name_terms += unfolded.len();
                equivalences += usize::from(!self.unfolder.tu().is_primitive(key));
            }
            for &t in unfolded {
                for (r, primitive) in self.guard_roles(t) {
                    let role = by_role.entry(r).or_default();
                    if negated {
                        role.on_negations += 1;
                        continue;
                    }
                    role.on_names += 1;
                    role.primitive += usize::from(primitive);
                    role.names.insert(key);
                    let pair = pairs.entry((key, r)).or_default();
                    pair.0 += 1;
                    pair.1 += usize::from(primitive);
                }
            }
        }
        let rules = self.roles.lazy_rules();
        let unfoldings_made_lazy: usize = self
            .unfolder
            .tu()
            .unfoldings()
            .filter_map(|(key, _)| rules.replaced(key))
            .map(|replaced| replaced.len())
            .sum();
        for &t in self.unfolder.tg().uc() {
            for r in self.guard_roles(t).into_keys() {
                by_role.entry(r).or_default().general += 1;
            }
        }
        let mut lazy = 0;
        for &(r, class) in self.domains {
            let role = by_role.entry(r).or_default();
            role.domains += 1;
            role.guarded_domains += usize::from(guards(self.terms, class).any(|(s, _)| s == r));
            let waits = self.roles.domains(r).contains(&class)
                && !self.roles.eager_domains(r).contains(&class);
            role.lazy_domains += usize::from(waits);
            lazy += usize::from(waits);
        }

        let role_text = |r: RoleExpr| match r {
            RoleExpr::Named(id) => role_name(id),
            RoleExpr::Inverse(id) => format!("inverse({})", role_name(id)),
        };
        let name_text = |t: TermId| match self.terms.get(t) {
            Term::Class(c) => class_name(*c),
            _ => "owl:Thing".to_string(),
        };
        let mut out = format!(
            "absorption: names unfolded {names} ({equivalences} with an equivalence) to {name_terms} terms, \
             negated names {negations} to {negation_terms}; general axioms {}; domains {} ({lazy} lazy)\n",
            self.unfolder.general_len(),
            self.domains.len()
        );
        let mut by_role: Vec<_> = by_role
            .into_iter()
            .map(|(r, counts)| (role_text(r), r, counts))
            .collect();
        by_role.sort_by(|a, b| a.0.cmp(&b.0));
        if unfoldings_made_lazy > 0 {
            let _ = writeln!(
                out,
                "absorption: unfoldings made lazy {unfoldings_made_lazy}"
            );
        }
        for (text, r, c) in &by_role {
            let eligible = !self.blocks_lazy && self.roles.neighbours_follow_edges(*r);
            let _ = writeln!(
                out,
                "absorption role {text}: domains {} (guarded {}, lazy {}); guarded unfoldings {} on {} names \
                 (primitive filler {}), on negated names {}; guarded general {}; lazy possible {}",
                c.domains,
                c.guarded_domains,
                c.lazy_domains,
                c.on_names,
                c.names.len(),
                c.primitive,
                c.on_negations,
                c.general,
                if eligible { "yes" } else { "no" }
            );
        }
        let mut pairs: Vec<_> = pairs.into_iter().collect();
        // Most first; ties in term order.
        pairs.sort_by_key(|&(_, (n, _))| std::cmp::Reverse(n));
        for ((name, r), (n, primitive)) in pairs.into_iter().take(LISTED) {
            let _ = writeln!(
                out,
                "absorption name {} role {}: guarded unfoldings {n} (primitive filler {primitive})",
                name_text(name),
                role_text(r)
            );
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kb::rbox::RoleAxioms;
    use crate::tbox::{Axiom, Axioms};

    /// `some(r, X) and B subClassOf A` is a guarded unfolding on `B`; `some(r, X) subClassOf A`
    /// is a guarded domain of `r`.
    #[test]
    fn counts_domains_and_guarded_unfoldings() {
        let mut t = Terms::new();
        let [a, b, x] = [0, 1, 2].map(|n| t.class(ClassId(n)));
        let r = RoleExpr::Named(RoleId(0));
        let some = t.some(r, x);
        let lhs = t.and([b, some]);
        let mut axioms = Axioms::default();
        axioms.add(Axiom::SubClassOf { sub: lhs, sup: a });
        axioms.add(Axiom::SubClassOf { sub: some, sup: a });
        let (unfolder, absorbed) = Unfolder::from_axioms(&mut t, &axioms, Some(&|_| true));
        let roles = RoleBox::prepare(&RoleAxioms::default(), 1);
        let report = Absorption {
            terms: &t,
            unfolder: &unfolder,
            roles: &roles,
            domains: &absorbed.domains,
            blocks_lazy: false,
        }
        .report(|c| ["A", "B", "X"][c.0 as usize].into(), |_| "r".into());
        assert_eq!(
            report.lines().collect::<Vec<_>>(),
            [
                "absorption: names unfolded 1 (0 with an equivalence) to 1 terms, negated names 0 to 0; \
                 general axioms 0; domains 1 (0 lazy)",
                "absorption role r: domains 1 (guarded 1, lazy 0); guarded unfoldings 1 on 1 names \
                 (primitive filler 1), on negated names 0; guarded general 0; lazy possible yes",
                "absorption name B role r: guarded unfoldings 1 (primitive filler 1)",
            ]
        );
    }
}

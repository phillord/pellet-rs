//! DL-safe SWRL rules: the model (Pellet `rules/model`) and the usability filter
//! (`UsableRuleFilter`).
//!
//! A rule is a body and a head of atoms over variables and named individuals. DL-safe means the
//! variables range over the named individuals only, so a rule is the set of its ground
//! instances, one for each assignment of individuals to its variables. The engine that applies
//! them lives in the tableau (`tableau::completion::rule::swrl`); this module only holds what
//! the loader produced.
//!
//! A rule Pellet itself cannot use (`UsableRuleFilter`: a `SameIndividual` atom in the body, a
//! head variable not in the body) is ignored with a warning, as Pellet does: it is recorded in
//! [`Rules::ignored`] and the knowledge base stays answerable. Atoms Pellet supports and this
//! port does not yet are declined, not ignored: the rule is recorded in [`Rules::unsupported`]
//! with the reason and the knowledge base refuses every reasoning task that would have needed
//! it.

use crate::terms::{IndividualId, RoleExpr, TermId};

/// An argument of an atom: a variable of the rule (numbered from 0) or a named individual.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Arg {
    Var(usize),
    Individual(IndividualId),
}

/// A rule atom over individuals (Pellet `RuleAtom` without the data range and built-in atoms). A
/// data property atom with a literal value is a [`Atom::Class`] of `DataHasValue`; one with a
/// variable value is expanded by the loader to one rule for each literal it can take.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Atom {
    /// `class(arg)`; `class` is any class expression (Pellet `ClassAtom`).
    Class { class: TermId, arg: Arg },
    /// `role(from, to)` (Pellet `IndividualPropertyAtom`).
    Role { role: RoleExpr, from: Arg, to: Arg },
    /// `sameAs(a, b)` (Pellet `SameIndividualAtom`); only in a head.
    Same(Arg, Arg),
    /// `differentFrom(a, b)` (Pellet `DifferentIndividualsAtom`).
    Different(Arg, Arg),
}

impl Atom {
    /// The arguments of the atom, in order.
    pub fn args(&self) -> [Option<Arg>; 2] {
        match *self {
            Atom::Class { arg, .. } => [Some(arg), None],
            Atom::Role { from, to, .. } => [Some(from), Some(to)],
            Atom::Same(a, b) | Atom::Different(a, b) => [Some(a), Some(b)],
        }
    }

    /// The variables of the atom.
    pub fn vars(&self) -> impl Iterator<Item = usize> {
        self.args().into_iter().flatten().filter_map(|a| match a {
            Arg::Var(v) => Some(v),
            Arg::Individual(_) => None,
        })
    }
}

/// `body -> head`: every instance whose body atoms hold makes all the head atoms hold. An
/// empty head is `false`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rule {
    pub body: Vec<Atom>,
    pub head: Vec<Atom>,
    /// How many variables the rule has.
    pub vars: usize,
}

/// A `HasKey` over one data property and no object property, which the tableau also checks as
/// a whole: instances of `class` that must differ have different values of `role`, which a
/// matching decides at once where the key's rules would try the ways to share the values out
/// (`tableau::completion::rule::swrl`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DataKey {
    pub class: TermId,
    pub role: RoleExpr,
    /// The first of the key's rules in [`Rules::usable`], which says where the key came from.
    pub rule: usize,
}

/// The rules of a knowledge base.
#[derive(Clone, Debug, Default)]
pub struct Rules {
    usable: Vec<Rule>,
    data_keys: Vec<DataKey>,
    unsupported: Vec<String>,
    ignored: Vec<String>,
    incomplete: Vec<String>,
}

impl Rules {
    pub fn add(&mut self, rule: Rule) {
        self.usable.push(rule);
    }

    /// Record a key whose rules have been added.
    pub fn add_data_key(&mut self, key: DataKey) {
        self.data_keys.push(key);
    }

    /// The keys to check as a whole.
    pub fn data_keys(&self) -> &[DataKey] {
        &self.data_keys
    }

    /// Record a rule the port declines, and why.
    pub fn add_unsupported(&mut self, reason: String) {
        self.unsupported.push(reason);
    }

    /// Record a rule Pellet ignores too, and why.
    pub fn add_ignored(&mut self, reason: String) {
        self.ignored.push(reason);
    }

    /// Record rules left out to keep their number down, so an answer may miss what they
    /// would find, and why.
    pub fn add_incomplete(&mut self, reason: String) {
        self.incomplete.push(reason);
    }

    /// The rules the engine applies.
    pub fn usable(&self) -> &[Rule] {
        &self.usable
    }

    /// Why each declined rule was.
    pub fn unsupported(&self) -> &[String] {
        &self.unsupported
    }

    /// Why each rule Pellet ignores was (the answers are the same as Pellet's by construction).
    pub fn ignored(&self) -> &[String] {
        &self.ignored
    }

    /// What was left out of the rules the engine applies.
    pub fn incomplete(&self) -> &[String] {
        &self.incomplete
    }

    /// Whether the knowledge base has no rule at all, usable or declined (not counting the
    /// ignored ones, which Pellet does not keep either).
    pub fn is_empty(&self) -> bool {
        self.usable.is_empty() && self.unsupported.is_empty()
    }
}

/// Pellet's `UsableRuleFilter.explainNotUsable` for the atoms this model has: why `rule`
/// cannot be used, or `None`. Pellet ignores such a rule with a log warning, and so does the port.
pub fn explain_not_usable(rule: &Rule) -> Option<String> {
    if rule.body.iter().any(|a| matches!(a, Atom::Same(..))) {
        return Some("a SameIndividual atom in a rule body (Pellet ignores such a rule)".into());
    }
    let in_body = |v: usize| rule.body.iter().any(|a| a.vars().any(|w| w == v));
    if rule.head.iter().any(|a| !a.vars().all(in_body)) {
        return Some(
            "a head atom has a variable that is not in the body, so the rule is not DL-safe (Pellet ignores such a rule)".into(),
        );
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::terms::{ClassId, Terms};

    fn class_atom(v: usize) -> Atom {
        let mut t = Terms::new();
        Atom::Class {
            class: t.class(ClassId(0)),
            arg: Arg::Var(v),
        }
    }

    #[test]
    fn a_head_variable_must_be_in_the_body() {
        let ok = Rule {
            body: vec![class_atom(0)],
            head: vec![class_atom(0)],
            vars: 1,
        };
        assert_eq!(explain_not_usable(&ok), None);
        let unsafe_rule = Rule {
            body: vec![class_atom(0)],
            head: vec![class_atom(1)],
            vars: 2,
        };
        assert!(explain_not_usable(&unsafe_rule).is_some());
    }

    #[test]
    fn same_individual_is_a_head_atom_only() {
        let same = Atom::Same(Arg::Var(0), Arg::Var(0));
        let in_body = Rule {
            body: vec![class_atom(0), same],
            head: vec![],
            vars: 1,
        };
        assert!(explain_not_usable(&in_body).is_some());
        let in_head = Rule {
            body: vec![class_atom(0)],
            head: vec![same],
            vars: 1,
        };
        assert_eq!(explain_not_usable(&in_head), None);
    }
}

//! Which completion strategy a test uses (Pellet `KnowledgeBase.chooseStrategy`).
//!
//! The blocking is chosen from the same [`Expressivity`] in [`Blocking::for_expressivity`]
//! (Pellet `BlockingFactory`). There is one [`Completion`](super::completion::strategy::Completion)
//! engine; the strategy decides what it is switched on for: the SWRL rules for
//! `ContinuousRules`, the concept cache for `EmptySriq`.

use crate::expressivity::Expressivity;

/// Pellet's three strategies. `SROIQIncStrategy`, the incremental one, is not ported.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Strategy {
    /// `ContinuousRulesStrategy`: SWRL rules are applied as the tableau grows.
    ContinuousRules,
    /// `EmptySRIQStrategy`: a concept satisfiability test, which may use the caches.
    EmptySriq,
    /// `SROIQStrategy`: everything else.
    Sroiq,
}

/// What `chooseStrategy` looks at besides the expressivity.
#[derive(Clone, Copy, Debug)]
pub struct Choice {
    /// Whether the KB has SWRL rules.
    pub rules: bool,
    /// Whether the test is the satisfiability of one concept at a node of its own, with no
    /// individuals (Pellet: the ABox has one individual and it is a concept root).
    pub concept_satisfiability: bool,
    /// `PelletOptions.USE_FULL_DATATYPE_REASONING`.
    pub full_datatype_reasoning: bool,
}

impl Strategy {
    /// The strategy for a test over a KB of expressivity `expr`.
    ///
    /// Rules need the rules strategy, except in a concept satisfiability test without
    /// nominals, which they cannot affect. Otherwise a concept satisfiability test without
    /// nominals takes the caching strategy, unless data cardinalities or keys need the full
    /// datatype reasoning of the general one.
    pub fn choose(expr: &Expressivity, choice: Choice) -> Strategy {
        if choice.rules && (expr.has_nominal() || !choice.concept_satisfiability) {
            return Strategy::ContinuousRules;
        }
        let full_datatype = choice.full_datatype_reasoning && (expr.cardinality_d || expr.keys);
        if !full_datatype && choice.concept_satisfiability && !expr.has_nominal() {
            return Strategy::EmptySriq;
        }
        Strategy::Sroiq
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kb::rbox::RoleBox;
    use crate::tableau::blocking::{Blocking, Kind};
    use crate::terms::{IndividualId, Terms};

    const CHOICE: Choice = Choice {
        rules: false,
        concept_satisfiability: true,
        full_datatype_reasoning: true,
    };

    fn with(f: impl FnOnce(&mut Expressivity)) -> Expressivity {
        let mut ex = Expressivity::default();
        f(&mut ex);
        ex
    }

    fn nominal() -> Expressivity {
        with(|e| {
            e.nominals.insert(IndividualId(0));
        })
    }

    #[test]
    fn concept_satisfiability_uses_the_caching_strategy() {
        let plain = Expressivity::default();
        assert_eq!(Strategy::choose(&plain, CHOICE), Strategy::EmptySriq);
        let not_concept = Choice {
            concept_satisfiability: false,
            ..CHOICE
        };
        assert_eq!(Strategy::choose(&plain, not_concept), Strategy::Sroiq);
        assert_eq!(Strategy::choose(&nominal(), CHOICE), Strategy::Sroiq);
    }

    #[test]
    fn rules_matter_unless_a_concept_test_has_no_nominals() {
        let ruled = Choice {
            rules: true,
            ..CHOICE
        };
        let consistency = Choice {
            concept_satisfiability: false,
            ..ruled
        };
        assert_eq!(
            Strategy::choose(&Expressivity::default(), ruled),
            Strategy::EmptySriq
        );
        assert_eq!(
            Strategy::choose(&nominal(), ruled),
            Strategy::ContinuousRules
        );
        assert_eq!(
            Strategy::choose(&Expressivity::default(), consistency),
            Strategy::ContinuousRules
        );
    }

    #[test]
    fn full_datatype_reasoning_needs_the_general_strategy() {
        for ex in [with(|e| e.cardinality_d = true), with(|e| e.keys = true)] {
            assert_eq!(Strategy::choose(&ex, CHOICE), Strategy::Sroiq);
            let off = Choice {
                full_datatype_reasoning: false,
                ..CHOICE
            };
            assert_eq!(Strategy::choose(&ex, off), Strategy::EmptySriq);
        }
        // Data functionality alone does not.
        let ex = with(|e| e.functionality_d = true);
        assert_eq!(Strategy::choose(&ex, CHOICE), Strategy::EmptySriq);
    }

    #[test]
    fn blocking_follows_inverse_roles_then_cardinality() {
        let (terms, roles) = (Terms::new(), RoleBox::prepare(&Default::default(), 0));
        let kind = |ex: &Expressivity| match Blocking::for_expressivity(ex, &terms, &roles).kind {
            Kind::Subset => "subset",
            Kind::Equality(_) => "equality",
            Kind::Double(_) => "double",
        };
        // Without inverse roles nothing else matters.
        for ex in [
            with(|e| e.functionality = true),
            with(|e| e.cardinality = true),
            with(|e| e.cardinality_q = true),
            nominal(),
        ] {
            assert_eq!(kind(&ex), "subset");
        }
        let inverse = with(|e| e.inverse = true);
        assert_eq!(kind(&inverse), "equality");
        // Transitivity, hierarchies and data cardinalities do not count.
        let other = with(|e| {
            e.inverse = true;
            e.transitivity = true;
            e.role_hierarchy = true;
            e.cardinality_d = true;
            e.functionality_d = true;
        });
        assert_eq!(kind(&other), "equality");
        for f in [
            |e: &mut Expressivity| e.functionality = true,
            |e: &mut Expressivity| e.cardinality = true,
            |e: &mut Expressivity| e.cardinality_q = true,
        ] {
            assert_eq!(
                kind(&with(|e| {
                    e.inverse = true;
                    f(e)
                })),
                "double"
            );
        }
    }
}

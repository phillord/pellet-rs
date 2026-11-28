//! The taxonomy from a saturation (Pellet `ELTaxonomyBuilder`).
//!
//! Only named classes matter. Those that are subclasses of `Bottom` go to the
//! bottom node, those that are super classes of `Top` to the top node, and
//! the rest are placed under their direct (non-redundant) super classes,
//! with mutually subsumed classes sharing a node. The taxonomy's elements
//! are terms, so `Top` and `Bottom` are the taxonomy's own top and bottom.

use std::collections::BTreeSet;

use super::concept::ConceptId;
use super::saturation::Saturation;
use crate::options::{Control, Interruption, Ticker};
use crate::taxonomy::{NodeId, Taxonomy};
use crate::terms::{TermId, Terms};

/// Build the taxonomy of the named classes of `sat`, looking at `control` as it goes.
pub fn build(
    terms: &Terms,
    sat: &Saturation,
    control: &Control,
) -> Result<Taxonomy<TermId>, Interruption> {
    let mut builder = Builder {
        terms,
        sat,
        taxonomy: Taxonomy::new(terms.top(), terms.bottom()),
        control,
        ticker: Ticker::default(),
    };
    builder.run()?;
    Ok(builder.taxonomy)
}

/// A class being placed: its named super classes, apart from itself, split
/// into those equivalent to it and the strict ones.
struct Frame {
    c: ConceptId,
    equivalents: Vec<ConceptId>,
    supers: Vec<ConceptId>,
    /// How many of `supers` have been looked at.
    next: usize,
}

struct Builder<'a> {
    terms: &'a Terms,
    sat: &'a Saturation,
    taxonomy: Taxonomy<TermId>,
    control: &'a Control,
    ticker: Ticker,
}

impl Builder<'_> {
    fn run(&mut self) -> Result<(), Interruption> {
        let concepts = &self.sat.concepts;
        let named = concepts.ids().filter(|&c| self.is_named(concepts.term(c)));
        self.control.classes_to_place(named.count());
        let (top, bottom) = (self.terms.top(), self.terms.bottom());
        for sup in self.sat.concepts.super_classes(self.sat.top) {
            let t = self.sat.concepts.term(sup);
            if self.is_named(t) {
                self.taxonomy.add_equivalent(&top, t);
            }
        }
        for c in self.sat.concepts.ids() {
            self.tick()?;
            let t = self.sat.concepts.term(c);
            if !self.is_named(t) || self.taxonomy.contains(&t) {
                continue;
            }
            if self.sat.is_unsatisfiable(c) {
                self.taxonomy.add_equivalent(&bottom, t);
            } else {
                self.classify(c)?;
            }
        }
        Ok(())
    }

    /// Count a step; every so many, tell the monitor and look at the control.
    fn tick(&mut self) -> Result<(), Interruption> {
        if self.ticker.due() {
            self.control.report_check()?;
        }
        Ok(())
    }

    fn is_named(&self, t: TermId) -> bool {
        self.terms.is_class(t)
    }

    /// Place `c`, first its not yet placed super classes, below their nodes.
    ///
    /// A depth-first walk with an explicit stack: a subclass chain may be
    /// far deeper than the thread stack allows recursion.
    fn classify(&mut self, c: ConceptId) -> Result<(), Interruption> {
        let mut stack = vec![self.frame(c)];
        while let Some(top) = stack.last_mut() {
            let unplaced = top.supers[top.next..]
                .iter()
                .position(|&s| !self.taxonomy.contains(&self.sat.concepts.term(s)));
            let Some(offset) = unplaced else {
                let frame = stack.pop().expect("a frame was last");
                self.tick()?;
                self.place(frame);
                self.control.class_placed();
                continue;
            };
            top.next += offset + 1;
            let sup = top.supers[top.next - 1];
            stack.push(self.frame(sup));
        }
        Ok(())
    }

    fn frame(&self, c: ConceptId) -> Frame {
        let concepts = &self.sat.concepts;
        let (equivalents, supers) = concepts
            .super_classes(c)
            .filter(|&s| s != c && self.is_named(concepts.term(s)))
            .partition(|&s| concepts.has_super_class(s, c));
        Frame {
            c,
            supers,
            equivalents,
            next: 0,
        }
    }

    /// Add the class of `frame`, whose super classes are all placed, with
    /// the classes equivalent to it.
    fn place(&mut self, frame: Frame) {
        let concepts = &self.sat.concepts;
        let name = concepts.term(frame.c);
        if self.taxonomy.contains(&name) {
            return;
        }
        let subsumers = frame
            .supers
            .iter()
            .filter_map(|&s| self.taxonomy.node_of(&concepts.term(s)))
            .collect();
        self.add(name, &subsumers);
        for eq in frame.equivalents {
            let eq = concepts.term(eq);
            if !self.taxonomy.contains(&eq) {
                self.taxonomy.add_equivalent(&name, eq);
            }
        }
    }

    /// Add `name` below the most specific of `subsumers`.
    fn add(&mut self, name: TermId, subsumers: &BTreeSet<NodeId>) -> NodeId {
        let mut parents = subsumers.clone();
        for &s in subsumers {
            for sup in self.taxonomy.node(s).supers() {
                parents.remove(sup);
            }
        }
        let supers: Vec<_> = parents
            .iter()
            .map(|&p| *self.taxonomy.node(p).name())
            .collect();
        self.taxonomy
            .add_node(vec![name], &supers, &[self.terms.bottom()], false)
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;
    use crate::el::classifier::{classify, Classified};
    use crate::el::concept::Concepts;
    use crate::kb::load::load;
    use crate::terms::ClassId;
    use crate::test_support::parse_ofn;

    /// Direct super classes, direct sub classes and equivalents of `class`
    /// in the taxonomy of `body`, by local name.
    fn neighbours(body: &str, class: &str) -> [BTreeSet<String>; 3] {
        let ontology = parse_ofn(body);
        let mut kb = load(&ontology).kb;
        let Ok(Classified::Taxonomy(tax, _)) = classify(&mut kb) else {
            panic!("expected a taxonomy");
        };
        let ids: Vec<_> = kb.classes().map(|(c, _)| c).collect();
        let terms: Vec<_> = ids.into_iter().map(|c| kb.terms.class(c)).collect();
        let name = |t: &crate::terms::TermId| match kb.terms.get(*t) {
            crate::terms::Term::Class(c) => kb
                .class_iri(*c)
                .to_string()
                .rsplit('#')
                .next()
                .unwrap()
                .to_string(),
            crate::terms::Term::Top => "Thing".into(),
            _ => "Nothing".into(),
        };
        let class = terms
            .into_iter()
            .find(|t| name(t) == class)
            .expect("class exists");
        let of = |ids: Vec<crate::taxonomy::NodeId>| {
            ids.into_iter().map(|n| name(tax.node(n).name())).collect()
        };
        [
            of(tax.supers(&class, true)),
            of(tax.subs(&class, true)),
            tax.equivalents(&class).iter().map(name).collect(),
        ]
    }

    fn set(xs: &[&str]) -> BTreeSet<String> {
        xs.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn places_classes_under_their_direct_supers_only() {
        let body = "SubClassOf(:A :B) SubClassOf(:B :C) SubClassOf(:A :C) SubClassOf(:D :C)";
        let [sup, sub, eq] = neighbours(body, "A");
        assert_eq!((sup, sub, eq), (set(&["B"]), set(&["Nothing"]), set(&[])));
        let [sup, sub, _] = neighbours(body, "C");
        assert_eq!((sup, sub), (set(&["Thing"]), set(&["B", "D"])));
    }

    #[test]
    fn equivalent_classes_share_a_node() {
        let body = "EquivalentClasses(:A :B) SubClassOf(:B :C) SubClassOf(:D :A)";
        let [sup, sub, eq] = neighbours(body, "A");
        assert_eq!((sup, sub, eq), (set(&["C"]), set(&["D"]), set(&["B"])));
    }

    #[test]
    fn classes_equivalent_to_top_join_the_top_node() {
        let [_, sub, eq] = neighbours(
            "EquivalentClasses(:A <http://www.w3.org/2002/07/owl#Thing>) SubClassOf(:B :C)",
            "A",
        );
        assert_eq!(eq, set(&["Thing"]));
        assert_eq!(sub, set(&["C"]));
    }

    #[test]
    fn unsatisfiable_classes_join_the_bottom_node() {
        let body = "DisjointClasses(:B :C) SubClassOf(:A :B) SubClassOf(:A :C) SubClassOf(:D :B)";
        let [sup, _, eq] = neighbours(body, "A");
        assert_eq!((sup, eq), (set(&["C", "D"]), set(&["Nothing"])));
        let [sup, sub, _] = neighbours(body, "B");
        assert_eq!((sup, sub), (set(&["Thing"]), set(&["D"])));
    }

    #[test]
    fn a_deep_chain_is_classified_without_recursion() {
        let n = 5_000;
        let direct_supers = crate::test_support::on_small_stack(move || {
            let mut terms = Terms::new();
            let mut concepts = Concepts::new();
            let ids: Vec<_> = (0..n)
                .map(|i| concepts.intern(terms.class(ClassId(i))))
                .collect();
            // `C0 < C1 < ...`, with only the direct super classes, so that placing
            // a class needs its super class placed first, down the whole chain.
            for (i, &c) in ids.iter().enumerate() {
                concepts.add_super_class(c, c);
                if let Some(&next) = ids.get(i + 1) {
                    concepts.add_super_class(c, next);
                }
            }
            let top = concepts.intern(terms.top());
            let bottom = concepts.intern(terms.bottom());
            let sat = Saturation {
                concepts,
                top,
                bottom,
                trace: None,
            };
            let tax = build(&terms, &sat, &Control::default()).unwrap();
            let first = terms.class(ClassId(0));
            tax.supers(&first, true).len()
        });
        assert_eq!(direct_supers, 1);
    }
}

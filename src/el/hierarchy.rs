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
use crate::taxonomy::{NodeId, Taxonomy};
use crate::terms::{TermId, Terms};

/// Build the taxonomy of the named classes of `sat`.
pub fn build(terms: &Terms, sat: &Saturation) -> Taxonomy<TermId> {
    let mut builder = Builder {
        terms,
        sat,
        taxonomy: Taxonomy::new(terms.top(), terms.bottom()),
    };
    builder.run();
    builder.taxonomy
}

struct Builder<'a> {
    terms: &'a Terms,
    sat: &'a Saturation,
    taxonomy: Taxonomy<TermId>,
}

impl Builder<'_> {
    fn run(&mut self) {
        let (top, bottom) = (self.terms.top(), self.terms.bottom());
        for sup in self.sat.concepts.super_classes(self.sat.top) {
            let t = self.sat.concepts.term(sup);
            if self.is_named(t) {
                self.taxonomy.add_equivalent(&top, t);
            }
        }
        for c in self.sat.concepts.ids() {
            let t = self.sat.concepts.term(c);
            if !self.is_named(t) || self.taxonomy.contains(&t) {
                continue;
            }
            if self.sat.is_unsatisfiable(c) {
                self.taxonomy.add_equivalent(&bottom, t);
            } else {
                self.classify(c);
            }
        }
    }

    fn is_named(&self, t: TermId) -> bool {
        self.terms.is_class(t)
    }

    /// The node of `c`, placing it (and, first, its super classes) if new.
    fn classify(&mut self, c: ConceptId) -> NodeId {
        let name = self.sat.concepts.term(c);
        if let Some(node) = self.taxonomy.node_of(&name) {
            return node;
        }
        let concepts = &self.sat.concepts;
        let mut equivalents = Vec::new();
        let mut subsumers = BTreeSet::new();
        let supers: Vec<_> = concepts.super_classes(c).collect();
        for sup in supers {
            if sup == c || !self.is_named(concepts.term(sup)) {
                continue;
            }
            if concepts.has_super_class(sup, c) {
                equivalents.push(concepts.term(sup));
            } else {
                subsumers.insert(self.classify(sup));
            }
        }
        let node = self.add(name, &subsumers);
        for eq in equivalents {
            if !self.taxonomy.contains(&eq) {
                self.taxonomy.add_equivalent(&name, eq);
            }
        }
        node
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

    use horned_owl::io::{ofn, ParserConfiguration};
    use horned_owl::model::RcStr;

    use crate::el::classifier::{classify, Classified};
    use crate::kb::load::load;
    use crate::reasoner::Ontology;

    /// Direct super classes, direct sub classes and equivalents of `class`
    /// in the taxonomy of `body`, by local name.
    fn neighbours(body: &str, class: &str) -> [BTreeSet<String>; 3] {
        let text = format!(
            "Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n{body}\n)"
        );
        let cfg = ParserConfiguration::<RcStr>::default();
        let (ontology, _): (Ontology, _) = ofn::reader::read(&mut text.as_bytes(), cfg).unwrap();
        let mut kb = load(&ontology).kb;
        let Ok(Classified::Taxonomy(tax)) = classify(&mut kb) else {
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
}

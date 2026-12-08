//! Property hierarchies: the object and data property taxonomies, inverses, and the domains and
//! ranges the ontology entails (Pellet `RoleTaxonomyBuilder` and the property queries of
//! `KnowledgeBase`).
//!
//! The taxonomies are built from the prepared [`RoleBox`] closure, with Pellet's
//! `owl:topObjectProperty` / `owl:bottomObjectProperty` (and the data forms) as top and bottom.
//! As in Pellet the object taxonomy holds the inverse of every role as well, and a query reports
//! only the named members of each node: a node with none is left out, so a direct query does not
//! see through a node that holds only inverses (`r <= s-`, `s- <= t` reports no direct super of
//! `r`).
//!
//! The domain of `p` is the set of named classes that subsume `some(p, Top)`, the range that of
//! `some(p-, Top)` (Pellet `getObjectPropertyDomains`). They need the class taxonomy and a
//! subsumption test, so [`PropertyHierarchy`] is built from the classified knowledge base.

use std::collections::{BTreeSet, HashMap};

use horned_owl::model::{Build, ForIRI, IRI};

use crate::api::ClassHierarchy;
use crate::kb::rbox::RoleBox;
use crate::kb::{KnowledgeBase, BOTTOM_OBJECT_PROPERTY, TOP_OBJECT_PROPERTY};
use crate::taxonomy::builder::{PoTaxonomyBuilder, Subsumption, SubsumptionOrder, TaxonomyBuilder};
use crate::taxonomy::{NodeId, Taxonomy};
use crate::terms::{RoleExpr, RoleId, TermId};
use crate::Error;

pub use crate::kb::{BOTTOM_DATA_PROPERTY, TOP_DATA_PROPERTY};

/// An element of a property taxonomy.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Prop {
    Top,
    Bottom,
    Role(RoleExpr),
}

impl Prop {
    fn inverse(self) -> Prop {
        match self {
            Prop::Role(r) => Prop::Role(r.inverse()),
            built_in => built_in,
        }
    }
}

/// Subsumption between properties, from the role closure. `top` and `bottom` are the roles of
/// the built-in properties when the ontology mentions them. As in Pellet's `RBox` each is
/// equivalent to its own inverse.
struct RoleOrder<'a> {
    roles: &'a RoleBox,
    top: Option<RoleExpr>,
    bottom: Option<RoleExpr>,
}

impl RoleOrder<'_> {
    /// The role expressions that stand for `p`.
    fn exprs(&self, p: Prop) -> Vec<RoleExpr> {
        let built_in = match p {
            Prop::Top => self.top,
            Prop::Bottom => self.bottom,
            Prop::Role(r) => Some(r),
        };
        let both = matches!(p, Prop::Top | Prop::Bottom);
        built_in
            .into_iter()
            .flat_map(|r| [Some(r), both.then(|| r.inverse())].into_iter().flatten())
            .collect()
    }
}

impl Subsumption<Prop> for RoleOrder<'_> {
    fn is_subsumed_by(&mut self, sub: &Prop, sup: &Prop) -> bool {
        if sub == sup || *sup == Prop::Top || *sub == Prop::Bottom {
            return true;
        }
        let sups = self.exprs(*sup);
        self.exprs(*sub)
            .iter()
            .any(|&s| sups.iter().any(|&t| self.roles.is_sub_role_of(s, t)))
    }
}

/// The taxonomy of `roles`, below `owl:top...Property` and above `owl:bottom...Property`.
fn classify_roles(
    roles: &RoleBox,
    built_in: (Option<RoleId>, Option<RoleId>),
    elements: Vec<RoleExpr>,
) -> Taxonomy<Prop> {
    let order = RoleOrder {
        roles,
        top: built_in.0.map(RoleExpr::Named),
        bottom: built_in.1.map(RoleExpr::Named),
    };
    let props: Vec<Prop> = elements.into_iter().map(Prop::Role).collect();
    let mut builder = PoTaxonomyBuilder::new(
        Prop::Top,
        Prop::Bottom,
        props.clone(),
        SubsumptionOrder(order),
    );
    // The builder's searches start below top, so it never finds a role equivalent to top or
    // bottom (Pellet's `RoleTaxonomyBuilder.classify` checks these first).
    for p in &props {
        let order = builder.order_mut();
        let name = if order.0.is_subsumed_by(&Prop::Top, p) {
            Prop::Top
        } else if order.0.is_subsumed_by(p, &Prop::Bottom) {
            Prop::Bottom
        } else {
            continue;
        };
        builder.base_mut().taxonomy_mut().add_equivalent(&name, *p);
    }
    builder.classify();
    builder.taxonomy().clone()
}

/// A taxonomy of named properties (object or data), queried by IRI.
#[derive(Debug)]
pub struct PropertyTaxonomy<A: ForIRI> {
    taxonomy: Taxonomy<Prop>,
    props: HashMap<IRI<A>, Prop>,
    names: HashMap<Prop, IRI<A>>,
    /// The properties the ontology mentions, the built-in ones only if it does.
    signature: BTreeSet<IRI<A>>,
}

impl<A: ForIRI> PropertyTaxonomy<A> {
    fn new(
        taxonomy: Taxonomy<Prop>,
        named: Vec<(Prop, IRI<A>)>,
        signature: BTreeSet<IRI<A>>,
        (top, bottom): (&str, &str),
    ) -> Self {
        let build = Build::<A>::new();
        let mut named = named;
        named.push((Prop::Top, build.iri(top)));
        named.push((Prop::Bottom, build.iri(bottom)));
        PropertyTaxonomy {
            taxonomy,
            props: named.iter().map(|(p, i)| (i.clone(), *p)).collect(),
            names: named.into_iter().collect(),
            signature,
        }
    }

    /// The properties of the ontology. The top and bottom property can be queried too, but are
    /// listed only if the ontology mentions them.
    pub fn properties(&self) -> impl Iterator<Item = &IRI<A>> {
        self.signature.iter()
    }

    /// The named members of the nodes `nodes`, node by node, leaving out nodes with none.
    fn named_nodes(&self, nodes: Vec<NodeId>) -> Vec<BTreeSet<IRI<A>>> {
        nodes
            .into_iter()
            .map(|n| self.named(self.taxonomy.node(n).equivalents()))
            .filter(|set| !set.is_empty())
            .collect()
    }

    fn named(&self, props: &[Prop]) -> BTreeSet<IRI<A>> {
        props
            .iter()
            .filter_map(|p| self.names.get(p).cloned())
            .collect()
    }

    fn query(
        &self,
        property: &IRI<A>,
        f: impl FnOnce(&Taxonomy<Prop>, &Prop) -> Vec<NodeId>,
    ) -> Option<BTreeSet<IRI<A>>> {
        let p = self.props.get(property)?;
        Some(
            self.named_nodes(f(&self.taxonomy, p))
                .into_iter()
                .flatten()
                .collect(),
        )
    }

    /// The strict super properties of `property`, or only the direct ones (the nodes just above
    /// its node; a node with no named property is skipped, not looked through). `None` if
    /// `property` is not in the taxonomy.
    pub fn super_properties(&self, property: &IRI<A>, direct: bool) -> Option<BTreeSet<IRI<A>>> {
        self.query(property, |t, p| t.supers(p, direct))
    }

    /// The strict sub properties of `property`, or only the direct ones.
    pub fn sub_properties(&self, property: &IRI<A>, direct: bool) -> Option<BTreeSet<IRI<A>>> {
        self.query(property, |t, p| t.subs(p, direct))
    }

    /// The properties equivalent to `property`, not including it. Equivalent to an inverse
    /// does not count: only named properties are reported.
    pub fn equivalents(&self, property: &IRI<A>) -> Option<BTreeSet<IRI<A>>> {
        let p = self.props.get(property)?;
        Some(
            self.named(&self.taxonomy.equivalents(p).into_iter().collect::<Vec<_>>())
                .into_iter()
                .filter(|i| i != property)
                .collect(),
        )
    }

    /// The named properties equivalent to the inverse of `property` (Pellet `getInverses`).
    /// `None` if `property` is not in the taxonomy.
    pub fn inverses(&self, property: &IRI<A>) -> Option<BTreeSet<IRI<A>>> {
        let inverse = self.props.get(property)?.inverse();
        let node = self.taxonomy.node_of(&inverse)?;
        Some(self.named(self.taxonomy.node(node).equivalents()))
    }
}

/// The named classes above (`all`) and just above (`direct`) a property's domain or range.
#[derive(Debug, Default)]
struct Bounds<A: ForIRI> {
    all: BTreeSet<IRI<A>>,
    direct: BTreeSet<IRI<A>>,
}

/// The property hierarchies of an ontology, with the domains and ranges it entails.
///
/// The hierarchies come from the sub-property, equivalent, inverse and symmetric property axioms
/// (and the built-in properties) alone, not from what class axioms or assertions entail. The
/// domains and ranges use the whole ontology.
///
/// An inconsistent ontology has the hierarchies of its property axioms, but its domains and
/// ranges are [`Error::Inconsistent`], as in Pellet.
#[derive(Debug)]
pub struct PropertyHierarchy<A: ForIRI> {
    objects: PropertyTaxonomy<A>,
    data: PropertyTaxonomy<A>,
    /// `None` if the ontology is inconsistent.
    domains_and_ranges: Option<DomainsAndRanges<A>>,
}

#[derive(Debug)]
struct DomainsAndRanges<A: ForIRI> {
    domains: HashMap<IRI<A>, Bounds<A>>,
    ranges: HashMap<IRI<A>, Bounds<A>>,
}

impl<A: ForIRI> PropertyHierarchy<A> {
    /// The hierarchies of `kb`, whose classification is `classes` (`None` if inconsistent).
    pub(crate) fn new(
        kb: &mut KnowledgeBase<A>,
        classes: Option<&ClassHierarchy<A>>,
    ) -> Result<Self, Error> {
        let roles = kb.prepare_roles();
        let named: Vec<(RoleId, IRI<A>)> = kb.roles().map(|(id, iri)| (id, iri.clone())).collect();
        let data_ids: BTreeSet<RoleId> = named
            .iter()
            .map(|(id, _)| *id)
            .filter(|&id| kb.is_data_role(id))
            .collect();
        let objects = Self::taxonomy(
            &roles,
            &named,
            |id| !data_ids.contains(&id),
            true,
            (TOP_OBJECT_PROPERTY, BOTTOM_OBJECT_PROPERTY),
        );
        let data = Self::taxonomy(
            &roles,
            &named,
            |id| data_ids.contains(&id),
            false,
            (TOP_DATA_PROPERTY, BOTTOM_DATA_PROPERTY),
        );

        let domains_and_ranges = match classes {
            None => None,
            Some(classes) => {
                let mut domains = HashMap::new();
                let mut ranges = HashMap::new();
                for (id, iri) in &named {
                    let r = RoleExpr::Named(*id);
                    domains.insert(iri.clone(), bounds(kb, classes, r)?);
                    if !data_ids.contains(id) {
                        ranges.insert(iri.clone(), bounds(kb, classes, r.inverse())?);
                    }
                }
                Some(DomainsAndRanges { domains, ranges })
            }
        };
        Ok(PropertyHierarchy {
            objects,
            data,
            domains_and_ranges,
        })
    }

    /// The taxonomy of the roles `member` selects. Objects include the inverse of each role.
    fn taxonomy(
        roles: &RoleBox,
        named: &[(RoleId, IRI<A>)],
        member: impl Fn(RoleId) -> bool,
        with_inverses: bool,
        built_in_names: (&str, &str),
    ) -> PropertyTaxonomy<A> {
        let build = Build::<A>::new();
        let id_of = |iri: &str| {
            let iri = build.iri(iri);
            named.iter().find(|(_, i)| *i == iri).map(|(id, _)| *id)
        };
        let built_in = (id_of(built_in_names.0), id_of(built_in_names.1));
        let is_built_in = |id: RoleId| Some(id) == built_in.0 || Some(id) == built_in.1;
        let signature: Vec<&(RoleId, IRI<A>)> =
            named.iter().filter(|(id, _)| member(*id)).collect();
        let members: Vec<&&(RoleId, IRI<A>)> = signature
            .iter()
            .filter(|(id, _)| !is_built_in(*id))
            .collect();
        let elements = members
            .iter()
            .flat_map(|(id, _)| {
                let inverse = with_inverses.then_some(RoleExpr::Inverse(*id));
                [Some(RoleExpr::Named(*id)), inverse].into_iter().flatten()
            })
            .collect();
        let names = members
            .iter()
            .map(|(id, iri)| (Prop::Role(RoleExpr::Named(*id)), iri.clone()))
            .collect();
        PropertyTaxonomy::new(
            classify_roles(roles, built_in, elements),
            names,
            signature.iter().map(|(_, iri)| iri.clone()).collect(),
            built_in_names,
        )
    }

    /// The object property taxonomy (with `owl:topObjectProperty` and `owl:bottomObjectProperty`).
    pub fn object_properties(&self) -> &PropertyTaxonomy<A> {
        &self.objects
    }

    /// The data property taxonomy (with `owl:topDataProperty` and `owl:bottomDataProperty`).
    pub fn data_properties(&self) -> &PropertyTaxonomy<A> {
        &self.data
    }

    /// The named classes that every subject of `property` is in: the entailed superclasses of
    /// `some(property, Top)`, or only the direct ones. `None` if `property` is not in the
    /// ontology. Works for data properties too. [`Error::Inconsistent`] if the ontology is.
    pub fn domains(
        &self,
        property: &IRI<A>,
        direct: bool,
    ) -> Result<Option<BTreeSet<IRI<A>>>, Error> {
        let found = self.entailed()?.domains.get(property);
        Ok(found.map(|b| b.get(direct).clone()))
    }

    /// The named classes that every value of the object property `property` is in, as
    /// [`domains`](Self::domains).
    pub fn ranges(
        &self,
        property: &IRI<A>,
        direct: bool,
    ) -> Result<Option<BTreeSet<IRI<A>>>, Error> {
        let found = self.entailed()?.ranges.get(property);
        Ok(found.map(|b| b.get(direct).clone()))
    }

    /// The domains and ranges, which an inconsistent ontology does not have.
    fn entailed(&self) -> Result<&DomainsAndRanges<A>, Error> {
        self.domains_and_ranges.as_ref().ok_or(Error::Inconsistent)
    }
}

impl<A: ForIRI> Bounds<A> {
    fn get(&self, direct: bool) -> &BTreeSet<IRI<A>> {
        if direct {
            &self.direct
        } else {
            &self.all
        }
    }
}

/// The classes above `some(r, Top)`, as Pellet's `getObjectPropertyDomains`: its equivalents
/// when it has any and only the direct ones are wanted; otherwise its strict superclasses
/// (or the direct ones) and its equivalents.
fn bounds<A: ForIRI>(
    kb: &mut KnowledgeBase<A>,
    classes: &ClassHierarchy<A>,
    r: RoleExpr,
) -> Result<Bounds<A>, Error> {
    let taxonomy = &classes.taxonomy;
    let top = kb.terms.top();
    let expr = kb.terms.some(r, top);
    let (subsumers, minimal) = subsumers(kb, taxonomy, expr)?;
    let equivalent = {
        let mut found = None;
        for &n in &minimal {
            if kb.is_subclass_of(*taxonomy.node(n).name(), expr)? {
                found = Some(n);
            }
        }
        found
    };
    let name = |nodes: &[NodeId]| -> BTreeSet<IRI<A>> {
        nodes
            .iter()
            .flat_map(|&n| taxonomy.node(n).equivalents())
            .map(|t| classes.names[t].clone())
            .collect()
    };
    let direct: Vec<NodeId> = match equivalent {
        Some(e) => vec![e],
        None => minimal,
    };
    Ok(Bounds {
        all: name(&subsumers),
        direct: name(&direct),
    })
}

/// The nodes of `taxonomy` whose classes subsume `expr`, and the minimal ones among them.
/// The subsumers are closed upwards, so a search down from top that goes only through subsumers
/// finds them all.
fn subsumers<A: ForIRI>(
    kb: &mut KnowledgeBase<A>,
    taxonomy: &Taxonomy<TermId>,
    expr: TermId,
) -> Result<(Vec<NodeId>, Vec<NodeId>), Error> {
    let mut tested: HashMap<NodeId, bool> = HashMap::from([(taxonomy.top(), true)]);
    let mut found = vec![taxonomy.top()];
    let mut minimal = Vec::new();
    let mut i = 0;
    while i < found.len() {
        let node = found[i];
        i += 1;
        let mut has_subsumer_below = false;
        for &sub in taxonomy.node(node).subs() {
            let subsumes = match tested.get(&sub) {
                Some(&known) => known,
                None => {
                    let sup = *taxonomy.node(sub).name();
                    let result = kb.is_subclass_of(expr, sup)?;
                    tested.insert(sub, result);
                    if result {
                        found.push(sub);
                    }
                    result
                }
            };
            has_subsumer_below |= subsumes;
        }
        if !has_subsumer_below {
            minimal.push(node);
        }
    }
    Ok((found, minimal))
}

/// A kind of relation between a property and others, one section of the TSV.
#[derive(Clone, Copy)]
enum Section {
    Super { direct: bool },
    Sub { direct: bool },
    Equivalent,
    Inverse,
    Domain { direct: bool },
    Range { direct: bool },
}

use Section::*;

const DATA_SECTIONS: [(&str, Section); 7] = [
    ("sup", Super { direct: false }),
    ("dsup", Super { direct: true }),
    ("sub", Sub { direct: false }),
    ("dsub", Sub { direct: true }),
    ("eq", Equivalent),
    ("dom", Domain { direct: false }),
    ("ddom", Domain { direct: true }),
];

const OBJECT_SECTIONS: [(&str, Section); 10] = [
    ("sup", Super { direct: false }),
    ("dsup", Super { direct: true }),
    ("sub", Sub { direct: false }),
    ("dsub", Sub { direct: true }),
    ("eq", Equivalent),
    ("inv", Inverse),
    ("dom", Domain { direct: false }),
    ("ddom", Domain { direct: true }),
    ("rng", Range { direct: false }),
    ("drng", Range { direct: true }),
];

impl<A: ForIRI> PropertyHierarchy<A> {
    fn related(
        &self,
        taxonomy: &PropertyTaxonomy<A>,
        section: Section,
        p: &IRI<A>,
    ) -> Option<BTreeSet<IRI<A>>> {
        match section {
            Super { direct } => taxonomy.super_properties(p, direct),
            Sub { direct } => taxonomy.sub_properties(p, direct),
            Equivalent => taxonomy.equivalents(p),
            Inverse => taxonomy.inverses(p),
            Domain { direct } => self.domains(p, direct).ok().flatten(),
            Range { direct } => self.ranges(p, direct).ok().flatten(),
        }
    }

    /// The hierarchies as the gold standard TSV (`gold-standard/PropertyTsv.java`), for diffing
    /// with Pellet's: a line `section TAB property TAB related` for each property of the
    /// ontology and each related one. The sections are `sup`, `dsup` (strict and direct super
    /// properties), `sub`, `dsub`, `eq`, `inv`, `dom`, `ddom` (domain classes), `rng` and `drng`,
    /// prefixed `op` for object properties and `dp` for data properties (which have no `inv` or
    /// range), each sorted. If the ontology is inconsistent (`consistent TAB false`), the domain and
    /// range sections are replaced by a line `exception TAB property TAB InconsistentOntologyException`
    /// for each property, as Pellet's OWL API throws for those queries and answers the rest.
    pub fn to_tsv(&self) -> String {
        let consistent = self.domains_and_ranges.is_some();
        let mut out = format!("consistent\t{consistent}\n");
        let kinds = [
            ("op", &self.objects, &OBJECT_SECTIONS[..]),
            ("dp", &self.data, &DATA_SECTIONS[..]),
        ];
        for (prefix, taxonomy, sections) in kinds {
            for &(name, section) in sections {
                // Pellet's OWL API still answers the hierarchy queries of an inconsistent
                // ontology but throws for domains and ranges (see the `exception` lines below).
                if !consistent && matches!(section, Domain { .. } | Range { .. }) {
                    continue;
                }
                let mut lines: Vec<String> = taxonomy
                    .properties()
                    .flat_map(|p| {
                        let related = self.related(taxonomy, section, p).unwrap_or_default();
                        related
                            .into_iter()
                            .map(move |q| format!("{prefix}{name}\t{p}\t{q}\n"))
                    })
                    .collect();
                lines.sort();
                out.extend(lines);
            }
        }
        if !consistent {
            let mut lines: Vec<String> = [&self.objects, &self.data]
                .into_iter()
                .flat_map(|t| t.properties())
                .map(|p| format!("exception\t{p}\tInconsistentOntologyException\n"))
                .collect();
            lines.sort();
            out.extend(lines);
        }
        out
    }
}

//! Loader: horned-owl components to knowledge base (Pellet `PelletVisitor`).
//!
//! One pass over the ontology. Declarations and the class axioms
//! `SubClassOf`, `EquivalentClasses`, `DisjointClasses` and `DisjointUnion` are
//! loaded, as are the role and individual axioms EL needs (role hierarchy and
//! chains, transitive, reflexive and functional roles, domain and range, class and role
//! assertions, same and different individuals) and DL-safe SWRL rules (see [`crate::rules`]; one with an
//! atom the engine lacks is declined with a warning); everything else is looked up in [`coverage`], the explicit matrix
//! over every [`ComponentKind`]. A component that is not loaded is either
//! recorded as a [`LoadWarning`] or, for annotations and ontology metadata with
//! no logical content, deliberately ignored. Nothing is dropped silently.

use horned_owl::model::{
    AnnotatedComponent, Atom as SwrlAtom, ClassExpression, Component, ComponentKind, DataProperty,
    DataRange, DeclareClass, DeclareDataProperty, DeclareNamedIndividual, DeclareObjectProperty,
    ForIRI, IArgument, Individual, Kinded, Literal as OwlLiteral, ObjectPropertyExpression,
    Ontology, PropertyExpression, SubObjectPropertyExpression, IRI,
};

use std::collections::{HashMap, HashSet};

use super::abox::Assertion;
use super::rbox::RoleAxiom;
use super::{KnowledgeBase, TOP_DATA_PROPERTY, TOP_OBJECT_PROPERTY};
use crate::datatypes::{DataExpr, Value, RDFS_LITERAL, RDF_PLAIN_LITERAL, XSD_STRING};
use crate::options::{Interruption, Options, Ticker};
use crate::reasoner::Unsupported;
use crate::rules::{explain_not_usable, Arg, Atom, Rule};
use crate::tbox::Axiom;
use crate::terms::{
    DatatypeId, Facet, IndividualId, Literal, OperandOrder, RoleExpr, Term, TermId,
};

/// What the loader does with a kind of component.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Coverage {
    /// Translated into the knowledge base.
    Loaded,
    /// No logical content; skipped without a warning.
    Ignored(&'static str),
}

/// The coverage matrix: the loader's treatment of every component kind.
/// The match is exhaustive, so a new horned-owl kind fails to compile here.
pub fn coverage(kind: ComponentKind) -> Coverage {
    use ComponentKind::*;
    use Coverage::*;
    match kind {
        DeclareClass
        | DeclareObjectProperty
        | DeclareNamedIndividual
        | SubClassOf
        | EquivalentClasses
        | DisjointClasses
        | DisjointUnion
        | SubObjectPropertyOf
        | EquivalentObjectProperties
        | InverseObjectProperties
        | SymmetricObjectProperty
        | ObjectPropertyDomain
        | ObjectPropertyRange
        | ReflexiveObjectProperty
        | IrreflexiveObjectProperty
        | AsymmetricObjectProperty
        | DisjointObjectProperties
        | TransitiveObjectProperty
        | FunctionalObjectProperty
        | FunctionalDataProperty
        | InverseFunctionalObjectProperty
        | SameIndividual
        | DifferentIndividuals
        | ClassAssertion
        | ObjectPropertyAssertion
        | Rule => Loaded,

        OntologyID
        | DocIRI
        | OntologyAnnotation
        | DeclareAnnotationProperty
        | AnnotationAssertion
        | SubAnnotationPropertyOf
        | AnnotationPropertyDomain
        | AnnotationPropertyRange => Ignored("annotations do not affect reasoning"),

        // The loader sees one ontology: the caller merges the import closure first
        // (`imports::load_with_imports`), as Pellet's OWL API loader does, so the
        // gate checks the imported axioms and the Import component carries nothing more.
        Import => Ignored("imports are resolved before loading; the closure is merged"),

        // A declaration carries no logical content. Pellet's isEL accepts a declared datatype,
        // and a declared data property only sets its `datatype` flag, which sends Pellet to the
        // tableau; that gives the same answers as EL saturation when no data restriction or
        // data axiom occurs. The gate still declines those axioms.
        DeclareDatatype => Ignored("a declared datatype has no logical content"),
        DeclareDataProperty
        | SubDataPropertyOf
        | EquivalentDataProperties
        | DisjointDataProperties
        | DataPropertyDomain
        | DataPropertyRange
        | DataPropertyAssertion
        | NegativeDataPropertyAssertion
        | NegativeObjectPropertyAssertion
        | HasKey
        | DatatypeDefinition => Loaded,
    }
}

/// A component that was not (fully) loaded, and why.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoadWarning {
    pub kind: ComponentKind,
    pub message: String,
}

/// The result of loading: the knowledge base and what was left out.
#[derive(Debug)]
pub struct Loaded<A: ForIRI> {
    pub kb: KnowledgeBase<A>,
    pub warnings: Vec<LoadWarning>,
}

impl<A: ForIRI> Loaded<A> {
    /// The knowledge base set up with `options`, or [`Unsupported`] if the loader left anything
    /// out.
    pub fn into_kb(self, options: Options) -> Result<KnowledgeBase<A>, Unsupported> {
        let mut kb = self.complete()?;
        kb.set_options(options);
        Ok(kb)
    }

    /// The knowledge base as loaded, or [`Unsupported`] if the loader left anything out.
    fn complete(self) -> Result<KnowledgeBase<A>, Unsupported> {
        match self.warnings.first() {
            Some(w) => Err(Unsupported::new(format!("{:?}: {}", w.kind, w.message))),
            None => Ok(self.kb),
        }
    }
}

/// The term of `class` in `kb`, registering any names it uses; `Err` names what is not
/// supported (data ranges, for now). For queries on a loaded knowledge base.
pub fn class_term<A: ForIRI>(
    kb: &mut KnowledgeBase<A>,
    class: &ClassExpression<A>,
) -> Result<TermId, String> {
    let mut loader = Loader::new(std::mem::take(kb));
    let term = loader.class_expression(class);
    *kb = loader.kb;
    term
}

/// Load `ontology` into a fresh knowledge base.
pub fn load<A: ForIRI, O: Ontology<A>>(ontology: &O) -> Loaded<A> {
    load_with(ontology, OperandOrder::default())
}

/// [`load`] with the operands of `and` and `or` in `order`.
pub fn load_with<A: ForIRI, O: Ontology<A>>(ontology: &O, order: OperandOrder) -> Loaded<A> {
    let options = Options {
        operand_order: order,
        ..Options::default()
    };
    load_controlled(ontology, options).expect("the default options never interrupt")
}

/// The knowledge base of `ontology` set up with `options`, which also stop the loading (the
/// timeout, the interrupt, the monitor), or [`Unsupported`] if the loader left anything out.
/// The clock of the timeout starts here, so it includes the loading.
pub fn load_kb<A: ForIRI, O: Ontology<A>>(
    ontology: &O,
    options: &Options,
) -> Result<KnowledgeBase<A>, Unsupported> {
    load_controlled(ontology, options.clone())?.complete()
}

/// [`load_with`] using `options`, which are those of the new knowledge base too.
fn load_controlled<A: ForIRI, O: Ontology<A>>(
    ontology: &O,
    options: Options,
) -> Result<Loaded<A>, Interruption> {
    let mut kb = KnowledgeBase::new();
    kb.terms.set_operand_order(options.operand_order);
    kb.set_options(options);
    let mut loader = Loader::new(kb);
    // An ontology is a set, so its iteration order is hash order and differs from run to run.
    // Term ids are handed out in order of first appearance and some results (role chain prefix
    // reuse) depend on them, so load in a fixed order.
    let components = source_order(ontology);
    loader.kb.control().check()?;
    loader.define_datatypes(&components);
    for (source, ac) in components.into_iter().enumerate() {
        loader.ticker.tick(loader.kb.control())?;
        loader.component(source as u32, ac);
    }
    for (source, key) in std::mem::take(&mut loader.data_keys) {
        loader.kb.control().check()?;
        let before = loader.kb.axiom_counts();
        loader.expand_data_key(&key);
        loader.kb.record_origins(before, source);
    }
    loader.kb.loaded_terms = Some(loader.kb.terms.len());
    Ok(Loaded {
        kb: loader.kb,
        warnings: loader.warnings,
    })
}

/// The components of `ontology` in the order [`load`] reads them. A tracing run names the
/// axioms behind a conclusion by their position in this list.
pub fn source_order<A: ForIRI, O: Ontology<A>>(ontology: &O) -> Vec<&AnnotatedComponent<A>> {
    let mut components: Vec<_> = ontology.iter().collect();
    components.sort();
    components
}

/// A data restriction over `owl:topDataProperty`.
#[derive(Clone, Copy)]
enum TopRestriction {
    Some,
    All,
    Min(u32),
    Max(u32),
}

fn is_top_data<A: ForIRI>(dp: &DataProperty<A>) -> bool {
    dp.0.as_ref() == TOP_DATA_PROPERTY
}

struct Loader<A: ForIRI> {
    kb: KnowledgeBase<A>,
    warnings: Vec<LoadWarning>,
    /// The component being loaded used `owl:topDataProperty`.
    top_data_property: bool,
    /// The class expression being translated is only in a positive position (the super-class of
    /// a `SubClassOf`, not under a complement or a maximum cardinality).
    positive: bool,
    /// The datatypes a `DatatypeDefinition` is being given, which others' definitions may use
    /// before they have one.
    being_defined: HashSet<DatatypeId>,
    /// Keys over data properties, for the component being loaded, then with its source index
    /// until the assertions are all loaded.
    pending_keys: Vec<Key>,
    data_keys: Vec<(u32, Key)>,
    /// The data ranges in the ontology, each with the property it restricts, or `None` for a
    /// datatype definition. Their literals are values an individual can be forced to have.
    restricting_ranges: Vec<(Option<RoleExpr>, TermId)>,
    /// Paces the looks at the control while loading.
    ticker: Ticker,
}

/// The most literal combinations a key over data properties is expanded for.
const MAX_KEY_COMBINATIONS: usize = 10_000;

/// A `HasKey` axiom.
struct Key {
    class: TermId,
    object_roles: Vec<RoleExpr>,
    data_roles: Vec<RoleExpr>,
}

impl Key {
    /// The rule `C(x), C(y), r(x, z), r(y, z), .. -> sameAs(x, y)`, with, for each class in
    /// `has` (`some(dp, literal)`), that class of both `x` and `y`.
    fn rule(&self, has: &[TermId]) -> Rule {
        let (x, y) = (Arg::Var(0), Arg::Var(1));
        let mut body = Vec::new();
        for (i, &role) in self.object_roles.iter().enumerate() {
            let z = Arg::Var(2 + i);
            body.push(Atom::Role {
                role,
                from: x,
                to: z,
            });
            body.push(Atom::Role {
                role,
                from: y,
                to: z,
            });
        }
        for class in std::iter::once(&self.class).chain(has) {
            body.push(Atom::Class {
                class: *class,
                arg: x,
            });
            body.push(Atom::Class {
                class: *class,
                arg: y,
            });
        }
        Rule {
            body,
            head: vec![Atom::Same(x, y)],
            vars: 2 + self.object_roles.len(),
        }
    }
}

impl<A: ForIRI> Loader<A> {
    fn new(kb: KnowledgeBase<A>) -> Self {
        Loader {
            kb,
            warnings: Vec::new(),
            top_data_property: false,
            positive: false,
            being_defined: HashSet::new(),
            pending_keys: Vec::new(),
            data_keys: Vec::new(),
            restricting_ranges: Vec::new(),
            ticker: Ticker::default(),
        }
    }

    fn warn(&mut self, kind: ComponentKind, message: impl Into<String>) {
        self.warnings.push(LoadWarning {
            kind,
            message: message.into(),
        });
    }

    /// Give the datatypes of the `DatatypeDefinition` axioms their definitions (Pellet
    /// `addDatatypeDefinition`). They come first and in any order, since a definition may name
    /// the datatypes of the others, which the datatype reasoner expands when it uses them. A
    /// datatype that is already core, or defined twice, or whose range cannot be evaluated
    /// (an unsupported facet, a cycle) is warned about and stays undefined.
    fn define_datatypes(&mut self, components: &[&AnnotatedComponent<A>]) {
        let definitions: Vec<_> = components
            .iter()
            .filter_map(|ac| match &ac.component {
                Component::DatatypeDefinition(d) => Some(d),
                _ => None,
            })
            .collect();
        let kind = ComponentKind::DatatypeDefinition;
        for d in &definitions {
            let iri = d.kind.0.as_ref();
            if self.kb.datatypes.lookup(iri).is_some() {
                self.warn(
                    kind,
                    format!("datatype {iri} is defined more than once, or is built in"),
                );
            } else {
                let id = self.kb.datatypes.declare(iri);
                self.being_defined.insert(id);
            }
        }
        let mut defined = Vec::new();
        for d in definitions {
            let Some(id) = self.kb.datatypes.lookup(d.kind.0.as_ref()) else {
                continue;
            };
            if !self.being_defined.contains(&id) || self.kb.datatypes.is_defined(id) {
                continue;
            }
            let expr = self.data_range_term(&d.range).and_then(|t| {
                self.restricting_ranges.push((None, t));
                DataExpr::from_term(&self.kb.terms, t).map_err(|e| e.to_string())
            });
            match expr {
                Ok(expr) if expr != DataExpr::Named(id) => {
                    self.kb.datatypes.define(id, expr);
                    defined.push((id, d.kind.0.to_string()));
                }
                Ok(_) => self.warn(kind, format!("datatype {} is defined as itself", d.kind.0)),
                Err(why) => self.warn(kind, why),
            }
        }
        self.being_defined.clear();
        // Not EL: the gate declines what has data content.
        self.kb.has_data_restrictions |= !defined.is_empty();
        // Evaluate each once, so a cycle or a facet that does not apply is found here.
        for (id, iri) in defined {
            if let Err(e) = self.kb.datatypes.is_satisfiable(&[DataExpr::Named(id)]) {
                self.warn(kind, format!("datatype {iri} is not supported: {e}"));
            }
        }
    }

    /// Warn that an axiom is left out, and why.
    fn skip(&mut self, kind: ComponentKind, why: String) {
        self.warn(kind, format!("axiom skipped: {why}"));
    }

    fn component(&mut self, source: u32, ac: &AnnotatedComponent<A>) {
        let before = self.kb.axiom_counts();
        self.load_component(ac);
        self.kb.record_origins(before, source);
        let keys = self.pending_keys.drain(..).map(|k| (source, k));
        self.data_keys.extend(keys);
        // It relates every individual to every literal, which no finite set of edges does.
        if std::mem::take(&mut self.top_data_property) {
            self.warn(ac.component.kind(), "owl:topDataProperty is not supported");
        }
    }

    fn load_component(&mut self, ac: &AnnotatedComponent<A>) {
        let kind = ac.component.kind();
        match &ac.component {
            Component::DeclareClass(DeclareClass(c)) => {
                if !(c.is_thing() || c.is_nothing()) {
                    self.kb.class(&c.0);
                }
            }
            Component::DeclareObjectProperty(DeclareObjectProperty(p)) => {
                self.kb.role(&p.0);
            }
            // A declaration has no logical content; it types the role for the property taxonomy
            // and, unlike an axiom, leaves the expressivity alone (`el-data-property-decls`).
            Component::DeclareDataProperty(DeclareDataProperty(p)) => {
                let id = self.kb.role(&p.0);
                self.kb.declared_data_roles.insert(id);
            }
            // Data properties are roles over unconstrained literals (see `data_role`), so their
            // hierarchy is the object role machinery.
            Component::SubDataPropertyOf(ax) => {
                // Everything is below the top data property.
                if ax.sup.0.as_ref() == TOP_DATA_PROPERTY {
                    self.data_property(&ax.sub);
                    return;
                }
                let (sub, sup) = (self.data_property(&ax.sub), self.data_property(&ax.sup));
                self.kb.rbox.add(RoleAxiom::SubRole { sub, sup });
            }
            Component::EquivalentDataProperties(dps) => {
                let rs: Vec<_> = dps.0.iter().map(|p| self.data_property(p)).collect();
                for pair in rs.windows(2) {
                    self.kb
                        .rbox
                        .add(RoleAxiom::EquivalentRoles(pair[0], pair[1]));
                }
            }
            // Every individual is in the domain of the top data property.
            Component::DataPropertyDomain(ax) if is_top_data(&ax.dp) => {
                if let Some(ts) = self.terms(kind, [&ax.ce]) {
                    let sub = self.kb.terms.top();
                    self.kb.tbox.add(Axiom::SubClassOf { sub, sup: ts[0] });
                    self.kb.has_data_restrictions = true;
                }
            }
            Component::DataPropertyRange(ax) if is_top_data(&ax.dp) => {
                match self.top_data_restriction(TopRestriction::All, &ax.dr) {
                    Ok(holds) if holds == self.kb.terms.top() => {}
                    Ok(_) => self.top_data_contradiction(),
                    Err(why) => self.skip(kind, why),
                }
            }
            // It relates every individual to every literal: there are two for each.
            Component::FunctionalDataProperty(p) if is_top_data(&p.0) => {
                self.top_data_contradiction();
            }
            Component::DataPropertyAssertion(ax) if is_top_data(&ax.dp) => {
                if let Err(why) = self.data_value(&ax.to) {
                    self.skip(kind, why);
                }
            }
            Component::NegativeDataPropertyAssertion(ax) if is_top_data(&ax.dp) => {
                match self.data_value(&ax.to) {
                    Ok(_) => self.top_data_contradiction(),
                    Err(why) => self.skip(kind, why),
                }
            }
            Component::DataPropertyDomain(ax) => {
                let role = self.data_property(&ax.dp);
                if let Some(ts) = self.terms(kind, [&ax.ce]) {
                    self.kb.rbox.add(RoleAxiom::Domain { role, class: ts[0] });
                }
            }
            Component::DataPropertyRange(ax) => {
                let role = self.data_property(&ax.dp);
                match self.data_range(&ax.dr) {
                    Ok(class) => {
                        self.restricting_ranges.push((Some(role), class));
                        self.kb.rbox.add(RoleAxiom::Range { role, class });
                    }
                    Err(why) => self.skip(kind, why),
                }
            }
            Component::DataPropertyAssertion(ax) => {
                let role = self.data_property(&ax.dp);
                let from = self.kb.individual(&ax.from);
                match self.data_value(&ax.to) {
                    Ok(value) => self.kb.abox.add(Assertion::Data { role, from, value }),
                    Err(why) => self.skip(kind, why),
                }
            }
            // `from : not(some(p, {value}))`, as Pellet adds it.
            Component::NegativeDataPropertyAssertion(ax) => {
                let role = self.data_property(&ax.dp);
                let individual = self.kb.individual(&ax.from);
                match self.data_value(&ax.to) {
                    Ok(value) => {
                        let has = self.kb.terms.some(role, value);
                        let class = self.kb.terms.not(has);
                        self.kb.abox.add(Assertion::Class { individual, class });
                    }
                    Err(why) => self.skip(kind, why),
                }
            }
            Component::SubAnnotationPropertyOf(_) => self.kb.has_annotation_hierarchy = true,
            Component::DeclareNamedIndividual(DeclareNamedIndividual(i)) => {
                self.kb.individual(&Individual::Named(i.clone()));
            }
            Component::SubClassOf(ax) => {
                let sub = self.terms(kind, [&ax.sub]);
                self.positive = true;
                let sup = self.terms(kind, [&ax.sup]);
                self.positive = false;
                if let (Some(sub), Some(sup)) = (sub, sup) {
                    self.kb.tbox.add(Axiom::SubClassOf {
                        sub: sub[0],
                        sup: sup[0],
                    });
                }
            }
            Component::EquivalentClasses(ces) => {
                if let Some(mut ts) = self.terms(kind, &ces.0) {
                    // `PelletVisitor`: the operands sorted (by `Terms::sort_operands`), the first against each other.
                    self.kb.terms.sort_operands(&mut ts);
                    ts.dedup();
                    for &other in ts.iter().skip(1) {
                        self.kb.tbox.add(Axiom::EquivalentClasses(ts[0], other));
                    }
                }
            }
            Component::DisjointClasses(ces) => {
                if let Some(mut ts) = self.disjoint_operands(kind, &ces.0) {
                    // A single distinct operand is disjoint with itself, so unsatisfiable (as in
                    // Pellet): the axiom is then a pair of that operand with itself.
                    if ts.len() == 1 && ces.0.len() > 1 {
                        ts.push(ts[0]);
                    }
                    self.add_disjoint(ts);
                }
            }
            // Pellet: C = or(C1..Cn) plus pairwise disjoint C1..Cn.
            Component::DisjointUnion(ax) => {
                let named = ClassExpression::Class(ax.0.clone());
                if let Some(mut ts) = self.terms(kind, ax.1.iter().chain([&named])) {
                    let c = ts.pop().expect("the named class was appended");
                    let union = self.kb.terms.or(ts.iter().copied());
                    self.kb.tbox.add(Axiom::EquivalentClasses(c, union));
                    let distinct = self.distinct_operands(&ax.1, &ts);
                    self.add_disjoint(distinct);
                }
            }
            Component::SubObjectPropertyOf(ax) => {
                let sup = self.super_role_expr(&ax.sup);
                let axiom = match &ax.sub {
                    SubObjectPropertyExpression::ObjectPropertyExpression(r) => {
                        RoleAxiom::SubRole {
                            sub: self.role_expr(r),
                            sup,
                        }
                    }
                    SubObjectPropertyExpression::ObjectPropertyChain(rs) => {
                        let chain: Vec<_> = rs.iter().map(|r| self.role_expr(r)).collect();
                        match chain.len() {
                            // OWL requires at least two; be lenient with degenerate input.
                            0 => return self.warn(kind, "axiom skipped: empty role chain"),
                            1 => RoleAxiom::SubRole { sub: chain[0], sup },
                            _ => RoleAxiom::SubRoleChain { chain, sup },
                        }
                    }
                };
                self.kb.rbox.add(axiom);
            }
            Component::EquivalentObjectProperties(rs) => {
                let rs: Vec<_> = rs.0.iter().map(|r| self.role_expr(r)).collect();
                for pair in rs.windows(2) {
                    self.kb
                        .rbox
                        .add(RoleAxiom::EquivalentRoles(pair[0], pair[1]));
                }
            }
            // `r` is the inverse of `s`: they are equivalent to each other's inverse.
            Component::InverseObjectProperties(ax) => {
                self.kb.top_in_use |= [&ax.0 .0, &ax.1 .0]
                    .iter()
                    .any(|p| p.as_ref() == TOP_OBJECT_PROPERTY);
                let (r, s) = (self.kb.role(&ax.0 .0), self.kb.role(&ax.1 .0));
                self.kb.rbox.add(RoleAxiom::EquivalentRoles(
                    RoleExpr::Named(r),
                    RoleExpr::Inverse(s),
                ));
            }
            Component::SymmetricObjectProperty(r) => {
                let role = self.role_expr(&r.0);
                self.kb
                    .rbox
                    .add(RoleAxiom::EquivalentRoles(role, role.inverse()));
            }
            Component::TransitiveObjectProperty(r) => {
                let role = self.role_expr(&r.0);
                self.kb.rbox.add(RoleAxiom::Transitive(role));
            }
            Component::FunctionalObjectProperty(r) => {
                let role = self.role_expr(&r.0);
                self.kb.rbox.add(RoleAxiom::Functional(role));
            }
            // A data property is a role over unconstrained literal nodes (see `data_role`).
            Component::FunctionalDataProperty(p) => {
                let role = self.data_property(&p.0);
                self.kb.rbox.add(RoleAxiom::Functional(role));
            }
            Component::InverseFunctionalObjectProperty(r) => {
                let role = self.role_expr(&r.0);
                self.kb.rbox.add(RoleAxiom::Functional(role.inverse()));
            }
            Component::ReflexiveObjectProperty(r) => {
                let role = self.role_expr(&r.0);
                self.kb.rbox.add(RoleAxiom::Reflexive(role));
            }
            Component::IrreflexiveObjectProperty(r) => {
                let role = self.role_expr(&r.0);
                self.kb.rbox.add(RoleAxiom::Irreflexive(role));
            }
            Component::AsymmetricObjectProperty(r) => {
                let role = self.role_expr(&r.0);
                self.kb.rbox.add(RoleAxiom::Asymmetric(role));
            }
            Component::DisjointObjectProperties(ax) => {
                let rs: Vec<RoleExpr> = ax.0.iter().map(|r| self.role_expr(r)).collect();
                self.disjoint_roles(&rs);
            }
            // Over unconstrained literals (see `data_role`) disjoint data properties are
            // disjoint roles: two roles clash on a pair of the same node and literal.
            Component::DisjointDataProperties(ax) => {
                let rs: Vec<RoleExpr> = ax.0.iter().map(|p| self.data_property(p)).collect();
                self.disjoint_roles(&rs);
            }
            Component::ObjectPropertyDomain(ax) => {
                let role = self.role_expr(&ax.ope);
                if let Some(ts) = self.terms(kind, [&ax.ce]) {
                    // The domain of `r-` is the range of `r` (as in Pellet's `RBox`), so no
                    // inverse role carries a domain or range and the EL gate accepts it.
                    self.kb.rbox.add(if role.is_inverse() {
                        RoleAxiom::Range {
                            role: role.inverse(),
                            class: ts[0],
                        }
                    } else {
                        RoleAxiom::Domain { role, class: ts[0] }
                    });
                }
            }
            Component::ObjectPropertyRange(ax) => {
                let role = self.role_expr(&ax.ope);
                if let Some(ts) = self.terms(kind, [&ax.ce]) {
                    self.kb.rbox.add(if role.is_inverse() {
                        RoleAxiom::Domain {
                            role: role.inverse(),
                            class: ts[0],
                        }
                    } else {
                        RoleAxiom::Range { role, class: ts[0] }
                    });
                }
            }
            Component::ClassAssertion(ax) => {
                let individual = self.kb.individual(&ax.i);
                if let Some(ts) = self.terms(kind, [&ax.ce]) {
                    self.kb.abox.add(Assertion::Class {
                        individual,
                        class: ts[0],
                    });
                }
            }
            Component::ObjectPropertyAssertion(ax) => {
                let role = self.role_expr(&ax.ope);
                let (from, to) = (self.kb.individual(&ax.from), self.kb.individual(&ax.to));
                self.kb.abox.add(Assertion::Role { role, from, to });
            }
            Component::SameIndividual(inds) => {
                let ids = self.individuals(&inds.0);
                for pair in ids.windows(2) {
                    self.kb.abox.add(Assertion::Same(pair[0], pair[1]));
                }
            }
            Component::DifferentIndividuals(inds) => {
                // OWL API (so Pellet's gold standard) keeps the individuals as a set:
                // `DifferentIndividuals(a a)` is `DifferentIndividuals(a)` and says nothing.
                let mut ids = self.individuals(&inds.0);
                let mut seen = HashSet::new();
                ids.retain(|id| seen.insert(*id));
                if ids.len() >= 2 {
                    self.kb.abox.add(Assertion::Different(ids));
                }
            }
            Component::Rule(rule) => self.rule(&rule.head, &rule.body),
            // `s : not(some(r, {o}))`, as Pellet's `addNegatedPropertyValue` adds it.
            Component::NegativeObjectPropertyAssertion(ax) => {
                let role = self.role_expr(&ax.ope);
                let individual = self.kb.individual(&ax.from);
                let value = self.nominal(&ax.to);
                let has = self.kb.terms.some(role, value);
                let class = self.kb.terms.not(has);
                self.kb.abox.add(Assertion::Class { individual, class });
            }
            Component::HasKey(ax) => self.has_key(&ax.ce, &ax.vpe),
            // Given before all the other components (`define_datatypes`).
            Component::DatatypeDefinition(_) => {}
            _ => match coverage(kind) {
                Coverage::Ignored(_) => {}
                Coverage::Loaded => unreachable!("{kind:?} is marked Loaded but has no arm"),
            },
        }
    }

    /// A DL-safe rule (Pellet `PelletVisitor.visit(SWRLRule)`). A rule with an atom or a
    /// variable the engine does not handle is recorded as unsupported, with a warning.
    fn rule(&mut self, head: &[SwrlAtom<A>], body: &[SwrlAtom<A>]) {
        let mut vars: Vec<IRI<A>> = Vec::new();
        let translated = (|| {
            let mut atoms = |list: &[SwrlAtom<A>]| -> Result<Vec<Atom>, String> {
                list.iter().map(|a| self.rule_atom(a, &mut vars)).collect()
            };
            let body = atoms(body)?;
            Ok::<_, String>((body, atoms(head)?))
        })();
        let rule = translated.map(|(body, head)| Rule {
            body,
            head,
            vars: vars.len(),
        });
        self.add_rule(rule);
    }

    /// `HasKey(C p1 .. pn)` as Pellet's `KnowledgeBase.addKey` makes it: the DL-safe rule
    /// `C(x), C(y), p1(x, z1), p1(y, z1), .. -> sameAs(x, y)`, so keys apply to named
    /// individuals only. The rule engine has no data atoms, so a data property in the key is
    /// put off until every assertion is loaded ([`Self::expand_data_key`]).
    fn has_key(&mut self, ce: &ClassExpression<A>, properties: &[PropertyExpression<A>]) {
        let class = match self.class_expression(ce) {
            Ok(class) => class,
            Err(why) => return self.add_rule(Err(why)),
        };
        let mut key = Key {
            class,
            object_roles: Vec::new(),
            data_roles: Vec::new(),
        };
        for property in properties {
            match property {
                PropertyExpression::ObjectPropertyExpression(ope) => {
                    key.object_roles.push(self.role_expr(ope))
                }
                PropertyExpression::DataProperty(dp) => key.data_roles.push(self.data_property(dp)),
                PropertyExpression::AnnotationProperty(_) => {}
            }
        }
        if key.data_roles.is_empty() {
            self.add_rule(Ok(key.rule(&[])));
        } else {
            self.pending_keys.push(key);
        }
    }

    /// The rules of a key with data properties, once the whole ontology is loaded: the key rule
    /// for each combination of the values two individuals may have in common. Those are the
    /// values asserted of two individuals, the literals named by the data ranges, which an
    /// individual may have without an assertion (`DataHasValue`, `DataOneOf`), and the values
    /// of the small finite ranges those ranges combine into (`[>= 0, <= 0]`, `xsd:boolean`;
    /// [`DatatypeReasoner::few_values`]). A rule's `some(p, value)` atom is a complex class, so
    /// the tableau decides it for every pair of individuals that may have the value, asserted or
    /// not (`Completion::does_without_data_value` drops the others).
    /// Literals are compared by value (TASK-222), so `"1"^^xsd:int`, `"01"^^xsd:integer` and
    /// `"1.0"^^xsd:decimal` are one value (Pellet takes the last as another,
    /// docs/deviations.md).
    fn expand_data_key(&mut self, key: &Key) {
        // The candidate values for each data property, first without those of the finite ranges.
        let mut named = Vec::with_capacity(key.data_roles.len());
        let mut all = Vec::with_capacity(key.data_roles.len());
        for &role in &key.data_roles {
            // A value over a sub-property is a value over the key's property.
            let below = self.reachable_roles(HashSet::from([role]), false);
            // Keyed by value, so `"1"^^xsd:int` and `"1"^^xsd:integer` are one value; the
            // first term seen stands for it. With each, who it is asserted of.
            let mut holders: HashMap<Value, (TermId, HashSet<IndividualId>)> = HashMap::new();
            for a in self.kb.abox.iter() {
                if let Assertion::Data {
                    role: r,
                    from,
                    value,
                } = a
                {
                    if below.contains(r) {
                        let key = self.literal_value(*value);
                        holders
                            .entry(key)
                            .or_insert_with(|| (*value, HashSet::new()))
                            .1
                            .insert(*from);
                    }
                }
            }
            let (literals, ranges) = self.forcible_ranges(below);
            let mut forcible = HashSet::new();
            for term in literals {
                let value = self.literal_value(term);
                holders
                    .entry(value.clone())
                    .or_insert_with(|| (term, HashSet::new()));
                forcible.insert(value);
            }
            let sorted = |holders: &HashMap<Value, (TermId, HashSet<IndividualId>)>,
                          forcible: &HashSet<Value>| {
                let mut values: Vec<TermId> = holders
                    .iter()
                    .filter(|(value, (_, from))| from.len() > 1 || forcible.contains(value))
                    .map(|(_, &(term, _))| term)
                    .collect();
                values.sort();
                values
            };
            named.push(sorted(&holders, &forcible));
            for literal in self.kb.datatypes.few_values(&ranges) {
                let term = self.kb.terms.data_value(literal);
                let value = self.literal_value(term);
                holders
                    .entry(value.clone())
                    .or_insert_with(|| (term, HashSet::new()));
                forcible.insert(value);
            }
            all.push(sorted(&holders, &forcible));
        }
        // Saturating: sixteen properties of sixteen values each are already 2^64.
        let count = |candidates: &[Vec<TermId>]| {
            candidates
                .iter()
                .fold(1usize, |product, v| product.saturating_mul(v.len()))
        };
        // The values of finite ranges are left out rather than have the key declined.
        let with_finite = count(&all);
        let candidates = if with_finite <= MAX_KEY_COMBINATIONS {
            all
        } else {
            named
        };
        let combinations = count(&candidates);
        if combinations > MAX_KEY_COMBINATIONS {
            return self.decline_rule(format!(
                "a key over data properties with {combinations} candidate value combinations (more than {MAX_KEY_COMBINATIONS})"
            ));
        }
        if with_finite > MAX_KEY_COMBINATIONS {
            self.kb.rules.add_incomplete(format!(
                "a key over data properties leaves out the values of finite ranges, which make {with_finite} candidate value combinations (more than {MAX_KEY_COMBINATIONS}): individuals those ranges force to share a value are not found"
            ));
        }
        let mut chosen: Vec<Vec<TermId>> = vec![Vec::new()];
        for values in &candidates {
            chosen = chosen
                .into_iter()
                .flat_map(|c| {
                    values.iter().map(move |&v| {
                        let mut c = c.clone();
                        c.push(v);
                        c
                    })
                })
                .collect();
        }
        for values in chosen {
            let has: Vec<TermId> = key
                .data_roles
                .iter()
                .zip(values)
                .map(|(&role, v)| self.kb.terms.some(role, v))
                .collect();
            self.add_rule(Ok(key.rule(&has)));
        }
    }

    /// The literal terms and the datatypes and restrictions of the data ranges on the
    /// properties connected to `roles` in the hierarchy, upwards or downwards (a functional
    /// super-property makes the values of two of its sub-properties one), and of the datatype
    /// definitions.
    fn forcible_ranges(&self, roles: HashSet<RoleExpr>) -> (Vec<TermId>, Vec<DataExpr>) {
        let connected = self.reachable_roles(roles, true);
        let mut pending: Vec<TermId> = self
            .restricting_ranges
            .iter()
            .filter(|(role, _)| role.is_none_or(|r| connected.contains(&r)))
            .map(|&(_, range)| range)
            .collect();
        let mut literals = Vec::new();
        let mut ranges = Vec::new();
        while let Some(t) = pending.pop() {
            match self.kb.terms.get(t) {
                Term::DataValue(_) => literals.push(t),
                Term::Datatype(_) | Term::RestrictedDatatype(..) => ranges.push(t),
                Term::Not(operand) => pending.push(*operand),
                Term::And(operands) | Term::Or(operands) => pending.extend(operands.iter()),
                _ => {}
            }
        }
        ranges.sort();
        ranges.dedup();
        let ranges = ranges
            .into_iter()
            .map(|t| DataExpr::from_term(&self.kb.terms, t).expect("a data range term"))
            .collect();
        (literals, ranges)
    }

    /// `roles` and every role below one of them in the hierarchy (told sub-role and equivalence
    /// axioms), and with `upwards` every role above too, so the whole connected component.
    fn reachable_roles(&self, roles: HashSet<RoleExpr>, upwards: bool) -> HashSet<RoleExpr> {
        let mut reached = roles;
        loop {
            let size = reached.len();
            for axiom in self.kb.rbox.iter() {
                match axiom {
                    RoleAxiom::SubRole { sub, sup } => {
                        if reached.contains(sup) {
                            reached.insert(*sub);
                        }
                        if upwards && reached.contains(sub) {
                            reached.insert(*sup);
                        }
                    }
                    RoleAxiom::EquivalentRoles(a, b) => {
                        if reached.contains(a) {
                            reached.insert(*b);
                        } else if reached.contains(b) {
                            reached.insert(*a);
                        }
                    }
                    _ => {}
                }
            }
            if reached.len() == size {
                return reached;
            }
        }
    }

    /// The value of the literal term `term`; a literal the datatype reasoner rejects is its own value.
    fn literal_value(&self, term: TermId) -> Value {
        let Term::DataValue(literal) = self.kb.terms.get(term) else {
            unreachable!("a data assertion's value is a literal term")
        };
        self.kb
            .datatypes
            .value(literal)
            .unwrap_or_else(|_| Value::Opaque(literal.clone()))
    }

    fn add_rule(&mut self, rule: Result<Rule, String>) {
        match rule {
            Ok(rule) => match explain_not_usable(&rule) {
                None => self.kb.rules.add(rule),
                Some(why) => self.kb.rules.add_ignored(why),
            },
            Err(why) => self.decline_rule(why),
        }
    }

    fn decline_rule(&mut self, why: String) {
        self.warn(ComponentKind::Rule, format!("rule declined: {why}"));
        self.kb.rules.add_unsupported(why);
    }

    fn rule_atom(&mut self, atom: &SwrlAtom<A>, vars: &mut Vec<IRI<A>>) -> Result<Atom, String> {
        let mut arg = |a: &IArgument<A>, kb: &mut KnowledgeBase<A>| match a {
            IArgument::Individual(i) => Arg::Individual(kb.individual(i)),
            IArgument::Variable(v) => {
                let n = vars.iter().position(|w| *w == v.0).unwrap_or_else(|| {
                    vars.push(v.0.clone());
                    vars.len() - 1
                });
                Arg::Var(n)
            }
        };
        Ok(match atom {
            SwrlAtom::ClassAtom { pred, arg: a } => {
                let class = self.class_expression(pred)?;
                Atom::Class {
                    class,
                    arg: arg(a, &mut self.kb),
                }
            }
            SwrlAtom::ObjectPropertyAtom { pred, args } => Atom::Role {
                role: self.role_expr(pred),
                from: arg(&args.0, &mut self.kb),
                to: arg(&args.1, &mut self.kb),
            },
            SwrlAtom::SameIndividualAtom(a, b) => {
                Atom::Same(arg(a, &mut self.kb), arg(b, &mut self.kb))
            }
            SwrlAtom::DifferentIndividualsAtom(a, b) => {
                Atom::Different(arg(a, &mut self.kb), arg(b, &mut self.kb))
            }
            SwrlAtom::DataPropertyAtom { .. } => {
                return Err("data property atoms need the datatype reasoner in rules".into())
            }
            SwrlAtom::DataRangeAtom { .. } => {
                return Err("data range atoms need the datatype reasoner in rules".into())
            }
            SwrlAtom::BuiltInAtom { pred, .. } => {
                return Err(format!("built-in atom {pred:?} is not supported"))
            }
        })
    }

    /// The terms of `ces` that differ as OWL class expressions (Pellet sees the operands of a
    /// disjointness axiom as a set of them), each once. Two operands that normalise to the same
    /// term, such as `A` and `not(not(A))`, stay two: they are disjoint, so unsatisfiable. `ts`
    /// are the terms of `ces`, in order.
    fn distinct_operands(&self, ces: &[ClassExpression<A>], ts: &[TermId]) -> Vec<TermId> {
        // `or(A C)` and `or(C A)` are one OWL class expression, but not equal as written: compare
        // unions and intersections by their term.
        #[derive(PartialEq, Eq, Hash)]
        enum Key<'c, A: ForIRI> {
            Term(TermId),
            Written(&'c ClassExpression<A>),
        }
        let mut seen = HashSet::new();
        ces.iter()
            .zip(ts)
            .filter(|(ce, &t)| {
                seen.insert(match ce {
                    ClassExpression::ObjectUnionOf(_)
                    | ClassExpression::ObjectIntersectionOf(_) => Key::Term(t),
                    _ => Key::Written(*ce),
                })
            })
            .map(|(_, &t)| t)
            .collect()
    }

    /// [`Self::terms`] of the operands of a disjointness axiom, [`Self::distinct_operands`] only.
    fn disjoint_operands(
        &mut self,
        kind: ComponentKind,
        ces: &[ClassExpression<A>],
    ) -> Option<Vec<TermId>> {
        let ts = self.terms(kind, ces)?;
        Some(self.distinct_operands(ces, &ts))
    }

    fn add_disjoint(&mut self, mut ts: Vec<TermId>) {
        self.kb.terms.sort_operands(&mut ts);
        if ts.len() >= 2 {
            self.kb.tbox.add(Axiom::DisjointClasses(ts));
        }
    }

    /// Convert all of `ces`, or warn once and return `None` if any is not
    /// supported (the whole axiom is then skipped).
    fn terms<'c, C>(&mut self, kind: ComponentKind, ces: C) -> Option<Vec<TermId>>
    where
        C: IntoIterator<Item = &'c ClassExpression<A>>,
        A: 'c,
    {
        let mut out = Vec::new();
        for ce in ces {
            match self.class_expression(ce) {
                Ok(t) => out.push(t),
                Err(why) => {
                    self.skip(kind, why);
                    return None;
                }
            }
        }
        Some(out)
    }

    fn individuals(&mut self, inds: &[Individual<A>]) -> Vec<IndividualId> {
        inds.iter().map(|i| self.kb.individual(i)).collect()
    }

    fn disjoint_roles(&mut self, rs: &[RoleExpr]) {
        for (i, &r) in rs.iter().enumerate() {
            for &s in &rs[i + 1..] {
                self.kb.rbox.add(RoleAxiom::Disjoint(r, s));
            }
        }
    }

    /// `owl:topDataProperty` relates every individual to every literal, so a restriction over it
    /// holds of all individuals or of none, by what the data range has: `some` needs a value,
    /// `all` needs every literal, `min n` needs `n` values and `max n` at most `n`. (Pellet
    /// treats it as a plain data property, the super-property of the others, so it finds
    /// `all(top, xsd:integer)` satisfiable.)
    fn top_data_restriction(
        &mut self,
        which: TopRestriction,
        dr: &DataRange<A>,
    ) -> Result<TermId, String> {
        self.kb.has_data_restrictions = true;
        let range = self.data_range(dr)?;
        let expr = DataExpr::from_term(&self.kb.terms, range).map_err(|e| e.to_string())?;
        let datatypes = &self.kb.datatypes;
        let err = |e: crate::datatypes::DatatypeError| e.to_string();
        let holds = match which {
            TopRestriction::Some => datatypes.is_satisfiable(&[expr]).map_err(err)?,
            TopRestriction::All => {
                let not = self.kb.terms.not(range);
                let not = DataExpr::from_term(&self.kb.terms, not).map_err(err)?;
                !self.kb.datatypes.is_satisfiable(&[not]).map_err(err)?
            }
            TopRestriction::Min(n) => datatypes
                .contains_at_least(n as usize, &[expr])
                .map_err(err)?,
            TopRestriction::Max(n) => !datatypes
                .contains_at_least(n as usize + 1, &[expr])
                .map_err(err)?,
        };
        Ok(if holds {
            self.kb.terms.top()
        } else {
            self.kb.terms.bottom()
        })
    }

    /// An axiom that no individual can satisfy: with `owl:topDataProperty` a functional or
    /// negative-assertion axiom, or a range that leaves a literal out.
    fn top_data_contradiction(&mut self) {
        self.kb.has_data_restrictions = true;
        let (sub, sup) = (self.kb.terms.top(), self.kb.terms.bottom());
        self.kb.tbox.add(Axiom::SubClassOf { sub, sup });
    }

    /// The role of a data property used by an axiom (which makes it a data role).
    fn data_property(&mut self, dp: &DataProperty<A>) -> RoleExpr {
        self.top_data_property |= dp.0.as_ref() == TOP_DATA_PROPERTY;
        let id = self.kb.role(&dp.0);
        self.kb.data_roles.insert(id);
        RoleExpr::Named(id)
    }

    fn role_expr(&mut self, ope: &ObjectPropertyExpression<A>) -> RoleExpr {
        let (ObjectPropertyExpression::ObjectProperty(p)
        | ObjectPropertyExpression::InverseObjectProperty(p)) = ope;
        self.kb.top_in_use |= p.0.as_ref() == TOP_OBJECT_PROPERTY;
        self.super_role_expr(ope)
    }

    /// The role of an expression that is not counted as a use of `owl:topObjectProperty`: the
    /// super-property of a sub-property axiom, or an existential restriction.
    fn super_role_expr(&mut self, ope: &ObjectPropertyExpression<A>) -> RoleExpr {
        match ope {
            ObjectPropertyExpression::ObjectProperty(p) => RoleExpr::Named(self.kb.role(&p.0)),
            ObjectPropertyExpression::InverseObjectProperty(p) => {
                RoleExpr::Inverse(self.kb.role(&p.0))
            }
        }
    }

    /// Translate a class expression that is not in a positive position.
    fn negative_expression(&mut self, ce: &ClassExpression<A>) -> Result<TermId, String> {
        let was = std::mem::replace(&mut self.positive, false);
        let t = self.class_expression(ce);
        self.positive = was;
        t
    }

    /// Translate a class expression; `Err` names the unsupported construct.
    fn class_expression(&mut self, ce: &ClassExpression<A>) -> Result<TermId, String> {
        use ClassExpression::*;
        Ok(match ce {
            Class(c) if c.is_thing() => self.kb.terms.top(),
            Class(c) if c.is_nothing() => self.kb.terms.bottom(),
            Class(c) => {
                let id = self.kb.class(&c.0);
                self.kb.terms.class(id)
            }
            ObjectIntersectionOf(ops) => {
                let ts = self.operands(ops)?;
                self.kb.terms.and(ts)
            }
            ObjectUnionOf(ops) => {
                let ts = self.operands(ops)?;
                self.kb.terms.or(ts)
            }
            ObjectComplementOf(c) => {
                let t = self.negative_expression(c)?;
                self.kb.terms.not(t)
            }
            ObjectOneOf(inds) => {
                let ts: Vec<_> = inds.iter().map(|i| self.nominal(i)).collect();
                self.kb.terms.or(ts)
            }
            ObjectSomeValuesFrom { ope, bce } => {
                // A positive existential over the top role only adds a successor, which no cached
                // model can contradict: it leaves the caches usable (TASK-235). A negative one
                // (a GCI's left side, a disjointness) is a universal over every node (TASK-242).
                let r = if self.positive {
                    self.super_role_expr(ope)
                } else {
                    self.role_expr(ope)
                };
                let f = self.class_expression(bce)?;
                self.kb.terms.some(r, f)
            }
            ObjectAllValuesFrom { ope, bce } => {
                let (r, f) = (self.role_expr(ope), self.class_expression(bce)?);
                self.kb.terms.all(r, f)
            }
            ObjectHasValue { ope, i } => {
                let (r, n) = (self.role_expr(ope), self.nominal(i));
                self.kb.terms.some(r, n)
            }
            ObjectHasSelf(ope) => {
                let r = self.role_expr(ope);
                self.kb.terms.self_restriction(r)
            }
            ObjectMinCardinality { n, ope, bce } => {
                let (r, f) = (self.role_expr(ope), self.class_expression(bce)?);
                self.kb.terms.min(*n, r, f)
            }
            ObjectMaxCardinality { n, ope, bce } => {
                let (r, f) = (self.role_expr(ope), self.negative_expression(bce)?);
                self.kb.terms.max(*n, r, f)
            }
            ObjectExactCardinality { n, ope, bce } => {
                let (r, f) = (self.role_expr(ope), self.negative_expression(bce)?);
                self.exact(*n, r, f)
            }
            DataMinCardinality { n, dp, dr } if is_top_data(dp) => {
                self.top_data_restriction(TopRestriction::Min(*n), dr)?
            }
            DataMaxCardinality { n, dp, dr } if is_top_data(dp) => {
                self.top_data_restriction(TopRestriction::Max(*n), dr)?
            }
            DataExactCardinality { n, dp, dr } if is_top_data(dp) => {
                let (min, max) = (
                    self.top_data_restriction(TopRestriction::Min(*n), dr)?,
                    self.top_data_restriction(TopRestriction::Max(*n), dr)?,
                );
                self.kb.terms.and([min, max])
            }
            DataSomeValuesFrom { dp, dr } if is_top_data(dp) => {
                self.top_data_restriction(TopRestriction::Some, dr)?
            }
            DataAllValuesFrom { dp, dr } if is_top_data(dp) => {
                self.top_data_restriction(TopRestriction::All, dr)?
            }
            DataHasValue { dp, l } if is_top_data(dp) => {
                self.data_value(l)?;
                self.kb.terms.top()
            }
            DataMinCardinality { n, dp, dr } => {
                let (r, f) = self.data_role(dp, dr)?;
                self.kb.terms.min(*n, r, f)
            }
            DataMaxCardinality { n, dp, dr } => {
                let (r, f) = self.data_role(dp, dr)?;
                self.kb.terms.max(*n, r, f)
            }
            DataExactCardinality { n, dp, dr } => {
                let (r, f) = self.data_role(dp, dr)?;
                self.exact(*n, r, f)
            }
            DataSomeValuesFrom { dp, dr } => {
                let (r, f) = self.data_role(dp, dr)?;
                self.kb.terms.some(r, f)
            }
            DataAllValuesFrom { dp, dr } => {
                let (r, f) = self.data_role(dp, dr)?;
                self.kb.terms.all(r, f)
            }
            DataHasValue { dp, l } => {
                let r = self.data_property(dp);
                let v = self.data_value(l)?;
                self.restricting_ranges.push((Some(r), v));
                self.kb.terms.some(r, v)
            }
        })
    }

    fn exact(&mut self, n: u32, r: RoleExpr, f: TermId) -> TermId {
        let (lo, hi) = (self.kb.terms.min(n, r, f), self.kb.terms.max(n, r, f));
        self.kb.terms.and([lo, hi])
    }

    /// The role of a data property and the term of the data range that restricts it.
    fn data_role(
        &mut self,
        dp: &DataProperty<A>,
        dr: &DataRange<A>,
    ) -> Result<(RoleExpr, TermId), String> {
        self.kb.has_data_restrictions = true;
        let range = self.data_range(dr)?;
        let role = self.data_property(dp);
        self.restricting_ranges.push((Some(role), range));
        Ok((role, range))
    }

    /// The term of a data range, `Err` if the datatype reasoner cannot evaluate it. Datatypes
    /// the reasoner does not know are not guessed at (Pellet treats them as infinite sets of
    /// strings): the axiom is declined.
    fn data_range(&mut self, dr: &DataRange<A>) -> Result<TermId, String> {
        let term = self.data_range_term(dr)?;
        // Evaluate it once, so a facet that does not apply is found here and not in a test.
        let expr = DataExpr::from_term(&self.kb.terms, term).map_err(|e| e.to_string())?;
        self.kb
            .datatypes
            .is_satisfiable(&[expr])
            .map_err(|e| format!("data range not supported: {e}"))?;
        Ok(term)
    }

    fn data_range_term(&mut self, dr: &DataRange<A>) -> Result<TermId, String> {
        Ok(match dr {
            DataRange::Datatype(dt) => {
                if dt.0.as_ref() == RDFS_LITERAL {
                    self.kb.terms.top()
                } else {
                    let id = self.datatype(dt.0.as_ref())?;
                    self.kb.terms.datatype(id)
                }
            }
            DataRange::DataIntersectionOf(ops) => {
                let ts = self.data_ranges(ops)?;
                self.kb.terms.and(ts)
            }
            DataRange::DataUnionOf(ops) => {
                let ts = self.data_ranges(ops)?;
                self.kb.terms.or(ts)
            }
            DataRange::DataComplementOf(r) => {
                let t = self.data_range_term(r)?;
                self.kb.terms.not(t)
            }
            DataRange::DataOneOf(literals) => {
                let literals = literals
                    .iter()
                    .map(|l| self.literal(l))
                    .collect::<Result<Vec<_>, _>>()?;
                self.kb.terms.data_one_of(literals)
            }
            DataRange::DatatypeRestriction(dt, facets) => {
                let base = self.datatype(dt.0.as_ref())?;
                let facets = facets
                    .iter()
                    .map(|f| {
                        Ok(Facet {
                            iri: <horned_owl::vocab::Facet as AsRef<str>>::as_ref(&f.f).into(),
                            value: self.literal(&f.l)?,
                        })
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                self.kb.terms.restricted_datatype(base, facets)
            }
        })
    }

    fn data_ranges(&mut self, ops: &[DataRange<A>]) -> Result<Vec<TermId>, String> {
        ops.iter().map(|o| self.data_range_term(o)).collect()
    }

    /// The id of a datatype the reasoner knows.
    fn datatype(&mut self, iri: &str) -> Result<DatatypeId, String> {
        match self.kb.datatypes.lookup(iri) {
            Some(id) if self.kb.datatypes.is_defined(id) || self.being_defined.contains(&id) => {
                Ok(id)
            }
            _ => Err(format!("datatype {iri} is not supported")),
        }
    }

    /// A literal of a datatype the reasoner knows, valid for it.
    fn literal(&mut self, l: &OwlLiteral<A>) -> Result<Literal, String> {
        let literal = match l {
            OwlLiteral::Simple { literal } => Literal {
                lexical: literal.as_str().into(),
                lang: "".into(),
                datatype: self.datatype(XSD_STRING)?,
            },
            OwlLiteral::Language { literal, lang } => Literal {
                lexical: literal.as_str().into(),
                lang: lang.to_lowercase().into(),
                datatype: self.datatype(RDF_PLAIN_LITERAL)?,
            },
            // An `rdf:PlainLiteral` is written `text@tag`, with no tag for none.
            OwlLiteral::Datatype {
                literal,
                datatype_iri,
            } if datatype_iri.as_ref() == RDF_PLAIN_LITERAL => {
                let (text, lang) = literal
                    .as_str()
                    .rsplit_once('@')
                    .ok_or_else(|| format!("\"{literal}\" has no `@` for a plain literal"))?;
                Literal {
                    lexical: text.into(),
                    lang: lang.to_lowercase().into(),
                    datatype: self.datatype(RDF_PLAIN_LITERAL)?,
                }
            }
            OwlLiteral::Datatype {
                literal,
                datatype_iri,
            } => Literal {
                lexical: literal.as_str().into(),
                lang: "".into(),
                datatype: self.datatype(datatype_iri.as_ref())?,
            },
        };
        match self.kb.datatypes.is_valid_literal(&literal) {
            Ok(true) => Ok(literal),
            Ok(false) => Err(format!(
                "\"{}\" is not a valid literal of its datatype",
                literal.lexical
            )),
            Err(e) => Err(e.to_string()),
        }
    }

    /// The term `value(literal)` of a literal.
    fn data_value(&mut self, l: &OwlLiteral<A>) -> Result<TermId, String> {
        let literal = self.literal(l)?;
        self.kb.has_data_restrictions = true;
        Ok(self.kb.terms.data_value(literal))
    }

    fn operands(&mut self, ops: &[ClassExpression<A>]) -> Result<Vec<TermId>, String> {
        ops.iter().map(|o| self.class_expression(o)).collect()
    }

    fn nominal(&mut self, i: &Individual<A>) -> TermId {
        let id = self.kb.individual(i);
        self.kb.has_nominal_expressions = true;
        self.kb.terms.nominal(id)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kb::abox::Assertion;
    use crate::kb::rbox::RoleAxiom;
    use crate::terms::Term;
    use horned_owl::model::{
        ArcStr, AsymmetricObjectProperty, Build, ClassAssertion, DataProperty, DatatypeDefinition,
        DeclareAnnotationProperty, DifferentIndividuals, DisjointClasses, DisjointObjectProperties,
        DisjointUnion, EquivalentClasses, EquivalentObjectProperties, FunctionalObjectProperty,
        InverseFunctionalObjectProperty, InverseObjectProperties, IrreflexiveObjectProperty,
        Literal, MutableOntology, ObjectPropertyAssertion, ObjectPropertyDomain,
        ObjectPropertyRange, ReflexiveObjectProperty, SameIndividual, SubClassOf,
        SubObjectPropertyOf, SymmetricObjectProperty, TransitiveObjectProperty,
    };
    use horned_owl::ontology::set::SetOntology;

    use crate::tbox::Axiom;
    use crate::terms::RoleId;

    type Onto = SetOntology<ArcStr>;

    fn b() -> Build<ArcStr> {
        Build::new()
    }

    fn cls(b: &Build<ArcStr>, n: &str) -> ClassExpression<ArcStr> {
        ClassExpression::Class(b.class(format!("http://e.org/{n}")))
    }

    fn some(b: &Build<ArcStr>, r: &str, f: ClassExpression<ArcStr>) -> ClassExpression<ArcStr> {
        ClassExpression::ObjectSomeValuesFrom {
            ope: ObjectPropertyExpression::ObjectProperty(
                b.object_property(format!("http://e.org/{r}")),
            ),
            bce: Box::new(f),
        }
    }

    #[test]
    fn declarations_register_names() {
        let b = b();
        let mut o = Onto::default();
        o.insert(DeclareClass(b.class("http://e.org/A")));
        o.insert(DeclareClass(b.class("http://www.w3.org/2002/07/owl#Thing")));
        o.insert(DeclareObjectProperty(b.object_property("http://e.org/r")));
        o.insert(DeclareNamedIndividual(b.named_individual("http://e.org/i")));
        let l = load(&o);
        assert!(l.warnings.is_empty());
        assert_eq!(l.kb.classes().count(), 1);
        assert_eq!(l.kb.role_count(), 1);
        assert_eq!(l.kb.individual_count(), 1);
        assert!(l.kb.tbox.is_empty());
    }

    #[test]
    fn subclass_with_complex_expressions() {
        let b = b();
        let mut o = Onto::default();
        let sub = cls(&b, "A");
        let sup =
            ClassExpression::ObjectIntersectionOf(vec![cls(&b, "B"), some(&b, "r", cls(&b, "C"))]);
        o.insert(SubClassOf { sub, sup });
        let l = load(&o);
        assert!(l.warnings.is_empty());
        let axioms: Vec<_> = l.kb.tbox.iter().collect();
        let [Axiom::SubClassOf { sub, sup }] = axioms[..] else {
            panic!("{axioms:?}")
        };
        assert!(l.kb.terms.is_class(*sub));
        let Term::And(ops) = l.kb.terms.get(*sup) else {
            panic!()
        };
        assert_eq!(ops.len(), 2);
        assert!(ops
            .iter()
            .any(|&t| matches!(l.kb.terms.get(t), Term::Some(RoleExpr::Named(_), _))));
        assert_eq!(l.kb.classes().count(), 3);
        assert_eq!(l.kb.role_count(), 1);
    }

    #[test]
    fn thing_and_nothing_map_to_top_and_bottom() {
        let b = b();
        let mut o = Onto::default();
        let thing = ClassExpression::Class(b.class("http://www.w3.org/2002/07/owl#Thing"));
        let nothing = ClassExpression::Class(b.class("http://www.w3.org/2002/07/owl#Nothing"));
        o.insert(SubClassOf {
            sub: thing,
            sup: nothing,
        });
        let l = load(&o);
        assert_eq!(
            l.kb.tbox.iter().next(),
            Some(&Axiom::SubClassOf {
                sub: l.kb.terms.top(),
                sup: l.kb.terms.bottom()
            })
        );
        assert_eq!(l.kb.classes().count(), 0);
    }

    #[test]
    fn equivalent_classes_pair_the_first_with_each_other() {
        // `PelletVisitor` sorts the operands and equates the first with each other one.
        let b = b();
        let mut o = Onto::default();
        o.insert(EquivalentClasses(vec![
            cls(&b, "A"),
            cls(&b, "B"),
            cls(&b, "C"),
        ]));
        let l = load(&o);
        let pairs: Vec<_> = l.kb.tbox.iter().collect();
        assert_eq!(pairs.len(), 2);
        let (Axiom::EquivalentClasses(a, bb), Axiom::EquivalentClasses(a2, c)) =
            (pairs[0], pairs[1])
        else {
            panic!()
        };
        assert_eq!(a, a2);
        assert!(a != c && a != bb && bb != c);
    }

    #[test]
    fn disjoint_classes_and_union() {
        let b = b();
        let mut o = Onto::default();
        o.insert(DisjointClasses(vec![
            cls(&b, "A"),
            cls(&b, "B"),
            cls(&b, "C"),
        ]));
        let l = load(&o);
        assert!(matches!(
            l.kb.tbox.iter().next(),
            Some(Axiom::DisjointClasses(ts)) if ts.len() == 3
        ));

        let mut o = Onto::default();
        o.insert(DisjointUnion(
            b.class("http://e.org/U"),
            vec![cls(&b, "A"), cls(&b, "B")],
        ));
        let l = load(&o);
        let axioms: Vec<_> = l.kb.tbox.iter().collect();
        assert_eq!(axioms.len(), 2);
        let Axiom::EquivalentClasses(u, or) = axioms[0] else {
            panic!()
        };
        assert!(l.kb.terms.is_class(*u));
        assert!(matches!(l.kb.terms.get(*or), Term::Or(ops) if ops.len() == 2));
        assert!(matches!(axioms[1], Axiom::DisjointClasses(ts) if ts.len() == 2));
    }

    #[test]
    fn other_expression_forms_translate() {
        let b = b();
        let r =
            ObjectPropertyExpression::InverseObjectProperty(b.object_property("http://e.org/r"));
        let one_of = ClassExpression::ObjectOneOf(vec![Individual::Named(
            b.named_individual("http://e.org/i"),
        )]);
        let has_value = ClassExpression::ObjectHasValue {
            ope: r.clone(),
            i: Individual::Named(b.named_individual("http://e.org/i")),
        };
        let exact = ClassExpression::ObjectExactCardinality {
            n: 2,
            ope: r,
            bce: Box::new(cls(&b, "A")),
        };
        let neg = ClassExpression::ObjectComplementOf(Box::new(cls(&b, "A")));
        let mut o = Onto::default();
        o.insert(DisjointClasses(vec![one_of, has_value, exact, neg]));
        let l = load(&o);
        assert!(l.warnings.is_empty());
        let Some(Axiom::DisjointClasses(ts)) = l.kb.tbox.iter().next() else {
            panic!()
        };
        // Which operand is first depends on Pellet's hash of each.
        let has = |f: &dyn Fn(&Term) -> bool| ts.iter().any(|&t| f(l.kb.terms.get(t)));
        assert!(has(&|t| matches!(t, Term::Nominal(_))));
        assert!(has(&|t| matches!(t, Term::Some(RoleExpr::Inverse(_), _))));
        assert!(has(&|t| matches!(t, Term::And(ops) if ops.len() == 2)));
        assert!(has(&|t| matches!(t, Term::Not(_))));
    }

    #[test]
    fn data_restriction_over_an_unknown_datatype_skips_axiom_with_warning() {
        let b = b();
        let mut o = Onto::default();
        let dp: DataProperty<ArcStr> = b.data_property("http://e.org/d");
        o.insert(SubClassOf {
            sub: cls(&b, "A"),
            sup: ClassExpression::DataHasValue {
                dp,
                l: Literal::Datatype {
                    literal: "1.5".into(),
                    datatype_iri: b.iri("http://www.w3.org/2001/XMLSchema#QName"),
                },
            },
        });
        let l = load(&o);
        assert!(l.kb.tbox.is_empty());
        assert_eq!(l.warnings.len(), 1);
        assert_eq!(l.warnings[0].kind, ComponentKind::SubClassOf);
        assert!(l.warnings[0].message.contains("not supported"));
    }

    #[test]
    fn data_restrictions_over_known_datatypes_are_loaded() {
        let b = b();
        let mut o = Onto::default();
        let dp: DataProperty<ArcStr> = b.data_property("http://e.org/d");
        o.insert(SubClassOf {
            sub: cls(&b, "A"),
            sup: ClassExpression::DataHasValue {
                dp,
                l: Literal::Simple {
                    literal: "x".into(),
                },
            },
        });
        let l = load(&o);
        assert!(l.warnings.is_empty(), "{:?}", l.warnings);
        assert_eq!(l.kb.tbox.len(), 1);
        // An invalid literal is declined, not guessed at.
        let mut o = Onto::default();
        o.insert(SubClassOf {
            sub: cls(&b, "A"),
            sup: ClassExpression::DataHasValue {
                dp: b.data_property("http://e.org/d"),
                l: Literal::Datatype {
                    literal: "abc".into(),
                    datatype_iri: b.iri("http://www.w3.org/2001/XMLSchema#integer"),
                },
            },
        });
        let l = load(&o);
        assert!(l.kb.tbox.is_empty());
        assert!(
            l.warnings[0].message.contains("not a valid literal"),
            "{:?}",
            l.warnings
        );
    }

    #[test]
    fn symmetric_object_properties_load_as_equivalence_with_the_inverse() {
        let b = b();
        let mut o = Onto::default();
        o.insert(SymmetricObjectProperty(
            ObjectPropertyExpression::ObjectProperty(b.object_property("http://e.org/r")),
        ));
        let l = load(&o);
        assert!(l.warnings.is_empty());
        let roles = l.kb.prepare_roles();
        let r = RoleExpr::Named(RoleId(0));
        assert!(roles.is_sub_role_of(r, r.inverse()));
        assert!(roles.is_sub_role_of(r.inverse(), r));
    }

    #[test]
    fn inverse_object_properties_load_as_equivalence_with_the_inverse() {
        let b = b();
        let mut o = Onto::default();
        o.insert(InverseObjectProperties(
            b.object_property("http://e.org/r"),
            b.object_property("http://e.org/s"),
        ));
        let l = load(&o);
        assert!(l.warnings.is_empty());
        let roles = l.kb.prepare_roles();
        let (r, s) = (RoleExpr::Named(RoleId(0)), RoleExpr::Named(RoleId(1)));
        assert!(roles.is_sub_role_of(r, s.inverse()));
        assert!(roles.is_sub_role_of(s.inverse(), r));
        assert!(roles.is_sub_role_of(s, r.inverse()));
    }

    #[test]
    fn datatype_definitions_load_in_any_order_and_annotations_do_not_warn() {
        let b = b();
        let mut o = Onto::default();
        let xsd = |n: &str| b.datatype(format!("http://www.w3.org/2001/XMLSchema#{n}"));
        // `d` is defined with `e`, which is defined after it.
        o.insert(DatatypeDefinition {
            kind: b.datatype("http://e.org/d"),
            range: DataRange::DataUnionOf(vec![
                DataRange::Datatype(b.datatype("http://e.org/e")),
                DataRange::Datatype(xsd("string")),
            ]),
        });
        o.insert(DatatypeDefinition {
            kind: b.datatype("http://e.org/e"),
            range: DataRange::Datatype(xsd("integer")),
        });
        o.insert(InverseObjectProperties(
            b.object_property("http://e.org/r"),
            b.object_property("http://e.org/s"),
        ));
        o.insert(DeclareAnnotationProperty(
            b.annotation_property("http://e.org/p"),
        ));
        let l = load(&o);
        assert!(l.warnings.is_empty(), "{:?}", l.warnings);
        let d = l.kb.datatypes.lookup("http://e.org/d").unwrap();
        assert!(l.kb.datatypes.definition(d).is_some());
    }

    #[test]
    fn a_datatype_definition_that_cannot_be_used_warns() {
        let b = b();
        let mut o = Onto::default();
        let (d, e) = (b.datatype("http://e.org/d"), b.datatype("http://e.org/e"));
        // A cycle, a redefinition of a built-in datatype, and a definition twice.
        o.insert(DatatypeDefinition {
            kind: d.clone(),
            range: DataRange::Datatype(e.clone()),
        });
        o.insert(DatatypeDefinition {
            kind: e,
            range: DataRange::Datatype(d),
        });
        o.insert(DatatypeDefinition {
            kind: b.datatype("http://www.w3.org/2001/XMLSchema#integer"),
            range: DataRange::Datatype(b.datatype("http://www.w3.org/2001/XMLSchema#string")),
        });
        let l = load(&o);
        assert_eq!(l.warnings.len(), 3, "{:?}", l.warnings);
        assert!(l
            .warnings
            .iter()
            .all(|w| w.kind == ComponentKind::DatatypeDefinition));
    }

    fn ope(b: &Build<ArcStr>, r: &str) -> ObjectPropertyExpression<ArcStr> {
        ObjectPropertyExpression::ObjectProperty(b.object_property(format!("http://e.org/{r}")))
    }

    fn ind(b: &Build<ArcStr>, n: &str) -> Individual<ArcStr> {
        Individual::Named(b.named_individual(format!("http://e.org/{n}")))
    }

    fn role_axioms(l: &Loaded<ArcStr>) -> Vec<RoleAxiom> {
        l.kb.rbox.iter().cloned().collect()
    }

    #[test]
    fn the_top_role_is_only_in_use_beyond_a_super_property() {
        let b = b();
        let top = || {
            ObjectPropertyExpression::ObjectProperty(
                b.object_property("http://www.w3.org/2002/07/owl#topObjectProperty"),
            )
        };
        let mut o = Onto::default();
        // `r` below the top role leaves the concept caches usable.
        o.insert(SubObjectPropertyOf {
            sup: top(),
            sub: ope(&b, "r").into(),
        });
        assert!(!load(&o).kb.top_in_use);
        // A restriction over it does not.
        o.insert(SubClassOf {
            sub: cls(&b, "A"),
            sup: ClassExpression::ObjectAllValuesFrom {
                ope: top(),
                bce: Box::new(cls(&b, "B")),
            },
        });
        assert!(load(&o).kb.top_in_use);
        // An existential over it only adds a successor: the caches stay usable (TASK-235).
        let mut o = Onto::default();
        o.insert(SubClassOf {
            sub: cls(&b, "A"),
            sup: ClassExpression::ObjectSomeValuesFrom {
                ope: top(),
                bce: Box::new(cls(&b, "B")),
            },
        });
        assert!(!load(&o).kb.top_in_use);
        // But not on the left of a SubClassOf: it is a universal there (TASK-242).
        let mut o = Onto::default();
        o.insert(SubClassOf {
            sub: ClassExpression::ObjectSomeValuesFrom {
                ope: top(),
                bce: Box::new(cls(&b, "B")),
            },
            sup: cls(&b, "A"),
        });
        assert!(load(&o).kb.top_in_use);
    }

    #[test]
    fn sub_role_and_chain() {
        let b = b();
        let mut o = Onto::default();
        o.insert(SubObjectPropertyOf {
            sup: ope(&b, "s"),
            sub: ope(&b, "r").into(),
        });
        o.insert(SubObjectPropertyOf {
            sup: ope(&b, "t"),
            sub: SubObjectPropertyExpression::ObjectPropertyChain(vec![ope(&b, "r"), ope(&b, "s")]),
        });
        let l = load(&o);
        assert!(l.warnings.is_empty());
        assert_eq!(l.kb.role_count(), 3);
        let axioms = role_axioms(&l);
        assert_eq!(axioms.len(), 2);
        assert!(axioms
            .iter()
            .any(|a| matches!(a, RoleAxiom::SubRole { .. })));
        assert!(axioms
            .iter()
            .any(|a| matches!(a, RoleAxiom::SubRoleChain { chain, .. } if chain.len() == 2)));
    }

    #[test]
    fn sub_role_keeps_inverse_and_degenerate_chains() {
        let b = b();
        let mut o = Onto::default();
        let inv =
            ObjectPropertyExpression::InverseObjectProperty(b.object_property("http://e.org/r"));
        o.insert(SubObjectPropertyOf {
            sup: ope(&b, "s"),
            sub: SubObjectPropertyExpression::ObjectPropertyChain(vec![inv]),
        });
        o.insert(SubObjectPropertyOf {
            sup: ope(&b, "s"),
            sub: SubObjectPropertyExpression::ObjectPropertyChain(vec![]),
        });
        let l = load(&o);
        assert!(matches!(
            role_axioms(&l)[..],
            [RoleAxiom::SubRole {
                sub: RoleExpr::Inverse(_),
                sup: RoleExpr::Named(_)
            }]
        ));
        assert_eq!(l.warnings.len(), 1);
        assert_eq!(l.warnings[0].kind, ComponentKind::SubObjectPropertyOf);
    }

    #[test]
    fn equivalent_roles_chain_pairwise() {
        let b = b();
        let mut o = Onto::default();
        o.insert(EquivalentObjectProperties(vec![
            ope(&b, "r"),
            ope(&b, "s"),
            ope(&b, "t"),
        ]));
        let l = load(&o);
        let axioms = role_axioms(&l);
        // Source order is not preserved, so check the shape: two pairs over
        // three roles, sharing exactly one.
        let [RoleAxiom::EquivalentRoles(a, b), RoleAxiom::EquivalentRoles(c, d)] = axioms[..]
        else {
            panic!("{axioms:?}")
        };
        let mut all = vec![a, b, c, d];
        all.sort();
        all.dedup();
        assert_eq!(all.len(), 3);
    }

    #[test]
    fn transitive_and_reflexive() {
        let b = b();
        let mut o = Onto::default();
        o.insert(TransitiveObjectProperty(ope(&b, "r")));
        o.insert(ReflexiveObjectProperty(ope(&b, "s")));
        let l = load(&o);
        assert!(l.warnings.is_empty());
        let axioms = role_axioms(&l);
        assert_eq!(axioms.len(), 2);
        let t = axioms.iter().find_map(|a| match a {
            RoleAxiom::Transitive(r) => Some(*r),
            _ => None,
        });
        let r = axioms.iter().find_map(|a| match a {
            RoleAxiom::Reflexive(r) => Some(*r),
            _ => None,
        });
        assert!(t.is_some() && r.is_some() && t != r);
    }

    #[test]
    fn functional_and_inverse_functional() {
        let b = b();
        let mut o = Onto::default();
        o.insert(FunctionalObjectProperty(ope(&b, "r")));
        o.insert(InverseFunctionalObjectProperty(ope(&b, "s")));
        let l = load(&o);
        assert!(l.warnings.is_empty());
        let (r, s) = (RoleExpr::Named(RoleId(0)), RoleExpr::Named(RoleId(1)));
        assert_eq!(
            role_axioms(&l),
            vec![RoleAxiom::Functional(r), RoleAxiom::Functional(s.inverse())]
        );
    }

    #[test]
    fn domain_and_range_translate_the_class_expression() {
        let b = b();
        let mut o = Onto::default();
        o.insert(ObjectPropertyDomain {
            ope: ope(&b, "r"),
            ce: cls(&b, "A"),
        });
        o.insert(ObjectPropertyRange {
            ope: ope(&b, "r"),
            ce: some(&b, "s", cls(&b, "B")),
        });
        let l = load(&o);
        assert!(l.warnings.is_empty());
        let axioms = role_axioms(&l);
        let d = axioms.iter().find_map(|a| match a {
            RoleAxiom::Domain { class, .. } => Some(*class),
            _ => None,
        });
        let r = axioms.iter().find_map(|a| match a {
            RoleAxiom::Range { class, .. } => Some(*class),
            _ => None,
        });
        assert!(l.kb.terms.is_class(d.unwrap()));
        assert!(matches!(l.kb.terms.get(r.unwrap()), Term::Some(..)));
    }

    #[test]
    fn unsupported_domain_expression_skips_with_warning() {
        let b = b();
        let mut o = Onto::default();
        o.insert(ObjectPropertyDomain {
            ope: ope(&b, "r"),
            ce: ClassExpression::DataHasValue {
                dp: b.data_property("http://e.org/d"),
                l: Literal::Datatype {
                    literal: "1.5".into(),
                    datatype_iri: b.iri("http://www.w3.org/2001/XMLSchema#QName"),
                },
            },
        });
        let l = load(&o);
        assert!(l.kb.rbox.is_empty());
        assert_eq!(l.warnings.len(), 1);
        assert_eq!(l.warnings[0].kind, ComponentKind::ObjectPropertyDomain);
    }

    #[test]
    fn class_and_role_assertions() {
        let b = b();
        let mut o = Onto::default();
        o.insert(ClassAssertion {
            ce: some(&b, "r", cls(&b, "A")),
            i: ind(&b, "a"),
        });
        o.insert(ObjectPropertyAssertion {
            ope: ObjectPropertyExpression::InverseObjectProperty(
                b.object_property("http://e.org/r"),
            ),
            from: ind(&b, "a"),
            to: ind(&b, "b"),
        });
        let l = load(&o);
        assert!(l.warnings.is_empty());
        assert_eq!(l.kb.individual_count(), 2);
        let asserted: Vec<_> = l.kb.abox.iter().collect();
        let class_assertion = asserted.iter().find_map(|a| match a {
            Assertion::Class { individual, class } => Some((individual, class)),
            _ => None,
        });
        let role_assertion = asserted.iter().find_map(|a| match a {
            Assertion::Role { role, from, to } => Some((role, from, to)),
            _ => None,
        });
        let ((individual, class), (role, from, to)) =
            (class_assertion.unwrap(), role_assertion.unwrap());
        assert_eq!(*individual, *from);
        assert_ne!(from, to);
        assert!(matches!(l.kb.terms.get(*class), Term::Some(..)));
        assert!(matches!(role, RoleExpr::Inverse(_)));
    }

    #[test]
    fn role_characteristics_and_disjoint_properties_load() {
        let b = b();
        let mut o = Onto::default();
        o.insert(IrreflexiveObjectProperty(ope(&b, "r")));
        o.insert(AsymmetricObjectProperty(ope(&b, "s")));
        o.insert(DisjointObjectProperties(vec![
            ope(&b, "r"),
            ope(&b, "s"),
            ope(&b, "t"),
        ]));
        let l = load(&o);
        assert!(l.warnings.is_empty());
        let axioms = role_axioms(&l);
        let n = |i| RoleExpr::Named(RoleId(i));
        // Three roles are three pairs.
        let expected = [
            RoleAxiom::Irreflexive(n(0)),
            RoleAxiom::Asymmetric(n(1)),
            RoleAxiom::Disjoint(n(0), n(1)),
            RoleAxiom::Disjoint(n(0), n(2)),
            RoleAxiom::Disjoint(n(1), n(2)),
        ];
        assert_eq!(axioms.len(), expected.len());
        assert!(expected.iter().all(|a| axioms.contains(a)));
    }

    #[test]
    fn same_and_different_individuals() {
        let b = b();
        let mut o = Onto::default();
        o.insert(SameIndividual(vec![
            ind(&b, "a"),
            ind(&b, "b"),
            ind(&b, "c"),
        ]));
        o.insert(DifferentIndividuals(vec![
            ind(&b, "a"),
            ind(&b, "b"),
            ind(&b, "c"),
        ]));
        o.insert(DifferentIndividuals(vec![ind(&b, "a")]));
        let l = load(&o);
        assert!(l.warnings.is_empty());
        let asserted: Vec<_> = l.kb.abox.iter().collect();
        assert_eq!(asserted.len(), 3);
        let same = asserted
            .iter()
            .filter(|a| matches!(a, Assertion::Same(..)))
            .count();
        assert_eq!(same, 2);
        assert!(asserted
            .iter()
            .any(|a| matches!(a, Assertion::Different(ids) if ids.len() == 3)));
    }

    #[test]
    fn repeated_different_individuals_are_a_set() {
        let b = b();
        let mut o = Onto::default();
        o.insert(DifferentIndividuals(vec![ind(&b, "a"), ind(&b, "a")]));
        o.insert(DifferentIndividuals(vec![
            ind(&b, "a"),
            ind(&b, "b"),
            ind(&b, "a"),
        ]));
        let l = load(&o);
        let different: Vec<_> =
            l.kb.abox
                .iter()
                .filter_map(|a| match a {
                    Assertion::Different(ids) => Some(ids.len()),
                    _ => None,
                })
                .collect();
        assert_eq!(different, [2]);
    }

    #[test]
    fn coverage_matrix_is_complete_and_consistent() {
        let kinds = ComponentKind::all_kinds();
        assert_eq!(kinds.len(), 47);
        let loaded: Vec<_> = kinds
            .iter()
            .filter(|&&k| coverage(k) == Coverage::Loaded)
            .collect();
        assert_eq!(loaded.len(), 37);
        let ignored = kinds
            .iter()
            .filter(|&&k| matches!(coverage(k), Coverage::Ignored(_)))
            .count();
        assert_eq!(ignored, 10);
    }
}

//! Expressivity of a knowledge base (Pellet `expressivity` package).
//!
//! [`expressivity`] is Pellet's `ExpressivityChecker.prepare`: [`el_expressivity`]
//! (`ELExpressivityChecker`) first, which decides whether the ontology is within EL, so that
//! the EL classifier is used only then, and collects the flags of an EL ontology; if it is not
//! EL, [`dl_expressivity`] (`DLExpressivityChecker`) visits every term the tableau will see
//! and collects the flags that drive strategy and blocking selection and the DL name
//! ([`Expressivity`]'s `Display`: `ALC`, `SHOIN(D)`, ...). [`Expressivity::with_term`] is
//! Pellet's `getExpressivityWith(c)`.
//!
//! Pellet quirks kept on purpose, because the printed name depends on them:
//! - every object role has `owl:bottomObjectProperty` below it, so any ontology with a role
//!   has `role_hierarchy` (`ELH`, `ALCH`);
//! - the non-EL checker starts with `all_values` set, so a non-EL ontology is never printed
//!   as `EL`;
//! - the terms are visited in the form of `ATermUtils.normalize` ([`Norm`]), which has only
//!   `not`, `and`, `all` and `min`: a union, an existential restriction, a maximum cardinality
//!   or an enumeration is negation, and `max n r` counts as `min (n+1) r` (so `ALCHN`, never
//!   `ALHF`, for a plain `ObjectMaxCardinality(1 r)`; only `FunctionalObjectProperty` sets
//!   `functionality`);
//! - `ObjectHasSelf` sets `reflexivity` and `irreflexivity`.
//!
//! More Pellet quirks that show in the name:
//! - a data property, even one only declared, sets `datatype` (told from object roles by
//!   [`KnowledgeBase::all_data_roles`]); [`expressivity`] then calls the ontology non-EL, while the
//!   EL gate ([`el_expressivity`]) still accepts it, see there;
//! - a `SubAnnotationPropertyOf` is a role hierarchy (`H`);
//! - `owl:bottomDataProperty` is no role;
//! - `keys` is set only by an inverse-functional data role, which OWL 2 has no axiom for, so
//!   never here: `HasKey` is a rule, which the checker does not see.

use std::collections::BTreeSet;
use std::collections::HashSet;
use std::fmt;

use crate::kb::abox::Assertion;
use crate::kb::rbox::{RoleAxiom, RoleBox};
use crate::kb::{KnowledgeBase, BOTTOM_DATA_PROPERTY, BOTTOM_OBJECT_PROPERTY, TOP_OBJECT_PROPERTY};
use crate::tbox::Axiom;
use crate::terms::{IndividualId, RoleExpr, RoleId, Term, TermId, Terms};
use horned_owl::model::ForIRI;

/// An expression or axiom outside EL was found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NotEl(pub String);

/// The features of a knowledge base (Pellet `Expressivity`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Expressivity {
    /// Complement, union or an enumeration of two or more individuals, directly or after
    /// normalisation (a subclass axiom with a complex left side is a union).
    pub negation: bool,
    pub all_values: bool,
    /// `DisjointClasses`, or a class subsumed by or equivalent to `Nothing`.
    pub disjoint_classes: bool,
    /// An inverse role anywhere, or a named role that is inverse-functional.
    pub inverse: bool,
    /// A functional (or inverse-functional) object role.
    pub functionality: bool,
    /// Unqualified number restriction (`min n r`, `max n r` with `n > 1`, over `Thing`).
    pub cardinality: bool,
    /// Qualified number restriction.
    pub cardinality_q: bool,
    /// A functional data role.
    pub functionality_d: bool,
    /// A number restriction over a data role.
    pub cardinality_d: bool,
    pub transitivity: bool,
    /// Some user role has a sub-role besides itself (always, in Pellet, see the module notes).
    pub role_hierarchy: bool,
    pub reflexivity: bool,
    pub irreflexivity: bool,
    pub disjoint_roles: bool,
    pub asymmetry: bool,
    /// Some role has a sub-role chain that is not just `s o s`.
    pub complex_sub_roles: bool,
    pub datatype: bool,
    pub user_defined_datatype: bool,
    /// An inverse-functional data role (not `HasKey`, which Pellet turns into a rule).
    pub keys: bool,
    /// A role domain or range.
    pub domain: bool,
    pub range: bool,
    /// The ontology has individuals (set by the non-EL checker only, as in Pellet).
    pub individual: bool,
    /// The individuals used in class expressions (`ObjectOneOf`, `ObjectHasValue`).
    pub nominals: BTreeSet<IndividualId>,
    /// The roles whose anonymous inverse is used.
    pub anon_inverses: BTreeSet<RoleId>,
}

impl Expressivity {
    /// Pellet's `isEL()`.
    pub fn is_el(&self) -> bool {
        !self.negation
            && !self.all_values
            && !self.inverse
            && !self.functionality
            && !self.cardinality
            && !self.cardinality_q
            && !self.functionality_d
            && !self.cardinality_d
            && !self.irreflexivity
            && !self.disjoint_roles
            && !self.asymmetry
            && !self.datatype
            && !self.keys
            && !self.individual
            && self.nominals.is_empty()
    }

    /// Whether an edge can be read from its far end, so that a node can tell its predecessor
    /// something: inverse roles, or an inverse that is only a step of a role chain of `roles`
    /// (`r- o s <= t`), which Pellet's flag does not count.
    pub(crate) fn edges_go_up(&self, roles: &RoleBox) -> bool {
        self.inverse || roles.chain_inverses().next().is_some()
    }

    pub fn has_nominal(&self) -> bool {
        !self.nominals.is_empty()
    }

    /// The flags without the names: whether there are nominals, but not which individuals they
    /// are, and not which roles are used inverted. A tableau run depends on no more than this.
    pub(crate) fn without_names(&self) -> Expressivity {
        Expressivity {
            nominals: self
                .has_nominal()
                .then_some(IndividualId(0))
                .into_iter()
                .collect(),
            anon_inverses: Default::default(),
            ..self.clone()
        }
    }

    /// The flags with `c` taken into account (Pellet `getExpressivityWith`).
    pub fn with_term<A: ForIRI>(&self, kb: &KnowledgeBase<A>, c: TermId) -> Expressivity {
        let mut ex = self.clone();
        Visitor::new(&kb.terms, &kb.all_data_roles(), &mut ex).visit(c);
        ex
    }
}

/// The DL name Pellet prints (`Expressivity.toString`).
impl fmt::Display for Expressivity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_el() {
            f.write_str("EL")?;
            return if self.complex_sub_roles
                || self.reflexivity
                || self.domain
                || self.range
                || self.disjoint_classes
            {
                f.write_str("+")
            } else if self.role_hierarchy {
                f.write_str("H")
            } else {
                Ok(())
            };
        }
        let mut dl = String::from(if self.negation { "ALC" } else { "AL" });
        if self.transitivity {
            dl.push_str("R+");
        }
        if dl == "ALCR+" {
            dl = "S".into();
        }
        if self.complex_sub_roles {
            dl = "SR".into();
        } else if self.role_hierarchy {
            dl.push('H');
        }
        if self.has_nominal() {
            dl.push('O');
        }
        if self.inverse {
            dl.push('I');
        }
        if self.cardinality_q {
            dl.push('Q');
        } else if self.cardinality {
            dl.push('N');
        } else if self.functionality {
            dl.push('F');
        }
        if self.datatype {
            dl.push_str(if self.keys { "(Dk)" } else { "(D)" });
        }
        f.write_str(&dl)
    }
}

/// Pellet's `ELSyntaxUtils.isEL`: classes, `Nothing`, `Top`, conjunction and
/// existential restriction over a named role.
fn is_el_term(terms: &Terms, t: TermId) -> bool {
    match terms.get(t) {
        Term::Top | Term::Bottom | Term::Class(_) => true,
        Term::And(operands) => operands.iter().all(|&o| is_el_term(terms, o)),
        Term::Some(RoleExpr::Named(_), filler) => is_el_term(terms, *filler),
        _ => false,
    }
}

/// Pellet's `simplify(t)` is `Nothing`: the term reduces to `Nothing` by
/// removing `Top` and propagating `Nothing` through `And` (already done by
/// [`Terms::and`]) and `Some`.
fn is_bottom(terms: &Terms, t: TermId) -> bool {
    match terms.get(t) {
        Term::Bottom => true,
        Term::Some(_, filler) => is_bottom(terms, *filler),
        _ => false,
    }
}

/// Whether a role axiom mentions an inverse role.
pub(crate) fn has_inverse(axiom: &RoleAxiom) -> bool {
    match axiom {
        RoleAxiom::SubRole { sub, sup } | RoleAxiom::EquivalentRoles(sub, sup) => {
            sub.is_inverse() || sup.is_inverse()
        }
        RoleAxiom::SubRoleChain { chain, sup } => {
            sup.is_inverse() || chain.iter().any(|r| r.is_inverse())
        }
        RoleAxiom::Disjoint(r, s) => r.is_inverse() || s.is_inverse(),
        RoleAxiom::Transitive(r)
        | RoleAxiom::Reflexive(r)
        | RoleAxiom::Irreflexive(r)
        | RoleAxiom::Asymmetric(r)
        | RoleAxiom::Functional(r) => r.is_inverse(),
        RoleAxiom::Domain { role, .. } | RoleAxiom::Range { role, .. } => role.is_inverse(),
        RoleAxiom::Ignored => false,
    }
}

fn not_el_term(terms: &Terms, t: TermId) -> Result<(), NotEl> {
    if is_el_term(terms, t) {
        Ok(())
    } else {
        Err(NotEl(format!("{:?} is not an EL expression", terms.get(t))))
    }
}

/// Check the class axioms and collect `disjoint_classes`.
fn check_tbox<A: ForIRI>(kb: &KnowledgeBase<A>, ex: &mut Expressivity) -> Result<(), NotEl> {
    let terms = &kb.terms;
    for axiom in kb.tbox.iter() {
        match axiom {
            Axiom::SubClassOf { sub, sup } => {
                not_el_term(terms, *sub)?;
                not_el_term(terms, *sup)?;
                ex.disjoint_classes |= is_bottom(terms, *sup);
            }
            Axiom::EquivalentClasses(a, b) => {
                not_el_term(terms, *a)?;
                not_el_term(terms, *b)?;
                ex.disjoint_classes |= is_bottom(terms, *a) || is_bottom(terms, *b);
            }
            Axiom::DisjointClasses(members) => {
                ex.disjoint_classes = true;
                members.iter().try_for_each(|&m| not_el_term(terms, m))?;
            }
        }
    }
    Ok(())
}

/// The user roles: every named role but the built-in top and bottom (Pellet gives the bottom
/// data property no role either: `DataSomeValuesFrom(owl:bottomDataProperty ..)` is `ALC`).
fn user_roles<A: ForIRI>(kb: &KnowledgeBase<A>) -> Vec<RoleId> {
    let built_in = [
        TOP_OBJECT_PROPERTY,
        BOTTOM_OBJECT_PROPERTY,
        BOTTOM_DATA_PROPERTY,
    ]
    .map(|iri| kb.role_named(iri));
    kb.roles()
        .map(|(id, _)| id)
        .filter(|id| !built_in.contains(&Some(*id)))
        .collect()
}

/// Check the role axioms and collect the role flags. `roles` is the prepared
/// closure of `kb`'s role axioms.
fn check_rbox<A: ForIRI>(
    kb: &KnowledgeBase<A>,
    roles: &RoleBox,
    ex: &mut Expressivity,
) -> Result<(), NotEl> {
    for axiom in kb.rbox.iter() {
        if has_inverse(axiom) {
            return Err(NotEl("inverse roles are not EL".into()));
        }
        match axiom {
            RoleAxiom::Functional(_) => return Err(NotEl("functional roles are not EL".into())),
            RoleAxiom::Irreflexive(_) => {
                return Err(NotEl("irreflexive roles are not EL".into()));
            }
            RoleAxiom::Asymmetric(_) => return Err(NotEl("asymmetric roles are not EL".into())),
            RoleAxiom::Disjoint(..) => return Err(NotEl("disjoint roles are not EL".into())),
            RoleAxiom::Domain { class, .. } => {
                not_el_term(&kb.terms, *class)?;
                ex.domain = true;
            }
            // A data range is for the values of the property, which nothing here has.
            RoleAxiom::Range { role, .. } if kb.is_data_role(role.role()) => {}
            RoleAxiom::Range { class, .. } => {
                not_el_term(&kb.terms, *class)?;
                ex.range = true;
            }
            _ => {}
        }
    }
    for id in user_roles(kb) {
        let r = RoleExpr::Named(id);
        ex.transitivity |= roles.is_transitive(r);
        ex.reflexivity |= roles.is_reflexive(r);
        ex.complex_sub_roles |= roles.has_complex_sub_role(r);
        // Pellet puts `owl:bottomObjectProperty` below every role.
        ex.role_hierarchy = true;
    }
    Ok(())
}

/// Decide whether `kb` is within EL and collect the features found (Pellet
/// `ELExpressivityChecker.compute`). `roles` is [`KnowledgeBase::prepare_roles`].
///
/// Individuals are accepted when their types are EL, and are not a feature here (Pellet's EL
/// checker does not set it either). Irreflexive, asymmetric and disjoint roles are refused;
/// so are data restrictions and data assertions ([`KnowledgeBase::has_data_restrictions`]), where
/// Pellet refuses any data property.
pub fn el_expressivity<A: ForIRI>(
    kb: &KnowledgeBase<A>,
    roles: &RoleBox,
) -> Result<Expressivity, NotEl> {
    if kb.has_nominal_expressions {
        return Err(NotEl("nominals are not EL".into()));
    }
    if !kb.rules.is_empty() {
        return Err(NotEl("rules are not EL".into()));
    }
    if kb.has_data_restrictions {
        return Err(NotEl("data restrictions and assertions are not EL".into()));
    }
    let mut ex = Expressivity::default();
    for assertion in kb.abox.iter() {
        match assertion {
            Assertion::Class { class, .. } => not_el_term(&kb.terms, *class)?,
            Assertion::Role { role, .. } if role.is_inverse() => {
                return Err(NotEl("inverse roles are not EL".into()));
            }
            _ => {}
        }
    }
    check_tbox(kb, &mut ex)?;
    check_rbox(kb, roles, &mut ex)?;
    ex.role_hierarchy |= kb.has_annotation_hierarchy;
    Ok(ex)
}

/// Pellet's `ExpressivityChecker.prepare`: the EL flags if `kb` is EL, else the flags of
/// [`dl_expressivity`].
///
/// One more rule than [`el_expressivity`], which gates the EL classifier and so keeps the
/// ontologies it can handle: Pellet's EL checker looks at the individuals' types after
/// normalisation, where an existential restriction is a negation, so an individual with such
/// a type makes the ontology non-EL here (`ALC...`, not `EL...`). So does a declared data
/// property, which sets `datatype` in Pellet (`EL` becomes `AL..(D)`), while the gate accepts
/// it: no data axiom uses the property, so saturation gives the tableau's answers, and
/// declining would send such ontologies (many BioPortal ones) to the much slower tableau.
pub fn expressivity<A: ForIRI>(kb: &mut KnowledgeBase<A>) -> Expressivity {
    let roles = kb.prepare_roles();
    el_expressivity(kb, &roles)
        .ok()
        .filter(|_| individual_types_are_el(kb) && kb.declared_data_roles.is_empty())
        .unwrap_or_else(|| dl_expressivity(kb))
}

/// Pellet's `ELSyntaxUtils.isEL` of each individual type in its normalised form: names and
/// conjunctions of them.
fn individual_types_are_el<A: ForIRI>(kb: &KnowledgeBase<A>) -> bool {
    fn is_el(n: &Norm) -> bool {
        match n {
            Norm::Top | Norm::Bottom | Norm::Class(_) => true,
            Norm::And(operands) => operands.iter().all(is_el),
            _ => false,
        }
    }
    kb.abox.iter().all(|a| match a {
        Assertion::Class { class, .. } => is_el(&Norm::of(&kb.terms, *class)),
        _ => true,
    })
}

/// A term in the form Pellet's `ATermUtils.normalize` gives it, which is the form its
/// expressivity checker visits: only negation, conjunction, `all` and `min` are left. `Or`
/// becomes `not(and(not ..))`, `Some` `not(all(r, not ..))` and `Max` `not(min(n+1, ..))`, so
/// each of them counts as negation.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Norm {
    Top,
    Bottom,
    Class(TermId),
    Nominal(IndividualId),
    SelfRestriction,
    /// A named datatype, a literal value and a restricted datatype, kept as the term (two
    /// different ones are different operands of an `and`).
    Datatype(TermId),
    DataValue(TermId),
    RestrictedDatatype(TermId),
    Not(Box<Norm>),
    And(Vec<Norm>),
    /// `None` for a list of roles, which the checker does not look at.
    All(Option<RoleExpr>, Box<Norm>),
    Min(u32, RoleExpr, Box<Norm>),
}

impl Norm {
    fn not(inner: Norm) -> Norm {
        Norm::Not(Box::new(inner)).simplified()
    }

    /// Pellet `ATermUtils.simplify` for the node at the top (its children are simplified).
    fn simplified(self) -> Norm {
        match self {
            Norm::Not(inner) => match *inner {
                Norm::Not(twice) => twice.simplified(),
                // Pellet's `BOTTOM` is `not(TOP)`, so the negation of either is the other.
                Norm::Top => Norm::Bottom,
                Norm::Bottom => Norm::Top,
                Norm::Min(0, ..) => Norm::Bottom,
                inner => Norm::Not(Box::new(inner)),
            },
            Norm::And(conjuncts) => Norm::simplified_and(conjuncts),
            Norm::All(_, filler) if *filler == Norm::Top => Norm::Top,
            Norm::Min(0, ..) => Norm::Top,
            Norm::Min(_, _, filler) if *filler == Norm::Bottom => Norm::Bottom,
            other => other,
        }
    }

    fn simplified_and(conjuncts: Vec<Norm>) -> Norm {
        let (mut negations, mut set) = (Vec::new(), Vec::new());
        let mut pending: Vec<Norm> = conjuncts.into_iter().rev().collect();
        while let Some(c) = pending.pop() {
            match c {
                Norm::Top => {}
                Norm::Bottom => return Norm::Bottom,
                Norm::And(inner) => pending.extend(inner.into_iter().rev()),
                Norm::Not(_) => negations.push(c),
                c if !set.contains(&c) => set.push(c),
                _ => {}
            }
        }
        if negations
            .iter()
            .any(|n| matches!(n, Norm::Not(c) if set.contains(c)))
        {
            return Norm::Bottom;
        }
        match (set.len(), negations.len()) {
            (0, 0) => return Norm::Top,
            (0, 1) => return negations.remove(0),
            (1, 0) => return set.remove(0),
            _ => {}
        }
        negations.extend(set);
        Norm::And(negations)
    }

    /// Pellet `ATermUtils.normalize` of `t`.
    fn of(terms: &Terms, t: TermId) -> Norm {
        match terms.get(t) {
            Term::Top => Norm::Top,
            Term::Bottom => Norm::Bottom,
            Term::Class(_) => Norm::Class(t),
            Term::Nominal(i) => Norm::Nominal(*i),
            Term::SelfRestriction(_) => Norm::SelfRestriction,
            Term::Datatype(_) => Norm::Datatype(t),
            Term::DataValue(_) => Norm::DataValue(t),
            Term::RestrictedDatatype(..) => Norm::RestrictedDatatype(t),
            Term::Not(x) => Norm::of_not(terms, *x),
            Term::And(ops) => {
                Norm::And(ops.iter().map(|&o| Norm::of(terms, o)).collect()).simplified()
            }
            // not(and(negation of each operand))
            Term::Or(ops) => Norm::not(
                Norm::And(ops.iter().map(|&o| Norm::of_not(terms, o)).collect()).simplified(),
            ),
            Term::All(r, f) => Norm::All(Some(*r), Box::new(Norm::of(terms, *f))).simplified(),
            Term::AllChain(_, f) => Norm::All(None, Box::new(Norm::of(terms, *f))).simplified(),
            Term::NeighbourIn(..) => unreachable!("only in labels"),
            // not(all(r, not f))
            Term::Some(r, f) => {
                Norm::not(Norm::All(Some(*r), Box::new(Norm::of_not(terms, *f))).simplified())
            }
            Term::Min(n, r, f) => Norm::min(terms, *n, *r, *f),
            // not(min(n + 1, r, f))
            Term::Max(n, r, f) => Norm::not(Norm::min(terms, n + 1, *r, *f)),
        }
    }

    /// The normal form of `not t`.
    fn of_not(terms: &Terms, t: TermId) -> Norm {
        match terms.get(t) {
            Term::Class(_) => Norm::Not(Box::new(Norm::Class(t))),
            _ => Norm::not(Norm::of(terms, t)),
        }
    }

    fn min(terms: &Terms, n: u32, r: RoleExpr, f: TermId) -> Norm {
        Norm::Min(n, r, Box::new(Norm::of(terms, f))).simplified()
    }
}

/// Pellet's `DLExpressivityChecker.Visitor`.
struct Visitor<'a> {
    terms: &'a Terms,
    data_roles: &'a BTreeSet<RoleId>,
    ex: &'a mut Expressivity,
    /// Terms already visited: the flags only grow, so a second visit adds nothing.
    seen: HashSet<TermId>,
}

impl<'a> Visitor<'a> {
    fn new(terms: &'a Terms, data_roles: &'a BTreeSet<RoleId>, ex: &'a mut Expressivity) -> Self {
        Visitor {
            terms,
            data_roles,
            ex,
            seen: HashSet::new(),
        }
    }

    fn visit(&mut self, t: TermId) {
        if self.seen.insert(t) {
            self.walk(&Norm::of(self.terms, t));
        }
    }

    /// Pellet `visitRole`: an anonymous inverse is an inverse.
    fn role(&mut self, r: RoleExpr) {
        if let RoleExpr::Inverse(id) = r {
            self.ex.inverse = true;
            self.ex.anon_inverses.insert(id);
        }
    }

    fn walk(&mut self, n: &Norm) {
        match n {
            Norm::Top | Norm::Bottom | Norm::Class(_) | Norm::Datatype(_) => {}
            // Pellet `visitValue` on a literal.
            Norm::DataValue(_) => self.ex.user_defined_datatype = true,
            // Pellet `visitRestrictedDatatype`.
            Norm::RestrictedDatatype(_) => {
                self.ex.datatype = true;
                self.ex.user_defined_datatype = true;
            }
            Norm::Nominal(i) => {
                self.ex.nominals.insert(*i);
            }
            Norm::SelfRestriction => {
                self.ex.reflexivity = true;
                self.ex.irreflexivity = true;
            }
            Norm::Not(inner) => {
                self.ex.negation = true;
                self.walk(inner);
            }
            Norm::And(operands) => operands.iter().for_each(|o| self.walk(o)),
            Norm::All(r, filler) => {
                self.ex.all_values = true;
                if let Some(r) = *r {
                    self.role(r);
                }
                self.walk(filler);
            }
            Norm::Min(_, r, filler) => {
                self.role(*r);
                // A qualified restriction is `cardinality_q`, an unqualified one
                // `cardinality`; over a data role either is `cardinality_d`.
                if self.data_roles.contains(&r.role()) {
                    self.ex.cardinality_d = true;
                } else if **filler == Norm::Top {
                    self.ex.cardinality = true;
                } else {
                    self.ex.cardinality_q = true;
                }
                self.walk(filler);
            }
        }
    }
}

/// The flags of `kb` as the non-EL checker sets them (Pellet `DLExpressivityChecker.compute`,
/// after `ExpressivityChecker.prepare` forces `all_values`). Needs the prepared TBox and role
/// box, so builds them if they are stale.
pub fn dl_expressivity<A: ForIRI>(kb: &mut KnowledgeBase<A>) -> Expressivity {
    kb.ensure_prepared();
    let mut ex = Expressivity {
        all_values: true,
        individual: kb.individual_count() > 0,
        ..Expressivity::default()
    };
    let class_terms: Vec<TermId> = kb
        .classes()
        .filter_map(|(c, _)| kb.terms.find_class(c))
        .chain([kb.terms.top()])
        .collect();
    let user_roles = user_roles(kb);
    let bottom = kb.role_named(BOTTOM_OBJECT_PROPERTY);
    let prepared = kb.prepared.as_ref().expect("prepared");
    let roles = &prepared.roles;
    let data_roles = kb.all_data_roles();
    let mut visitor = Visitor::new(&kb.terms, &data_roles, &mut ex);

    for assertion in kb.abox.iter() {
        if let Assertion::Class { class, .. } = assertion {
            visitor.visit(*class);
        }
    }
    // Classes the TBox absorbed onto individuals (`{a} subClassOf C`, `some(r, {a}) subClassOf C`):
    // Pellet adds them to the ABox before it computes the expressivity, so a has-value on the left
    // of an axiom shows as `I` (the absorbed class is `all(r-, ..)`), and a union as negation.
    for &(_, class) in &prepared.absorbed {
        visitor.visit(class);
    }
    // What the tableau adds to a node of each class, and for `Top` the general axioms.
    for c in class_terms {
        for t in prepared
            .unfolder
            .unfold(visitor.terms, c)
            .collect::<Vec<_>>()
        {
            visitor.visit(t);
        }
    }
    for id in user_roles {
        let data = data_roles.contains(&id);
        // A data role has no inverse.
        let forms: &[RoleExpr] = if data {
            &[RoleExpr::Named(id)]
        } else {
            &[RoleExpr::Named(id), RoleExpr::Inverse(id)]
        };
        for &r in forms {
            let ex = &mut *visitor.ex;
            if data {
                ex.datatype = true;
            }
            if r.is_inverse() {
                // A named role below an anonymous inverse (`s <= r-`) is an inverse; so is an
                // inverse-functional role (its inverse is functional).
                ex.inverse |= roles
                    .sub_roles(r)
                    .iter()
                    .any(|s| matches!(s, RoleExpr::Named(n) if Some(*n) != bottom));
                ex.inverse |= roles.is_functional(r);
            }
            if roles.is_functional(r) {
                if data {
                    ex.functionality_d = true;
                } else {
                    ex.functionality = true;
                }
            }
            // The prepared roles have lost the transitivity and chains of a forced-simple role.
            ex.transitivity |= roles.is_transitive(r);
            ex.complex_sub_roles |= roles.has_complex_sub_role(r);
            ex.reflexivity |= roles.is_reflexive(r);
            ex.irreflexivity |= roles.is_irreflexive(r);
            ex.asymmetry |= roles.is_asymmetric(r);
            ex.disjoint_roles |= !roles.disjoint_roles(r).is_empty();
            // Pellet puts `owl:bottomObjectProperty` below every role.
            ex.role_hierarchy = true;

            let top = visitor.terms.top();
            let (domains, ranges) = (roles.domains(r), roles.ranges(r));
            if !domains.is_empty() && domains != [top] {
                visitor.ex.domain = true;
                domains.iter().for_each(|&d| visitor.visit(d));
            }
            if !ranges.is_empty() && ranges != [top] {
                visitor.ex.range = true;
                ranges.iter().for_each(|&d| visitor.visit(d));
            }
        }
    }
    // Ranges the TBox absorbed (`Top subClassOf all(r, C)`) are ranges of `r`.
    for &(r, c) in &prepared.ranges {
        if r.is_inverse() {
            visitor.ex.domain = true;
        } else {
            visitor.ex.range = true;
        }
        visitor.visit(c);
    }
    ex.role_hierarchy |= kb.has_annotation_hierarchy;
    // Blocking, caching and the order of classification stay as they are with inverse roles when
    // inverse axioms are left out of the role box, which only changes the models built.
    ex.inverse |= !prepared.grown.is_empty();
    ex
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kb::load::load;
    use crate::test_support::parse_ofn;

    fn check(body: &str) -> Result<Expressivity, NotEl> {
        let kb = load(&parse_ofn(body)).kb;
        el_expressivity(&kb, &kb.prepare_roles())
    }

    fn name(body: &str) -> String {
        check(body).unwrap().to_string()
    }

    #[test]
    fn plain_el() {
        let body = "SubClassOf(:A ObjectSomeValuesFrom(:r ObjectIntersectionOf(:B :C)))";
        // Pellet puts the bottom role under every role, so any role makes a hierarchy.
        assert_eq!(name(body), "ELH");
        assert_eq!(name("SubClassOf(:A :B)"), "EL");
        assert!(check(body).unwrap().is_el());
    }

    /// The printed name, as `expressivity` gives it.
    fn printed(body: &str) -> String {
        let mut kb = load(&parse_ofn(body)).kb;
        expressivity(&mut kb).to_string()
    }

    #[test]
    fn declared_data_property_is_datatype_in_the_name_only() {
        // Pellet's EL checker refuses any data property; ours gates the classifier on use.
        let body = "Declaration(DataProperty(:d)) SubClassOf(:A :B)";
        assert_eq!(printed(body), "ALH(D)");
        let kb = load(&parse_ofn(body)).kb;
        assert!(el_expressivity(&kb, &kb.prepare_roles()).is_ok());
    }

    /// TASK-163. Pellet absorbs a nominal (or `some(r, {a})`) on the left of an axiom onto the
    /// individual and then computes the expressivity, so the absorbed class counts: `I` for the
    /// `all(r-, ..)` of a has-value, negation for what a union or intersection leaves. A plain
    /// nominal (`{i} subClassOf C`) leaves only `C`: no nominal, no negation. Names are Pellet's
    /// (`gold-standard/profile-repros/nominal-absorb-*.ofn`, `run_repros.sh`).
    #[test]
    fn nominal_absorption_counts_in_the_name() {
        assert_eq!(printed("SubClassOf(ObjectOneOf(:i) :C)"), "AL");
        assert_eq!(
            printed("SubClassOf(ObjectUnionOf(ObjectOneOf(:i) :A) :C)"),
            "AL"
        );
        let has_value = "SubClassOf(ObjectHasValue(:r :i) :C)";
        assert_eq!(printed(has_value), "ALHI");
        let in_union = "SubClassOf(ObjectUnionOf(ObjectHasValue(:r :i) :A) :C)";
        assert_eq!(printed(in_union), "ALHI");
        let in_and = "SubClassOf(ObjectIntersectionOf(:A ObjectHasValue(:r :i)) :C)";
        assert_eq!(printed(in_and), "ALCHI");
        // Pellet says ALCO for `Thing = {s}`: the trivial `{s} subClassOf Thing` of the equivalence is
        // absorbed as `not(not(Thing))` and counted. We simplify it (docs/deviations.md).
        assert_eq!(
            printed("EquivalentClasses(<http://www.w3.org/2002/07/owl#Thing> ObjectOneOf(:s))"),
            "ALO"
        );
        // `some(r, Nothing)` is `Nothing`, no existential (WebOnt-Restriction-001).
        let empty =
            "ClassAssertion(ObjectSomeValuesFrom(:r <http://www.w3.org/2002/07/owl#Nothing>) :a)";
        assert_eq!(printed(empty), "ELH");
    }

    #[test]
    fn annotation_sub_property_is_a_role_hierarchy() {
        let body = "SubAnnotationPropertyOf(:p :q) SubClassOf(:A :B)";
        assert_eq!(printed(body), "ELH");
        assert_eq!(printed("SubClassOf(:A :B)"), "EL");
        let with_not = "SubAnnotationPropertyOf(:p :q) SubClassOf(:A ObjectComplementOf(:B))";
        assert_eq!(printed(with_not), "ALCH");
    }

    #[test]
    fn bottom_data_property_is_no_role() {
        let body = "ClassAssertion(DataSomeValuesFrom(\
            <http://www.w3.org/2002/07/owl#bottomDataProperty> <http://www.w3.org/2000/01/rdf-schema#Literal>) :i)";
        assert_eq!(printed(body), "ALC");
    }

    #[test]
    fn inverse_domain_and_range_keep_the_gate_open() {
        let body = "ObjectPropertyDomain(ObjectInverseOf(:r) :A) \
            ObjectPropertyRange(ObjectInverseOf(:r) :B)";
        let e = check(body).unwrap();
        assert!(e.is_el() && e.domain && e.range);
    }

    #[test]
    fn role_hierarchy_is_elh() {
        assert_eq!(name("SubObjectPropertyOf(:s :r)"), "ELH");
    }

    #[test]
    fn el_plus_features() {
        assert_eq!(name("ObjectPropertyDomain(:r :A)"), "EL+");
        assert_eq!(name("DisjointClasses(:A :B)"), "EL+");
        assert_eq!(
            name("SubClassOf(:A <http://www.w3.org/2002/07/owl#Nothing>)"),
            "EL+"
        );
        assert_eq!(
            name("SubClassOf(:A ObjectSomeValuesFrom(:r <http://www.w3.org/2002/07/owl#Nothing>))"),
            "EL+"
        );
        assert_eq!(name("ReflexiveObjectProperty(:r)"), "EL+");
        let transitive = check("TransitiveObjectProperty(:r)").unwrap();
        assert!(transitive.transitivity && !transitive.reflexivity);
        let chain = check("SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t)").unwrap();
        assert!(chain.complex_sub_roles);
        assert_eq!(chain.to_string(), "EL+");
    }

    #[test]
    fn range_is_reported() {
        let ex = check("ObjectPropertyRange(:r :A)").unwrap();
        assert!(ex.range && !ex.domain);
    }

    #[test]
    fn plain_equivalence_is_not_disjointness() {
        assert!(!check("EquivalentClasses(:A :B)").unwrap().disjoint_classes);
        assert!(
            check("EquivalentClasses(:A <http://www.w3.org/2002/07/owl#Nothing>)")
                .unwrap()
                .disjoint_classes
        );
    }

    #[test]
    fn individuals_are_not_a_feature_of_an_el_ontology() {
        // Pellet's EL checker does not set `hasIndividual`, and prints `EL`.
        let ex = check("ClassAssertion(:A :i)").unwrap();
        assert!(!ex.individual && ex.is_el());
        assert_eq!(ex.to_string(), "EL");
    }

    #[test]
    fn non_el_class_expressions_are_refused() {
        for sup in [
            "ObjectComplementOf(:B)",
            "ObjectUnionOf(:B :C)",
            "ObjectAllValuesFrom(:r :B)",
            "ObjectMinCardinality(2 :r :B)",
            "ObjectSomeValuesFrom(ObjectInverseOf(:r) :B)",
            "ObjectHasSelf(:r)",
        ] {
            assert!(check(&format!("SubClassOf(:A {sup})")).is_err(), "{sup}");
        }
        assert!(check("DisjointClasses(:A ObjectComplementOf(:B))").is_err());
        assert!(check("ObjectPropertyDomain(:r ObjectUnionOf(:A :B))").is_err());
        assert!(check("ClassAssertion(ObjectUnionOf(:A :B) :i)").is_err());
    }

    #[test]
    fn nominals_are_refused() {
        assert!(check("SubClassOf(:A ObjectOneOf(:i))").is_err());
        assert!(check("SubClassOf(:A ObjectHasValue(:r :i))").is_err());
    }

    #[test]
    fn inverse_roles_are_refused() {
        assert!(check("SubObjectPropertyOf(ObjectInverseOf(:s) :r)").is_err());
        assert!(check("ObjectPropertyAssertion(ObjectInverseOf(:r) :a :b)").is_err());
    }

    #[test]
    fn top_and_bottom_roles_are_not_a_hierarchy() {
        let body = "SubClassOf(:A ObjectSomeValuesFrom(<http://www.w3.org/2002/07/owl#bottomObjectProperty> :B))";
        assert_eq!(name(body), "EL");
    }

    /// Pellet's DL name for each, from `pellet consistency -v` on the same axioms (gold
    /// standard build, see docs/gold-standard.md).
    #[test]
    fn dl_names_agree_with_pellet() {
        let cases: &[(&str, &str)] = &[
        ("ClassAssertion(ObjectSomeValuesFrom(:r :B) :i)", "ALCH"), // x1
        ("ClassAssertion(ObjectIntersectionOf(:A :B) :i)", "EL"), // x2
        ("SubClassOf(:A ObjectAllValuesFrom(ObjectInverseOf(:r) :B))", "ALHI"), // all_inv
        ("AsymmetricObjectProperty(:r)", "ALH"), // asym
        ("AsymmetricObjectProperty(ObjectInverseOf(:r))", "ALH"), // asym_inv
        ("SubClassOf(:A ObjectSomeValuesFrom(<http://www.w3.org/2002/07/owl#bottomObjectProperty> :B))", "EL"), // bot_role
        ("ClassAssertion(ObjectAllValuesFrom(:r :A) :i)", "ALH"), // ca_all
        ("ClassAssertion(:A :i)\nSubClassOf(:B ObjectOneOf(:i))", "ALO"), // ca_nominal
        ("ClassAssertion(ObjectUnionOf(:A :B) :i)", "ALC"), // ca_union
        ("SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t)\nSubClassOf(:A ObjectSomeValuesFrom(:r :B))", "EL+"), // chain_el
        ("SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t)\nSubClassOf(:A ObjectUnionOf(:B :C))", "SR"), // chain_union
        ("Declaration(DataProperty(:d))\nFunctionalDataProperty(:d)", "ALH(D)"), // data_func
        ("Declaration(DataProperty(:d))\nSubClassOf(:A DataMaxCardinality(1 :d <http://www.w3.org/2000/01/rdf-schema#Literal>))", "ALCH(D)"), // data_max1
        ("Declaration(DataProperty(:d))\nSubClassOf(:A DataMinCardinality(2 :d <http://www.w3.org/2000/01/rdf-schema#Literal>))", "ALH(D)"), // data_min
        ("DifferentIndividuals(:i :j)", "EL"), // diff
        ("DisjointObjectProperties(:r :s)", "ALH"), // disj_props
        ("DisjointClasses(:A :B)", "EL+"), // disjcls
        ("DisjointClasses(:A :B)\nSubClassOf(:C ObjectAllValuesFrom(:r :A))", "ALCH"), // disjcls_all
        ("DisjointUnion(:A :B :C)", "ALC"), // disjunion
        ("ObjectPropertyDomain(:r :A)", "EL+"), // dom_only
        ("ObjectPropertyDomain(:r :A)\nObjectPropertyRange(:r :B)\nSubClassOf(:A ObjectUnionOf(:B :C))", "ALCH"), // dom_range_union
        ("EquivalentObjectProperties(:r ObjectInverseOf(:s))", "ALHI"), // eq_inv
        ("EquivalentObjectProperties(:r :s)", "ELH"), // eqprops
        ("EquivalentClasses(:A ObjectComplementOf(:B))", "ALC"), // equiv_not
        ("SubClassOf(:A ObjectExactCardinality(3 :r))", "ALCHN"), // exact
        ("SubClassOf(:A ObjectExactCardinality(1 :r))", "ALCHN"), // exact1
        ("SubClassOf(:A ObjectExactCardinality(2 :r :B))", "ALCHQ"), // exactq
        ("FunctionalObjectProperty(:r)\nSubClassOf(:A ObjectSomeValuesFrom(:r :B))", "ALCHF"), // func_el
        ("FunctionalObjectProperty(:r)\nInverseFunctionalObjectProperty(:r)", "ALHIF"), // func_inv_both
        ("FunctionalObjectProperty(:r)\nSubClassOf(:A ObjectUnionOf(:B :C))", "ALCHF"), // func_union
        ("SubClassOf(ObjectIntersectionOf(:A :B) :C)", "EL"), // gci_and
        ("SubClassOf(ObjectSomeValuesFrom(:r :A) :C)", "ELH"), // gci_some
        ("SubClassOf(:A ObjectHasValue(:r :i))", "ALCHO"), // hasvalue
        ("SubClassOf(:A ObjectHasValue(ObjectInverseOf(:r) :i))", "ALCHOI"), // hasvalue_inv
        ("InverseObjectProperties(:r :s)\nSubClassOf(:A ObjectSomeValuesFrom(:r :B))", "ALCHI"), // inv_axiom
        ("SubClassOf(:A ObjectSomeValuesFrom(ObjectInverseOf(:r) :B))", "ALCHI"), // inv_some
        ("InverseFunctionalObjectProperty(:r)\nSubClassOf(:A ObjectUnionOf(:B :C))", "ALCHIF"), // invfunc
        ("IrreflexiveObjectProperty(:r)", "ALH"), // irrefl
        ("SubClassOf(:A ObjectMaxCardinality(0 :r :B))", "ALCHQ"), // max0q
        ("SubClassOf(:A ObjectMaxCardinality(1 :r))", "ALCHN"), // max1
        ("SubClassOf(:A ObjectMaxCardinality(2 :r))", "ALCHN"), // max2
        ("SubClassOf(:A ObjectMinCardinality(1 :r))", "ALHN"), // min1
        ("SubClassOf(:A ObjectMinCardinality(2 :r))", "ALHN"), // min2
        ("SubClassOf(ObjectComplementOf(ObjectAllValuesFrom(:r :B)) :A)", "ALCH"), // not_all
        ("SubClassOf(:A ObjectComplementOf(ObjectMinCardinality(2 :r)))", "ALCHN"), // not_min
        ("SubClassOf(:A ObjectComplementOf(ObjectSomeValuesFrom(:r :B)))", "ALCH"), // not_some
        ("Declaration(ObjectProperty(:r))\nSubClassOf(:A :B)", "ELH"), // obj_decl_only
        ("SubClassOf(:A ObjectOneOf(:i))", "ALO"), // oneof1
        ("SubClassOf(:A ObjectOneOf(:i :j))", "ALCO"), // oneof2
        ("SubClassOf(:A ObjectMaxCardinality(1 :r :B))", "ALCHQ"), // qmax1
        ("SubClassOf(:A ObjectMinCardinality(2 :r :B))", "ALHQ"), // qmin
        ("ObjectPropertyAssertion(:r :i :j)\nClassAssertion(ObjectComplementOf(:A) :j)", "ALCH"), // ra_only
        ("SubClassOf(<http://www.w3.org/2002/07/owl#Thing> ObjectAllValuesFrom(:r :A))", "ALH"), // range_all
        ("ObjectPropertyRange(:r :A)", "EL+"), // range_only
        ("ReflexiveObjectProperty(:r)", "EL+"), // refl_only
        ("ReflexiveObjectProperty(:r)\nSubClassOf(:A ObjectUnionOf(:B :C))", "ALCH"), // refl_union
        ("TransitiveObjectProperty(:r)\nSubClassOf(:A ObjectUnionOf(:B :C))", "SH"), // s
        ("SameIndividual(:i :j)", "EL"), // same
        ("SubClassOf(:A ObjectHasSelf(:r))", "ALH"), // self
        ("TransitiveObjectProperty(:t)\nSubObjectPropertyOf(ObjectPropertyChain(:r :s) :q)\nSubClassOf(:A ObjectMinCardinality(2 :q :B))\nSubClassOf(:B ObjectOneOf(:i))\nSubObjectPropertyOf(:s ObjectInverseOf(:u))\nIrreflexiveObjectProperty(:q)", "ALR+HOIQ"), // sroiq
        ("SubObjectPropertyOf(:s :r)\nSubClassOf(:A ObjectUnionOf(:B :C))", "ALCH"), // sub_h_union
        ("SubObjectPropertyOf(:s ObjectInverseOf(:r))\nSubClassOf(:A ObjectUnionOf(:B :C))", "ALCHI"), // sub_inv
        ("SymmetricObjectProperty(:r)\nSubClassOf(:A ObjectSomeValuesFrom(:r :B))", "ALCHI"), // sym
        ("SymmetricObjectProperty(:r)\nSubClassOf(:A ObjectUnionOf(:B :C))", "ALCHI"), // sym_union
        ("SubClassOf(:A ObjectSomeValuesFrom(<http://www.w3.org/2002/07/owl#topObjectProperty> :B))", "EL"), // top_role
        ("SubClassOf(:A ObjectAllValuesFrom(<http://www.w3.org/2002/07/owl#topObjectProperty> :B))", "AL"), // top_role_all
        ("TransitiveObjectProperty(:r)\nSubClassOf(:A ObjectAllValuesFrom(:r :B))", "ALR+H"), // trans_all
        ("TransitiveObjectProperty(ObjectInverseOf(:r))\nSubClassOf(:A ObjectAllValuesFrom(:r :B))", "ALR+H"), // trans_inv_all
        ("TransitiveObjectProperty(:r)", "ELH"), // trans_only
        ];
        for (body, expected) in cases {
            let kb = load(&parse_ofn(body)).kb;
            assert_eq!(expressivity(&mut { kb }).to_string(), *expected, "{body}");
        }
    }

    #[test]
    fn the_flags_behind_the_name() {
        let ex = |body: &str| expressivity(&mut load(&parse_ofn(body)).kb);
        let e = ex("SubClassOf(:A ObjectOneOf(:i :j))");
        assert!(e.negation && e.all_values && e.has_nominal() && e.nominals.len() == 2);
        let e = ex("SubClassOf(:A ObjectAllValuesFrom(ObjectInverseOf(:r) :B))");
        assert!(e.inverse && e.anon_inverses.len() == 1 && !e.negation);
        let e = ex("SubClassOf(:A ObjectHasSelf(:r))");
        assert!(e.reflexivity && e.irreflexivity);
        let e = ex("InverseFunctionalObjectProperty(:r)");
        assert!(e.inverse && e.functionality);
        let e = ex("DisjointObjectProperties(:r :s)");
        assert!(e.disjoint_roles && !e.individual);
        let e = ex("ClassAssertion(:A :i)\nSubClassOf(:A ObjectComplementOf(:B))");
        assert!(e.individual);
    }

    #[test]
    fn data_range_terms_set_the_datatype_flags() {
        use crate::terms::{DatatypeId, Facet, Literal};
        let lit = |v: &str| Literal {
            lexical: v.into(),
            lang: "".into(),
            datatype: DatatypeId(0),
        };
        let d = RoleId(0);
        let flags = |build: &dyn Fn(&mut Terms) -> TermId| {
            let mut terms = Terms::new();
            let t = build(&mut terms);
            let roles = BTreeSet::from([d]);
            let mut ex = Expressivity::default();
            Visitor::new(&terms, &roles, &mut ex).visit(t);
            ex
        };
        // A named datatype sets nothing; a value is a user-defined datatype (Pellet `visitValue`).
        let e = flags(&|t| {
            let dt = t.datatype(DatatypeId(0));
            t.some(RoleExpr::Named(d), dt)
        });
        assert!(!e.datatype && !e.user_defined_datatype && e.negation);
        let e = flags(&|t| t.data_has_value(RoleExpr::Named(d), lit("1")));
        assert!(e.user_defined_datatype && !e.datatype);
        let e = flags(&|t| {
            let r = t.restricted_datatype(
                DatatypeId(0),
                vec![Facet {
                    iri: "minInclusive".into(),
                    value: lit("1"),
                }],
            );
            t.all(RoleExpr::Named(d), r)
        });
        assert!(e.datatype && e.user_defined_datatype && e.all_values);
        // `DataOneOf` is a union, so it counts as negation.
        let e = flags(&|t| t.data_one_of([lit("1"), lit("2")]));
        assert!(e.negation && e.user_defined_datatype);
    }

    #[test]
    fn data_roles_set_the_data_flags() {
        let ex = |body: &str| expressivity(&mut load(&parse_ofn(body)).kb);
        let literal = "<http://www.w3.org/2000/01/rdf-schema#Literal>";
        let e = ex(&format!(
            "SubClassOf(:A DataMinCardinality(2 :d {literal}))"
        ));
        assert!(e.datatype && e.cardinality_d && !e.cardinality);
        let e = ex("FunctionalDataProperty(:d)");
        assert!(e.datatype && e.functionality_d && !e.functionality);
    }

    #[test]
    fn simple_roles_ignore_their_chains_and_transitivity() {
        let ex = |body: &str| expressivity(&mut load(&parse_ofn(body)).kb);
        let e = ex("TransitiveObjectProperty(:q)\nSubClassOf(:A ObjectMinCardinality(2 :q :B))");
        assert!(!e.transitivity);
        let e = ex("TransitiveObjectProperty(:q)\nSubClassOf(:A ObjectUnionOf(:B :C))");
        assert!(e.transitivity);
    }

    #[test]
    fn with_term_adds_the_flags_of_a_concept() {
        let mut kb = load(&parse_ofn("SubClassOf(:A :B)")).kb;
        let base = expressivity(&mut kb);
        assert!(base.is_el());
        let (a, r) = (
            kb.terms.find_class(crate::terms::ClassId(0)).unwrap(),
            RoleExpr::Named(crate::terms::RoleId(0)),
        );
        let some = kb.terms.some(r.inverse(), a);
        let with = base.with_term(&kb, some);
        assert!(with.inverse && with.negation && !with.is_el());
        assert!(base.is_el(), "the base is unchanged");
    }
}

//! What the library-API conformance adapters share: loading an exported W3C test, lowering the
//! conclusion's axioms to [`Goal`]s, and turning an [`Engine`]'s answers into the test verdict.
//!
//! An adapter is run as `adapter TEST_DIR KIND` (a directory of `data/export/`, and the test kind
//! of the manifest) and prints the verdict as its last line: `consistent`, `inconsistent`,
//! `entailed`, `not-entailed` or `unsupported REASON`. A line `left-out WHAT` comes first if the
//! reasoner says it ignored part of the premise. A load or reasoner error goes to stderr (exit 1).

use std::{fs::File, io::BufReader, path::Path, process::ExitCode};

use horned_owl::model::{
    Build, ClassExpression as CE, Component as C, DataProperty, DataRange, Individual, Literal,
    MutableOntology, NamedIndividual, ObjectPropertyExpression as OPE, RcStr,
    SubObjectPropertyExpression as Sub,
};
use horned_owl::ontology::set::SetOntology;

pub type Ontology = SetOntology<RcStr>;
type Class = CE<RcStr>;
type Property = OPE<RcStr>;
type Name = NamedIndividual<RcStr>;
type DProperty = DataProperty<RcStr>;

const THING: &str = "http://www.w3.org/2002/07/owl#Thing";
const NOTHING: &str = "http://www.w3.org/2002/07/owl#Nothing";
const LITERAL: &str = "http://www.w3.org/2000/01/rdf-schema#Literal";

/// One thing the premise must entail for it to entail a conclusion axiom.
#[derive(Debug)]
pub enum Goal {
    SubClass(Class, Class),
    Range(Property, Class),
    Instance(Name, Class),
    Same(Name, Name),
    Different(Name, Name),
    Value(Property, Name, Name),
    NotValue(Property, Name, Name),
    /// A property chain (of length one for a plain sub-property) below a property.
    SubProperty(Vec<Property>, Property),
    DisjointProperties(Property, Property),
    DataValue(DProperty, Name, Literal<RcStr>),
    NotDataValue(DProperty, Name, Literal<RcStr>),
    SubDataProperty(DProperty, DProperty),
    DisjointDataProperties(DProperty, DProperty),
}

#[derive(Debug)]
pub enum Answer {
    Yes,
    No,
    Unsupported(String),
}

impl From<bool> for Answer {
    fn from(b: bool) -> Self {
        if b { Answer::Yes } else { Answer::No }
    }
}

pub trait Engine {
    fn new(premise: Ontology) -> Self;
    /// What of the premise the reasoner says it ignored, if it says.
    fn left_out(&self) -> Option<String> {
        None
    }
    fn consistent(&self) -> Result<bool, String>;
    /// Whether the (consistent) premise entails `goal`.
    fn holds(&self, goal: &Goal) -> Result<Answer, String>;
}

/// `onto` with `extra` added.
pub fn extended(onto: &Ontology, extra: impl IntoIterator<Item = C<RcStr>>) -> Ontology {
    let mut out = onto.clone();
    for c in extra {
        out.insert(c);
    }
    out
}

pub fn thing() -> Class {
    CE::Class(Build::new_rc().class(THING))
}

pub fn nothing() -> Class {
    CE::Class(Build::new_rc().class(NOTHING))
}

pub fn some(p: &Property, filler: Class) -> Class {
    CE::ObjectSomeValuesFrom {
        ope: p.clone(),
        bce: Box::new(filler),
    }
}

fn inverse(p: &Property) -> Property {
    match p {
        OPE::ObjectProperty(p) => OPE::InverseObjectProperty(p.clone()),
        OPE::InverseObjectProperty(p) => OPE::ObjectProperty(p.clone()),
    }
}

fn at_most_one(p: Property) -> Class {
    CE::ObjectMaxCardinality {
        n: 1,
        ope: p,
        bce: Box::new(thing()),
    }
}

fn literal_range() -> DataRange<RcStr> {
    DataRange::Datatype(Build::new_rc().datatype(LITERAL))
}

fn named(i: &Individual<RcStr>) -> Result<Name, String> {
    match i {
        Individual::Named(n) => Ok(n.clone()),
        Individual::Anonymous(_) => Err("anonymous individual in the conclusion".into()),
    }
}

/// Both directions between neighbours: enough for an n-ary equivalence.
fn equivalent<T: Clone>(xs: &[T], goal: impl Fn(T, T) -> Goal) -> Vec<Goal> {
    xs.windows(2)
        .flat_map(|w| {
            [
                goal(w[0].clone(), w[1].clone()),
                goal(w[1].clone(), w[0].clone()),
            ]
        })
        .collect()
}

fn pairwise<T: Clone>(xs: &[T], goal: impl Fn(T, T) -> Goal) -> Vec<Goal> {
    let goal = &goal;
    xs.iter()
        .enumerate()
        .flat_map(|(i, a)| xs[i + 1..].iter().map(move |b| goal(a.clone(), b.clone())))
        .collect()
}

fn disjoint_classes(a: Class, b: Class) -> Goal {
    Goal::SubClass(CE::ObjectIntersectionOf(vec![a, b]), nothing())
}

/// The goals whose conjunction is the conclusion axiom (none for a non-logical one), or why it
/// cannot be asked.
fn lower(axiom: &C<RcStr>) -> Result<Vec<Goal>, String> {
    use Goal as G;
    let sub_property = |a: Property, b: Property| G::SubProperty(vec![a], b);
    Ok(match axiom {
        C::SubClassOf(a) => vec![G::SubClass(a.sub.clone(), a.sup.clone())],
        C::EquivalentClasses(a) => equivalent(&a.0, G::SubClass),
        C::DisjointClasses(a) => pairwise(&a.0, disjoint_classes),
        C::DisjointUnion(a) => {
            let defined = [CE::Class(a.0.clone()), CE::ObjectUnionOf(a.1.clone())];
            let mut goals = equivalent(&defined, G::SubClass);
            goals.extend(pairwise(&a.1, disjoint_classes));
            goals
        }
        C::ClassAssertion(a) => vec![G::Instance(named(&a.i)?, a.ce.clone())],
        C::SameIndividual(a) => {
            let names = a.0.iter().map(named).collect::<Result<Vec<_>, _>>()?;
            names
                .windows(2)
                .map(|w| G::Same(w[0].clone(), w[1].clone()))
                .collect()
        }
        C::DifferentIndividuals(a) => {
            let names = a.0.iter().map(named).collect::<Result<Vec<_>, _>>()?;
            pairwise(&names, G::Different)
        }
        C::ObjectPropertyAssertion(a) => {
            vec![G::Value(a.ope.clone(), named(&a.from)?, named(&a.to)?)]
        }
        C::NegativeObjectPropertyAssertion(a) => {
            vec![G::NotValue(a.ope.clone(), named(&a.from)?, named(&a.to)?)]
        }
        C::DataPropertyAssertion(a) => {
            vec![G::DataValue(a.dp.clone(), named(&a.from)?, a.to.clone())]
        }
        C::NegativeDataPropertyAssertion(a) => {
            vec![G::NotDataValue(a.dp.clone(), named(&a.from)?, a.to.clone())]
        }
        C::SubObjectPropertyOf(a) => vec![G::SubProperty(
            match &a.sub {
                Sub::ObjectPropertyChain(chain) => chain.clone(),
                Sub::ObjectPropertyExpression(p) => vec![p.clone()],
            },
            a.sup.clone(),
        )],
        C::EquivalentObjectProperties(a) => equivalent(&a.0, sub_property),
        C::DisjointObjectProperties(a) => pairwise(&a.0, G::DisjointProperties),
        C::InverseObjectProperties(a) => {
            let p = OPE::ObjectProperty(a.0.clone());
            let q = OPE::InverseObjectProperty(a.1.clone());
            equivalent(&[p, q], sub_property)
        }
        C::ObjectPropertyDomain(a) => {
            vec![G::SubClass(some(&a.ope, thing()), a.ce.clone())]
        }
        C::ObjectPropertyRange(a) => vec![G::Range(a.ope.clone(), a.ce.clone())],
        C::FunctionalObjectProperty(a) => vec![G::SubClass(thing(), at_most_one(a.0.clone()))],
        C::InverseFunctionalObjectProperty(a) => {
            vec![G::SubClass(thing(), at_most_one(inverse(&a.0)))]
        }
        C::ReflexiveObjectProperty(a) => {
            vec![G::SubClass(thing(), CE::ObjectHasSelf(a.0.clone()))]
        }
        C::IrreflexiveObjectProperty(a) => {
            vec![G::SubClass(CE::ObjectHasSelf(a.0.clone()), nothing())]
        }
        C::SymmetricObjectProperty(a) => vec![sub_property(a.0.clone(), inverse(&a.0))],
        C::AsymmetricObjectProperty(a) => {
            vec![G::DisjointProperties(a.0.clone(), inverse(&a.0))]
        }
        C::TransitiveObjectProperty(a) => {
            vec![G::SubProperty(vec![a.0.clone(), a.0.clone()], a.0.clone())]
        }
        C::SubDataPropertyOf(a) => vec![G::SubDataProperty(a.sub.clone(), a.sup.clone())],
        C::EquivalentDataProperties(a) => equivalent(&a.0, G::SubDataProperty),
        C::DisjointDataProperties(a) => pairwise(&a.0, G::DisjointDataProperties),
        C::DataPropertyDomain(a) => vec![G::SubClass(
            CE::DataSomeValuesFrom {
                dp: a.dp.clone(),
                dr: literal_range(),
            },
            a.ce.clone(),
        )],
        C::DataPropertyRange(a) => vec![G::SubClass(
            thing(),
            CE::DataAllValuesFrom {
                dp: a.dp.clone(),
                dr: a.dr.clone(),
            },
        )],
        C::FunctionalDataProperty(a) => vec![G::SubClass(
            thing(),
            CE::DataMaxCardinality {
                n: 1,
                dp: a.0.clone(),
                dr: literal_range(),
            },
        )],
        C::HasKey(_) => return Err("HasKey conclusion".into()),
        C::DatatypeDefinition(_) => return Err("DatatypeDefinition conclusion".into()),
        C::Rule(_) => return Err("SWRL rule conclusion".into()),
        _ => Vec::new(),
    })
}

fn load(path: &Path) -> Result<Ontology, String> {
    let fail = |e: String| format!("parse error in {}: {e}", path.display());
    let file = File::open(path).map_err(|e| fail(e.to_string()))?;
    horned_owl::io::ofn::reader::read(BufReader::new(file), Default::default())
        .map(|(o, _)| o)
        .map_err(|e| fail(e.to_string()))
}

/// Whether `engine`'s consistent premise entails every axiom of `conclusion`. One goal that does
/// not hold settles it, whatever else could not be asked.
fn entailment<E: Engine>(engine: &E, conclusion: &Ontology) -> Result<Answer, String> {
    let mut unsupported = None;
    for axiom in conclusion.iter() {
        let goals = match lower(&axiom.component) {
            Ok(goals) => goals,
            Err(why) => {
                unsupported = Some(why);
                continue;
            }
        };
        for goal in &goals {
            match engine.holds(goal)? {
                Answer::Yes => {}
                Answer::No => return Ok(Answer::No),
                Answer::Unsupported(why) => unsupported = Some(why),
            }
        }
    }
    Ok(unsupported.map_or(Answer::Yes, Answer::Unsupported))
}

fn verdict<E: Engine>(dir: &Path, kind: &str) -> Result<String, String> {
    let engine = E::new(load(&dir.join("premise.ofn"))?);
    if let Some(what) = engine.left_out() {
        println!("left-out {what}");
    }
    let consistent = engine.consistent()?;
    Ok(match kind {
        "consistency" | "inconsistency" => if consistent {
            "consistent"
        } else {
            "inconsistent"
        }
        .into(),
        "entailment" | "non-entailment" => {
            // An inconsistent premise entails everything.
            let answer = if consistent {
                entailment(&engine, &load(&dir.join("conclusion.ofn"))?)?
            } else {
                Answer::Yes
            };
            match answer {
                Answer::Yes => "entailed".into(),
                Answer::No => "not-entailed".into(),
                Answer::Unsupported(why) => format!("unsupported {why}"),
            }
        }
        _ => return Err(format!("unknown test kind {kind}")),
    })
}

/// The `main` of an adapter binary.
pub fn run<E: Engine>() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [dir, kind] = args.as_slice() else {
        eprintln!("usage: adapter TEST_DIR KIND");
        return ExitCode::from(2);
    };
    match verdict::<E>(Path::new(dir), kind) {
        Ok(line) => {
            println!("{line}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{}", e.replace(['\n', '\t'], " "));
            ExitCode::FAILURE
        }
    }
}

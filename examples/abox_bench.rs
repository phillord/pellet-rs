//! Times the individual queries of `gold-standard/gen_abox.py` ontologies (TASK-166): instances of
//! class expressions, and same, different and property value queries. Run with `PELLET_PROF=1` to
//! count the tableau runs over the ABox; `abox_bench FILE setup` only builds the realisation, to
//! subtract, and `abox_bench FILE WORD` runs only the queries whose label contains WORD
//! (`instances`, `same`, `different`, `values`).
//!
//! usage: abox_bench FILE [setup|WORD]

use std::time::Instant;

use horned_owl::io::{ofn, ParserConfiguration};
use horned_owl::model::{
    Build, Class, ClassExpression, ObjectProperty, ObjectPropertyExpression, RcStr, IRI,
};
use pellet::PelletReasoner;

fn iri(name: &str) -> IRI<RcStr> {
    Build::<RcStr>::new().iri(format!("http://example.org/gen#{name}"))
}

fn class(name: &str) -> ClassExpression<RcStr> {
    ClassExpression::Class(Class(iri(name)))
}

fn role(name: &str) -> ObjectPropertyExpression<RcStr> {
    ObjectPropertyExpression::ObjectProperty(ObjectProperty(iri(name)))
}

fn some(r: &str, c: ClassExpression<RcStr>) -> ClassExpression<RcStr> {
    ClassExpression::ObjectSomeValuesFrom {
        ope: role(r),
        bce: Box::new(c),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let text = std::fs::read(&args[1]).unwrap();
    let (ontology, _) = ofn::reader::read(
        &mut text.as_slice(),
        ParserConfiguration::new(Build::<RcStr>::new()),
    )
    .unwrap();
    let mut r = PelletReasoner::new(ontology);
    let start = Instant::now();
    r.is_consistent().unwrap();
    // The first query realises the ABox.
    r.is_instance_of(&iri("i0"), &class("C0")).unwrap();
    println!("setup {:.2}s", start.elapsed().as_secs_f64());
    if args.get(2).is_some_and(|m| m == "setup") {
        eprint!("{}", pellet::prof::report());
        return;
    }
    let wanted = |label: &str| args.get(2).is_none_or(|w| label.contains(w.as_str()));
    let negated = ClassExpression::ObjectComplementOf(Box::new(class("C5")));
    let expressions = [
        ("some(r,C5)", some("r", class("C5"))),
        ("some(r,C14)", some("r", class("C14"))),
        ("some(r,some(r,C7))", some("r", some("r", class("C7")))),
        ("some(r,not C5)", some("r", negated)),
        (
            "all(r,C4)",
            ClassExpression::ObjectAllValuesFrom {
                ope: role("r"),
                bce: Box::new(class("C4")),
            },
        ),
    ];
    for (name, e) in expressions
        .iter()
        .filter(|(n, _)| wanted(&format!("instances {n}")))
    {
        let t = Instant::now();
        let found = r.instances(e, false).unwrap();
        println!(
            "instances {name}: {} in {:.2}s",
            found.len(),
            t.elapsed().as_secs_f64()
        );
        let digest: Vec<_> = found.iter().map(|i| i.to_string()).collect();
        println!("  {}", digest.join(" "));
    }
    for who in ["i0", "i10", "i20", "i21", "i33"] {
        let t = Instant::now();
        let mut line = format!("{who}:");
        let mut lists = Vec::new();
        if wanted("same") {
            lists.push(r.same_individuals(&iri(who)).unwrap().unwrap());
            line += &format!(" same {}", lists.last().unwrap().len());
        }
        if wanted("different") {
            lists.push(r.different_individuals(&iri(who)).unwrap().unwrap());
            line += &format!(" different {}", lists.last().unwrap().len());
        }
        if wanted("values") {
            lists.push(r.property_values(&iri(who), &role("r")).unwrap().unwrap());
            line += &format!(" values {}", lists.last().unwrap().len());
        }
        println!("{line} in {:.2}s", t.elapsed().as_secs_f64());
        for s in lists {
            let v: Vec<_> = s.iter().map(|i| i.to_string()).collect();
            println!("  {}", v.join(" "));
        }
    }
    eprint!("{}", pellet::prof::report());
}

//! Classifies the named classes of each `.ofn` file given with the tableau only (never the EL
//! classifier), printing what `pellet-rs classify --format tsv` prints on the EL path so the two can
//! be compared with `diff`: `unsat TAB C` for an unsatisfiable class, else `sub TAB C TAB D` for
//! every other class D (not owl:Thing) that C is subsumed by, and `sub TAB owl:Thing TAB D` for each D equivalent to owl:Thing. Used to tell an EL classifier bug
//! from a Pellet defect (TASK-156).
//! Usage: cargo run --release --example tableau_classify FILE.ofn...
use horned_owl::io::{ofn, ParserConfiguration};
use horned_owl::model::RcStr;
use pellet::kb::load::load;
use pellet::reasoner::Ontology;

fn main() {
    for path in std::env::args().skip(1) {
        println!("FILE\t{path}");
        let text = std::fs::read_to_string(&path).unwrap();
        let cfg = ParserConfiguration::<RcStr>::default();
        let (ontology, _): (Ontology, _) = ofn::reader::read(&mut text.as_bytes(), cfg).unwrap();
        let mut kb = load(&ontology).kb;
        let classes: Vec<_> = kb
            .classes()
            .map(|(id, iri)| (id, iri.to_string()))
            .collect();
        let mut lines = Vec::new();
        for (a, a_iri) in &classes {
            let at = kb.terms.class(*a);
            if !kb.is_satisfiable(at).unwrap() {
                lines.push(format!("unsat\t{a_iri}"));
                continue;
            }
            for (b, b_iri) in &classes {
                let bt = kb.terms.class(*b);
                if a != b && kb.is_subclass_of(at, bt).unwrap() {
                    lines.push(format!("sub\t{a_iri}\t{b_iri}"));
                }
            }
        }
        // owl:Thing is subsumed by the classes equivalent to it.
        let top = kb.terms.top();
        for (b, b_iri) in &classes {
            let bt = kb.terms.class(*b);
            if kb.is_subclass_of(top, bt).unwrap() {
                lines.push(format!("sub\thttp://www.w3.org/2002/07/owl#Thing\t{b_iri}"));
            }
        }
        lines.sort();
        for l in lines {
            println!("{l}");
        }
    }
}

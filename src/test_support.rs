//! Helpers shared by the unit tests.

use horned_owl::io::{ofn, ParserConfiguration};
use horned_owl::model::RcStr;

use crate::reasoner::Ontology;

/// Parse `body` as the axioms of an ontology in functional syntax, with `:` bound to
/// `http://example.org/t#`.
pub fn parse_ofn(body: &str) -> Ontology {
    let text =
        format!("Prefix(:=<http://example.org/t#>)\nOntology(<http://example.org/t>\n{body}\n)");
    let cfg = ParserConfiguration::<RcStr>::default();
    ofn::reader::read(&mut text.as_bytes(), cfg).unwrap().0
}

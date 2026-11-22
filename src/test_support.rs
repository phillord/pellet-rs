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

/// Run `f` on a thread with a stack of 256 KB, far less than the 8 MB of a main thread, so
/// that a recursion to the depth of a modest input overflows it.
pub fn on_small_stack<R: Send + 'static>(f: impl FnOnce() -> R + Send + 'static) -> R {
    std::thread::Builder::new()
        .stack_size(256 << 10)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap()
}

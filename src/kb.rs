//! Knowledge base, ABox and RBox (Pellet `org.mindswap.pellet`).

use horned_owl::model::ForIRI;
use std::marker::PhantomData;

/// Placeholder knowledge base, generic over the IRI representation.
#[derive(Debug, Default)]
pub struct KnowledgeBase<A: ForIRI> {
    _iri: PhantomData<A>,
}

impl<A: ForIRI> KnowledgeBase<A> {
    pub fn new() -> Self {
        Self { _iri: PhantomData }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use horned_owl::model::ArcStr;

    #[test]
    fn builds_with_arcstr() {
        let _kb: KnowledgeBase<ArcStr> = KnowledgeBase::new();
    }
}

import java.io.File;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.formats.FunctionalSyntaxDocumentFormat;
import org.semanticweb.owlapi.model.*;

/** Reads the ontology in args[0] (any syntax OWL API 3 parses, imports not followed) and writes it as
 * functional syntax to the last argument: what Pellet's own loader sees of an RDF file that horned-owl refuses.
 * With several inputs (TASK-222: a premise and the documents it imports, which the OWL API cannot load as an
 * import closure when they import each other) the axioms of all of them are merged into one ontology. */
public class ToFunctional {
    public static void main(String[] args) throws Exception {
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        File out = new File(args[args.length - 1]);
        if (args.length == 2) {
            OWLOntology o = m.loadOntologyFromOntologyDocument(new File(args[0]));
            m.saveOntology(o, new FunctionalSyntaxDocumentFormat(), IRI.create(out.toURI()));
            return;
        }
        OWLOntologyManager merged = OWLManager.createOWLOntologyManager();
        OWLOntology all = merged.createOntology();
        for (int i = 0; i < args.length - 1; i++) {
            OWLOntology o = m.loadOntologyFromOntologyDocument(new File(args[i]));
            merged.addAxioms(all, o.getAxioms());
        }
        merged.saveOntology(all, new FunctionalSyntaxDocumentFormat(), IRI.create(out.toURI()));
    }
}

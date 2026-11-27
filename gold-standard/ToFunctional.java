import java.io.File;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.formats.FunctionalSyntaxDocumentFormat;
import org.semanticweb.owlapi.model.*;

/** Reads the ontology in args[0] (any syntax OWL API 3 parses, imports not followed) and writes it as
 * functional syntax to args[1]: what Pellet's own loader sees of an RDF file that horned-owl refuses. */
public class ToFunctional {
    public static void main(String[] args) throws Exception {
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File(args[0]));
        m.saveOntology(o, new FunctionalSyntaxDocumentFormat(), IRI.create(new File(args[1]).toURI()));
    }
}

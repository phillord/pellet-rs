import java.io.File;
import org.semanticweb.owlapi.model.*;
import com.clarkparsia.pellet.owlapiv3.PelletReasoner;
import com.clarkparsia.pellet.owlapiv3.PelletReasonerFactory;

/** Print Pellet's prepared TBox (Tu unfolding map and Tg's UC) for an ontology. Diagnostic: used to check the Rust TBox port. */
public class TBoxDump {
    public static void main(String[] args) throws Exception {
        OWLOntologyManager m = LocalImports.manager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File(args[0]));
        PelletReasoner r = PelletReasonerFactory.getInstance().createReasoner(o);
        r.getKB().prepare();
        System.out.print(r.getKB().getTBox().toString());
    }
}

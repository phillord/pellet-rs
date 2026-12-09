import java.io.File;
import java.util.*;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import com.clarkparsia.pellet.owlapiv3.PelletReasonerFactory;

/**
 * Satisfiability of one named class, for comparing a stalled test with pellet-rs (TASK-374):
 *   SatOne FILE CLASS_IRI...   prints "consistent TAB b TAB seconds" and "sat TAB iri TAB b TAB seconds".
 * No imports are followed. Run it under a wall-clock cap (docker, timeout); it does not stop itself.
 */
public class SatOne {
    public static void main(String[] args) throws Exception {
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        long t = System.nanoTime();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File(args[0]));
        System.out.println("loaded\t" + (System.nanoTime() - t) / 1e9);
        t = System.nanoTime();
        OWLReasoner r = PelletReasonerFactory.getInstance().createReasoner(o);
        System.out.println("reasoner\t" + (System.nanoTime() - t) / 1e9);
        t = System.nanoTime();
        boolean ok = r.isConsistent();
        System.out.println("consistent\t" + ok + "\t" + (System.nanoTime() - t) / 1e9);
        for (int i = 1; i < args.length; i++) {
            OWLClass c = m.getOWLDataFactory().getOWLClass(IRI.create(args[i]));
            t = System.nanoTime();
            boolean s = r.isSatisfiable(c);
            System.out.println("sat\t" + args[i] + "\t" + s + "\t" + (System.nanoTime() - t) / 1e9);
            System.out.flush();
        }
    }
}

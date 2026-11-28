import java.io.File;
import java.io.PrintStream;
import java.util.*;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import com.clarkparsia.pellet.owlapiv3.PelletReasonerFactory;

/**
 * Gold standard runner for the tableau (TASK-68): for each ontology file given, Pellet's
 * consistency and unsatisfiable named classes, in the layout of examples/sat_dump.rs:
 *   FILE TAB path / consistent TAB true|false / unsat TAB class (sorted)
 * One JVM for all the files, 30 s for each; a file that fails to load or classify prints "error TAB message".
 * No imports are followed.
 */
public class SatBatch {
    static final long TIMEOUT_MS = System.getenv("SAT_TIMEOUT_MS") != null ? Long.parseLong(System.getenv("SAT_TIMEOUT_MS")) : 30000;

    static void check(String path, StringBuilder out) {
        try {
            OWLOntologyManager m = OWLManager.createOWLOntologyManager();
            OWLOntology o = m.loadOntologyFromOntologyDocument(new File(path));
            OWLReasoner r = PelletReasonerFactory.getInstance().createReasoner(o);
            boolean ok = r.isConsistent();
            out.append("consistent\t" + ok + "\n");
            if (ok) {
                List<String> unsat = new ArrayList<>();
                for (OWLClass a : o.getClassesInSignature(true))
                    if (!a.isOWLThing() && !a.isOWLNothing() && !r.isSatisfiable(a))
                        unsat.add("unsat\t" + a.getIRI());
                Collections.sort(unsat);
                for (String s : unsat) out.append(s + "\n");
            }
            r.dispose();
        } catch (Throwable t) {
            out.setLength(0);
            out.append("error\t" + (t.getMessage() == null ? t.getClass().getSimpleName() : t.getMessage()).replace('\n', ' ') + "\n");
        }
    }

    public static void main(String[] args) throws Exception {
        PrintStream out = new PrintStream(System.out, false, "UTF-8");
        for (String path : args) {
            out.print("FILE\t" + path + "\n");
            final StringBuilder result = new StringBuilder();
            Thread worker = new Thread(() -> check(path, result));
            worker.start();
            worker.join(TIMEOUT_MS);
            if (worker.isAlive()) {
                worker.stop(); // deprecated, but the only way to end a stuck classification
                result.setLength(0);
                result.append("error\ttimeout\n");
            }
            out.print(result);
            out.flush();
        }
    }
}

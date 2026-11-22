import java.io.File;
import java.util.*;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import com.clarkparsia.owlapi.explanation.PelletExplanation;
import com.clarkparsia.pellet.owlapiv3.PelletReasoner;
import com.clarkparsia.pellet.owlapiv3.PelletReasonerFactory;

/** Print one Pellet explanation (a minimal axiom set) of why an ontology is inconsistent. Same loading as PelletTsv. */
public class Explain {
    public static void main(String[] args) throws Exception {
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        m.getIRIMappers().clear();
        m.getIRIMappers().add(LocalImports.fromProperty());
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File(args[0]));
        PelletReasoner r = PelletReasonerFactory.getInstance().createReasoner(o);
        System.out.println("consistent\t" + r.isConsistent());
        if (!r.isConsistent()) {
            Set<OWLAxiom> ax;
            try {
                ax = new PelletExplanation(r).getInconsistencyExplanation();
            } catch (RuntimeException e) {
                System.out.println("note\tPellet explanation failed (" + e.getMessage() + "); using delta debugging");
                ax = minimise(m, o);
            }
            for (OWLAxiom a : ax) System.out.println("axiom\t" + a);
        }
    }

    private static boolean inconsistent(OWLOntologyManager m, Collection<OWLAxiom> axioms) throws Exception {
        OWLOntology t = m.createOntology(new HashSet<>(axioms));
        try {
            return !PelletReasonerFactory.getInstance().createReasoner(t).isConsistent();
        } finally {
            m.removeOntology(t);
        }
    }

    /** ddmin over the logical axioms of the import closure: a 1-minimal inconsistent subset. */
    private static Set<OWLAxiom> minimise(OWLOntologyManager m, OWLOntology o) throws Exception {
        List<OWLAxiom> cur = new ArrayList<>();
        for (OWLOntology i : o.getImportsClosure()) cur.addAll(i.getAxioms());
        int n = 2;
        while (cur.size() >= 2) {
            int chunk = (cur.size() + n - 1) / n;
            boolean reduced = false;
            for (int s = 0; s < cur.size() && !reduced; s += chunk) {
                List<OWLAxiom> comp = new ArrayList<>(cur);
                comp.subList(s, Math.min(cur.size(), s + chunk)).clear();
                if (inconsistent(m, comp)) { cur = comp; n = Math.max(n - 1, 2); reduced = true; }
            }
            if (!reduced) {
                if (n >= cur.size()) break;
                n = Math.min(cur.size(), n * 2);
            }
        }
        return new LinkedHashSet<>(cur);
    }
}

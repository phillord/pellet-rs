import java.io.File;
import java.io.PrintStream;
import java.util.*;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import aterm.ATermAppl;
import com.clarkparsia.pellet.owlapiv3.PelletReasoner;
import com.clarkparsia.pellet.owlapiv3.PelletReasonerFactory;
import org.mindswap.pellet.KnowledgeBase;
import org.mindswap.pellet.utils.ATermUtils;

/**
 * Pellet's answers to the pairwise subsumption queries of examples/sat_dump.rs with SAT_DUMP_SUBS=1
 * (TASK-256), to confirm cache repros where only a particular query order goes wrong. For each file
 * and each query order (plain, interleaved, and each reversed) a fresh reasoner asks isSatisfiable of
 * each named class and KnowledgeBase.isSubClassOf(A, B) for each ordered pair of different named classes.
 *   FILE TAB path / ORDER TAB name / unsat TAB class / sub TAB class TAB class (sorted)
 * No imports are followed.
 */
public class SubsBatch {
    static void run(String path, boolean interleaved, boolean reversed, PrintStream out) throws Exception {
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File(path));
        PelletReasoner r = PelletReasonerFactory.getInstance().createReasoner(o);
        KnowledgeBase kb = r.getKB();
        List<OWLClass> cs = new ArrayList<>();
        for (OWLClass a : o.getClassesInSignature(true)) if (!a.isOWLThing() && !a.isOWLNothing()) cs.add(a);
        cs.sort(Comparator.comparing(a -> a.getIRI().toString()));
        if (reversed) Collections.reverse(cs);
        List<String> lines = new ArrayList<>();
        for (OWLClass a : cs) {
            if (!kb.isSatisfiable(term(a))) lines.add("unsat\t" + a.getIRI());
            if (interleaved) subs(kb, cs, a, lines);
        }
        if (!interleaved) for (OWLClass a : cs) subs(kb, cs, a, lines);
        Collections.sort(lines);
        out.print("ORDER\t" + (interleaved ? "interleaved" : "plain") + (reversed ? "-reversed" : "") + "\n");
        for (String l : lines) out.print(l + "\n");
        r.dispose();
    }

    static ATermAppl term(OWLClass a) { return ATermUtils.makeTermAppl(a.getIRI().toString()); }

    static void subs(KnowledgeBase kb, List<OWLClass> cs, OWLClass a, List<String> lines) {
        for (OWLClass b : cs)
            if (!a.equals(b) && kb.isSubClassOf(term(a), term(b))) lines.add("sub\t" + a.getIRI() + "\t" + b.getIRI());
    }

    public static void main(String[] args) throws Exception {
        PrintStream out = new PrintStream(System.out, false, "UTF-8");
        for (String path : args) {
            out.print("FILE\t" + path + "\n");
            for (boolean i : new boolean[] {false, true})
                for (boolean rev : new boolean[] {false, true}) {
                    try { run(path, i, rev, out); }
                    catch (Throwable t) { t.printStackTrace(); out.print("error\t" + t + "\n"); }
                }
            out.flush();
        }
    }
}

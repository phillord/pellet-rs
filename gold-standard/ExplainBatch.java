import java.io.File;
import java.util.*;
import java.util.concurrent.*;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import com.clarkparsia.owlapi.explanation.PelletExplanation;
import com.clarkparsia.pellet.owlapiv3.PelletReasoner;
import com.clarkparsia.pellet.owlapiv3.PelletReasonerFactory;

/**
 * Pellet's justifications for subsumptions and unsatisfiable classes (TASK-147), for comparing with `pellet-rs explain`.
 * For each ontology file given (no imports are followed), one JVM, 30 s for each explanation call:
 *   FILE TAB path
 *   consistent TAB true|false
 *   unsat TAB C                       (each unsatisfiable named class)
 *   entailed TAB A TAB B              (each ordered pair of distinct named classes with A subClassOf B; Thing and Nothing left out)
 * and, for each of the two Pellet generators, `glass` (PelletExplanation(o, true)) and `black` (PelletExplanation(o, false)),
 * for every unsat class and entailed pair, all justifications (`getUnsatisfiableExplanations`, `getSubClassExplanations`):
 *   justifications TAB MODE TAB TARGET TAB N      (TARGET is `unsat C` or `sub A B`)
 *   axiom TAB MODE TAB TARGET TAB I TAB AXIOM     (justification I of N, OWL API toString)
 * or `error TAB MODE TAB TARGET TAB message` (timeout, "No explanation computed", ...). An inconsistent ontology gets no explanations.
 */
public class ExplainBatch {
    static final long TIMEOUT_S = 30;
    static final ExecutorService POOL = Executors.newCachedThreadPool(r -> { Thread t = new Thread(r); t.setDaemon(true); return t; });

    static String msg(Throwable t) {
        Throwable c = t instanceof ExecutionException && t.getCause() != null ? t.getCause() : t;
        return (c.getMessage() == null ? c.getClass().getSimpleName() : c.getMessage()).replace('\n', ' ').replace('\t', ' ');
    }

    static void explain(StringBuilder out, String mode, String target, Callable<Set<Set<OWLAxiom>>> call) {
        Future<Set<Set<OWLAxiom>>> f = POOL.submit(call);
        try {
            Set<Set<OWLAxiom>> js = f.get(TIMEOUT_S, TimeUnit.SECONDS);
            out.append("justifications\t" + mode + "\t" + target + "\t" + js.size() + "\n");
            int i = 0;
            for (Set<OWLAxiom> j : js) {
                i++;
                for (OWLAxiom a : j) out.append("axiom\t" + mode + "\t" + target + "\t" + i + "\t" + a + "\n");
            }
        } catch (TimeoutException e) {
            f.cancel(true);
            out.append("error\t" + mode + "\t" + target + "\ttimeout\n");
        } catch (Throwable t) {
            out.append("error\t" + mode + "\t" + target + "\t" + msg(t) + "\n");
        }
    }

    static void check(String path, StringBuilder out) throws Exception {
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File(path));
        OWLDataFactory df = m.getOWLDataFactory();
        PelletReasoner r = PelletReasonerFactory.getInstance().createReasoner(o);
        boolean ok = r.isConsistent();
        out.append("consistent\t" + ok + "\n");
        if (!ok) return;
        List<OWLClass> cs = new ArrayList<>();
        for (OWLClass c : o.getClassesInSignature(true)) if (!c.isOWLThing() && !c.isOWLNothing()) cs.add(c);
        cs.sort(Comparator.comparing(c -> c.getIRI().toString()));
        List<String> targets = new ArrayList<>();
        List<OWLClassExpression[]> args = new ArrayList<>();
        for (OWLClass c : cs) if (!r.isSatisfiable(c)) {
            out.append("unsat\t" + c.getIRI() + "\n");
            targets.add("unsat " + c.getIRI());
            args.add(new OWLClassExpression[] {c});
        }
        for (OWLClass a : cs) for (OWLClass b : cs) {
            // Not r.isEntailed(SubClassOf): that throws UnsupportedOperationException from the concept cache on some
            // ontologies (gold-standard/explain-repros/pellet-isentailed-cache.ofn), so test A and not B instead.
            if (a.equals(b) || r.isSatisfiable(df.getOWLObjectIntersectionOf(a, df.getOWLObjectComplementOf(b)))) continue;
            out.append("entailed\t" + a.getIRI() + "\t" + b.getIRI() + "\n");
            targets.add("sub " + a.getIRI() + " " + b.getIRI());
            args.add(new OWLClassExpression[] {a, b});
        }
        for (String mode : new String[] {"glass", "black"}) {
            final PelletExplanation pe = new PelletExplanation(o, mode.equals("glass"));
            for (int i = 0; i < targets.size(); i++) {
                final OWLClassExpression[] x = args.get(i);
                explain(out, mode, targets.get(i),
                    x.length == 1 ? () -> pe.getUnsatisfiableExplanations(x[0]) : () -> pe.getSubClassExplanations(x[0], x[1]));
            }
        }
    }

    public static void main(String[] args) {
        for (String p : args) {
            StringBuilder out = new StringBuilder("FILE\t" + p + "\n");
            try {
                check(p, out);
            } catch (Throwable t) {
                out.append("error\tload\t-\t" + msg(t) + "\n");
                t.printStackTrace();
            }
            System.out.print(out);
            System.out.flush();
        }
        System.exit(0);
    }
}

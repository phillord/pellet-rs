import java.io.File;
import java.io.PrintStream;
import java.util.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import com.clarkparsia.pellet.owlapiv3.PelletReasonerFactory;

/**
 * Gold-standard runner: classify an ontology with Pellet and print normalised TSV.
 * Lines (sorted bytewise within each section, sections in this order):
 *   consistent TAB true|false
 *   unsat      TAB class                (unsatisfiable named classes, excl. owl:Nothing)
 *   sub        TAB sub TAB super        (entailed, A != B, A satisfiable; includes
 *                                         equivalents both ways and owl:Thing)
 *   type       TAB individual TAB class (all entailed named types, incl. owl:Thing)
 * If inconsistent, only the consistent line is printed.
 * Imports are followed, resolved locally (LocalImports); one that is not in the closure is an error.
 * Wall times go to stderr as one line "timing TAB load_ms TAB consistency_ms TAB classify_ms TAB total_ms":
 * parse the document; create the reasoner and check consistency; classify every class (and the
 * individuals' types). Writing the TSV is not timed. run_corpus.sh keeps the line in <id>.time. Each
 * phase also prints "phase TAB name TAB ms" when it ends, so a run that is killed shows how far it got
 * (run_corpus.sh puts the last one in failures.tsv).
 */
public class PelletTsv {
    public static void main(String[] args) throws Exception {
        // Imports come only from the local closure (-Dimports.catalog=..., see LocalImports); none are fetched.
        long t0 = System.nanoTime();
        OWLOntologyManager m = LocalImports.manager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File(args[0]));
        OWLDataFactory df = m.getOWLDataFactory();
        long t1 = System.nanoTime();
        System.err.println("phase\tloaded\t" + (t1 - t0) / 1000000);
        OWLReasoner r = PelletReasonerFactory.getInstance().createReasoner(o);
        PrintStream out = new PrintStream(System.out, false, "UTF-8");
        boolean ok = r.isConsistent();
        long t2 = System.nanoTime();
        System.err.println("phase\tconsistency-checked\t" + (t2 - t1) / 1000000);
        long t3 = t2;
        out.print("consistent\t" + ok + "\n");
        if (ok) {
            Set<OWLClass> classes = new TreeSet<>(o.getClassesInSignature(true));
            classes.add(df.getOWLThing());
            classes.remove(df.getOWLNothing());
            List<String> unsat = new ArrayList<>(), sub = new ArrayList<>(), type = new ArrayList<>();
            for (OWLClass a : classes) {
                if (!r.isSatisfiable(a)) { unsat.add("unsat\t" + a.getIRI()); continue; }
                Set<OWLClass> sup = new TreeSet<>(r.getSuperClasses(a, false).getFlattened());
                sup.addAll(r.getEquivalentClasses(a).getEntities());
                sup.remove(a);
                sup.remove(df.getOWLNothing());
                for (OWLClass b : sup) sub.add("sub\t" + a.getIRI() + "\t" + b.getIRI());
            }
            for (OWLNamedIndividual i : o.getIndividualsInSignature(true))
                for (OWLClass c : r.getTypes(i, false).getFlattened())
                    type.add("type\t" + i.getIRI() + "\t" + c.getIRI());
            t3 = System.nanoTime();
            for (List<String> l : Arrays.asList(unsat, sub, type)) {
                Collections.sort(l);
                for (String s : l) out.print(s + "\n");
            }
        }
        out.flush();
        System.err.println("timing\t" + (t1 - t0) / 1000000 + "\t" + (t2 - t1) / 1000000 + "\t" + (t3 - t2) / 1000000
            + "\t" + (t3 - t0) / 1000000);
    }
}

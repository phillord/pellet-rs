import java.io.File;
import java.io.PrintStream;
import java.util.*;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import com.clarkparsia.pellet.owlapiv3.PelletReasonerFactory;

/**
 * Oracle runner: classify an ontology with Pellet and print normalised TSV.
 * Lines (sorted bytewise within each section, sections in this order):
 *   consistent TAB true|false
 *   unsat      TAB class                (unsatisfiable named classes, excl. owl:Nothing)
 *   sub        TAB sub TAB super        (entailed, A != B, A satisfiable; includes
 *                                         equivalents both ways and owl:Thing)
 *   type       TAB individual TAB class (all entailed named types, incl. owl:Thing)
 * If inconsistent, only the consistent line is printed.
 * Imports are followed, resolved locally (LocalImports); one that is not in the closure is an error.
 */
public class PelletTsv {
    public static void main(String[] args) throws Exception {
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        // Imports come only from the local closure (-Dimports.catalog=..., see LocalImports); none are fetched.
        m.getIRIMappers().clear();
        m.getIRIMappers().add(LocalImports.fromProperty());
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File(args[0]));
        OWLDataFactory df = m.getOWLDataFactory();
        OWLReasoner r = PelletReasonerFactory.getInstance().createReasoner(o);
        PrintStream out = new PrintStream(System.out, false, "UTF-8");
        boolean ok = r.isConsistent();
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
            for (List<String> l : Arrays.asList(unsat, sub, type)) {
                Collections.sort(l);
                for (String s : l) out.print(s + "\n");
            }
        }
        out.flush();
    }
}

import java.io.File;
import java.io.PrintStream;
import java.util.*;
import org.semanticweb.elk.owlapi.ElkReasonerFactory;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.io.FileDocumentSource;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.model.parameters.Imports;
import org.semanticweb.owlapi.reasoner.*;

/**
 * Cross-check runner: classify an ontology with ELK through the OWL API and print the same TSV as
 * PelletTsv (see there for the format). Unlike `robot reason`, it also works for incoherent
 * ontologies: unsatisfiable classes are reported, not refused. Imports are not followed (merge first).
 * Build: javac -cp robot.jar -d DIR ElkTsv.java; run: java -cp robot.jar:DIR ElkTsv FILE
 */
public class ElkTsv {
    public static void main(String[] args) throws Exception {
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLOntologyLoaderConfiguration cfg = new OWLOntologyLoaderConfiguration()
            .setMissingImportHandlingStrategy(MissingImportHandlingStrategy.SILENT);
        OWLOntology o = m.loadOntologyFromOntologyDocument(new FileDocumentSource(new File(args[0])), cfg);
        OWLDataFactory df = m.getOWLDataFactory();
        OWLReasoner r = new ElkReasonerFactory().createReasoner(o);
        PrintStream out = new PrintStream(System.out, false, "UTF-8");
        boolean ok = r.isConsistent();
        out.print("consistent\t" + ok + "\n");
        if (ok) {
            Set<OWLClass> classes = new TreeSet<>(o.getClassesInSignature(Imports.INCLUDED));
            classes.add(df.getOWLThing());
            classes.remove(df.getOWLNothing());
            List<String> unsat = new ArrayList<>(), sub = new ArrayList<>(), type = new ArrayList<>();
            Set<OWLClass> bottom = r.getUnsatisfiableClasses().getEntities();
            for (OWLClass a : classes) {
                if (bottom.contains(a)) { unsat.add("unsat\t" + a.getIRI()); continue; }
                Set<OWLClass> sup = new TreeSet<>(r.getSuperClasses(a, false).getFlattened());
                sup.addAll(r.getEquivalentClasses(a).getEntities());
                sup.remove(a);
                sup.remove(df.getOWLNothing());
                for (OWLClass b : sup) sub.add("sub\t" + a.getIRI() + "\t" + b.getIRI());
            }
            for (OWLNamedIndividual i : o.getIndividualsInSignature(Imports.INCLUDED))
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

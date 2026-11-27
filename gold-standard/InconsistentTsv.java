import java.io.File;
import java.io.PrintStream;
import java.util.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import com.clarkparsia.pellet.owlapiv3.PelletReasonerFactory;

/**
 * Records what Pellet's OWL API reasoner does when asked reasoning questions of an ontology (TASK-194).
 * One line per query: "query TAB result", the result being the sorted entities, or "EXCEPTION TAB class TAB first message line".
 * Meant for inconsistent ontologies (the other drivers print only `consistent false` there), but works on any.
 * Queries: isConsistent; the precomputations; for the named classes in the signature plus Thing and Nothing:
 * isSatisfiable, equivalents, direct and all super and sub classes, instances; for each named individual: types,
 * same, different, object property values; for each object property: super, sub, equivalents.
 */
public class InconsistentTsv {
    interface Q { Object run() throws Exception; }

    static PrintStream out;

    static String show(Object o) {
        Collection<?> es = null;
        if (o instanceof NodeSet) es = ((NodeSet<?>) o).getFlattened();
        else if (o instanceof Node) es = ((Node<?>) o).getEntities();
        if (es == null) return String.valueOf(o);
        List<String> l = new ArrayList<>();
        for (Object e : es) l.add(e.toString());
        Collections.sort(l);
        return l.toString();
    }

    static void q(String name, Q q) {
        String res;
        try {
            res = show(q.run());
        } catch (Throwable t) {
            String m = String.valueOf(t.getMessage()).split("\n")[0];
            res = "EXCEPTION\t" + t.getClass().getName() + "\t" + m;
        }
        out.print(name + "\t" + res + "\n");
    }

    public static void main(String[] args) throws Exception {
        OWLOntologyManager m = LocalImports.manager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File(args[0]));
        OWLDataFactory df = m.getOWLDataFactory();
        out = new PrintStream(System.out, false, "UTF-8");
        OWLReasoner r = PelletReasonerFactory.getInstance().createReasoner(o);
        q("isConsistent", () -> r.isConsistent());
        q("precompute classes", () -> { r.precomputeInferences(InferenceType.CLASS_HIERARCHY); return "ok"; });
        q("precompute types", () -> { r.precomputeInferences(InferenceType.CLASS_ASSERTIONS); return "ok"; });
        q("precompute properties", () -> { r.precomputeInferences(InferenceType.OBJECT_PROPERTY_HIERARCHY); return "ok"; });
        q("unsatisfiable", () -> r.getUnsatisfiableClasses());
        Set<OWLClass> classes = new TreeSet<>(o.getClassesInSignature(true));
        classes.add(df.getOWLThing());
        classes.add(df.getOWLNothing());
        for (OWLClass c : classes) {
            String n = c.getIRI().getFragment();
            q("isSatisfiable " + n, () -> r.isSatisfiable(c));
            q("equivalentClasses " + n, () -> r.getEquivalentClasses(c));
            q("superClasses direct " + n, () -> r.getSuperClasses(c, true));
            q("superClasses all " + n, () -> r.getSuperClasses(c, false));
            q("subClasses direct " + n, () -> r.getSubClasses(c, true));
            q("subClasses all " + n, () -> r.getSubClasses(c, false));
            q("instances direct " + n, () -> r.getInstances(c, true));
            q("instances all " + n, () -> r.getInstances(c, false));
        }
        Set<OWLObjectProperty> props = new TreeSet<>(o.getObjectPropertiesInSignature(true));
        for (OWLNamedIndividual i : new TreeSet<>(o.getIndividualsInSignature(true))) {
            String n = i.getIRI().getFragment();
            q("types direct " + n, () -> r.getTypes(i, true));
            q("types all " + n, () -> r.getTypes(i, false));
            q("sameIndividual " + n, () -> r.getSameIndividuals(i));
            q("differentIndividuals " + n, () -> r.getDifferentIndividuals(i));
            for (OWLObjectProperty p : props)
                q("objectPropertyValues " + n + " " + p.getIRI().getFragment(), () -> r.getObjectPropertyValues(i, p));
        }
        for (OWLObjectProperty p : props) {
            String n = p.getIRI().getFragment();
            q("equivalentObjectProperties " + n, () -> r.getEquivalentObjectProperties(p));
            q("superObjectProperties direct " + n, () -> r.getSuperObjectProperties(p, true));
            q("superObjectProperties all " + n, () -> r.getSuperObjectProperties(p, false));
            q("subObjectProperties direct " + n, () -> r.getSubObjectProperties(p, true));
            q("subObjectProperties all " + n, () -> r.getSubObjectProperties(p, false));
        }
        out.flush();
    }
}

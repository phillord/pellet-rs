import java.io.File;
import java.io.PrintStream;
import java.util.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import com.clarkparsia.pellet.owlapiv3.PelletReasonerFactory;

/**
 * Gold-standard runner for the property hierarchies: Pellet's object and data property
 * taxonomies, inverses, domains and ranges, as normalised TSV, for diffing with
 * `pellet-rs properties` (TASK-27). Sections in this order, each sorted bytewise, a line
 * `section TAB property TAB related` for every property of the ontology's signature (the
 * built-in top and bottom properties only if the ontology mentions them) and every named
 * related property or class:
 *   consistent TAB true|false     (the sections follow either way: Pellet's OWL API still answers property queries of
 *                                 an inconsistent ontology, TASK-214; a query that throws is `exception TAB property TAB simple class name`)
 *   opsup, opdsup, opsub, opdsub  strict and direct super and sub object properties
 *   opeq                          equivalent object properties, not the property itself
 *   opinv                         named inverses
 *   opdom, opddom, oprng, opdrng  domain and range classes, all and direct
 *   dpsup, dpdsup, dpsub, dpdsub, dpeq, dpdom, dpddom   the same for data properties
 * Imports are followed, resolved locally (LocalImports).
 */
public class PropertyTsv {
    static String name(OWLObjectPropertyExpression p) {
        return p.isAnonymous() ? null : p.asOWLObjectProperty().getIRI().toString();
    }

    static void add(Map<String, List<String>> sections, String section, String property, Collection<String> related) {
        for (String r : related)
            if (r != null) sections.get(section).add(section + "\t" + property + "\t" + r);
    }

    static Set<String> without(String property, Set<String> set) {
        set.remove(property);
        return set;
    }

    static Set<String> ops(Set<OWLObjectPropertyExpression> ps) {
        Set<String> s = new TreeSet<>();
        for (OWLObjectPropertyExpression p : ps) if (!p.isAnonymous()) s.add(name(p));
        return s;
    }

    static Set<String> dps(Set<OWLDataProperty> ps) {
        Set<String> s = new TreeSet<>();
        for (OWLDataProperty p : ps) s.add(p.getIRI().toString());
        return s;
    }

    static Set<String> classes(Set<OWLClass> cs) {
        Set<String> s = new TreeSet<>();
        for (OWLClass c : cs) s.add(c.getIRI().toString());
        return s;
    }

    public static void main(String[] args) throws Exception {
        OWLOntologyManager m = LocalImports.manager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File(args[0]));
        OWLReasoner r = PelletReasonerFactory.getInstance().createReasoner(o);
        PrintStream out = new PrintStream(System.out, false, "UTF-8");
        boolean ok = r.isConsistent();
        out.print("consistent\t" + ok + "\n");
        {
            String[] names = {"opsup", "opdsup", "opsub", "opdsub", "opeq", "opinv", "opdom", "opddom", "oprng", "opdrng",
                              "dpsup", "dpdsup", "dpsub", "dpdsub", "dpeq", "dpdom", "dpddom", "exception"};
            Map<String, List<String>> sections = new LinkedHashMap<>();
            for (String n : names) sections.put(n, new ArrayList<String>());
            for (OWLObjectProperty p : o.getObjectPropertiesInSignature(true)) {
                String n = name(p);
                try {
                add(sections, "opsup", n, ops(r.getSuperObjectProperties(p, false).getFlattened()));
                add(sections, "opdsup", n, ops(r.getSuperObjectProperties(p, true).getFlattened()));
                add(sections, "opsub", n, ops(r.getSubObjectProperties(p, false).getFlattened()));
                add(sections, "opdsub", n, ops(r.getSubObjectProperties(p, true).getFlattened()));
                add(sections, "opeq", n, without(n, ops(r.getEquivalentObjectProperties(p).getEntities())));
                add(sections, "opinv", n, ops(r.getInverseObjectProperties(p).getEntities()));
                add(sections, "opdom", n, classes(r.getObjectPropertyDomains(p, false).getFlattened()));
                add(sections, "opddom", n, classes(r.getObjectPropertyDomains(p, true).getFlattened()));
                add(sections, "oprng", n, classes(r.getObjectPropertyRanges(p, false).getFlattened()));
                add(sections, "opdrng", n, classes(r.getObjectPropertyRanges(p, true).getFlattened()));
                } catch (Throwable t) {
                    add(sections, "exception", n, Collections.singleton(t.getClass().getSimpleName()));
                }
            }
            for (OWLDataProperty p : o.getDataPropertiesInSignature(true)) {
                String n = p.getIRI().toString();
                try {
                add(sections, "dpsup", n, dps(r.getSuperDataProperties(p, false).getFlattened()));
                add(sections, "dpdsup", n, dps(r.getSuperDataProperties(p, true).getFlattened()));
                add(sections, "dpsub", n, dps(r.getSubDataProperties(p, false).getFlattened()));
                add(sections, "dpdsub", n, dps(r.getSubDataProperties(p, true).getFlattened()));
                add(sections, "dpeq", n, without(n, dps(r.getEquivalentDataProperties(p).getEntities())));
                add(sections, "dpdom", n, classes(r.getDataPropertyDomains(p, false).getFlattened()));
                add(sections, "dpddom", n, classes(r.getDataPropertyDomains(p, true).getFlattened()));
                } catch (Throwable t) {
                    add(sections, "exception", n, Collections.singleton(t.getClass().getSimpleName()));
                }
            }
            for (List<String> l : sections.values()) {
                Collections.sort(l);
                for (String s : l) out.print(s + "\n");
            }
        }
        out.flush();
    }
}

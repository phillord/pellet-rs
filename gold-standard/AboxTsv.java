import java.io.File;
import java.io.PrintStream;
import java.util.*;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import com.clarkparsia.pellet.owlapiv3.PelletReasonerFactory;

/**
 * Gold-standard runner for individual queries (TASK-72): Pellet's direct types, direct
 * instances, same and different individuals and object property values, as normalised TSV, for
 * diffing with `pellet-rs individuals --tsv`. (All types are in PelletTsv's `type` lines.)
 * Sections in this order, each sorted bytewise:
 *   consistent TAB true|false   (if false nothing else is printed)
 *   dtype  TAB individual TAB class            direct types of each named individual
 *   dinst  TAB class TAB individual            direct instances of each class of the signature
 *                                              (and owl:Thing), not owl:Nothing
 *   same   TAB a TAB b                         a and b the same, a != b, both orders
 *   diff   TAB a TAB b                         a and b different, both orders
 *   value  TAB individual TAB property TAB v   every named object property of the signature
 *   dvalue TAB individual TAB property TAB lexical TAB @lang, `number` or datatype IRI   every data property of the signature
 * Only named individuals, classes and properties are printed. Imports are followed (LocalImports).
 */
public class AboxTsv {
    // xsd:decimal and what derives from it: one value space, printed as `number` (see pellet-rs `individuals_tsv`).
    static final Set<String> NUMERIC = new HashSet<>(Arrays.asList("decimal", "integer", "long", "int", "short", "byte",
        "nonNegativeInteger", "positiveInteger", "nonPositiveInteger", "negativeInteger", "unsignedLong", "unsignedInt",
        "unsignedShort", "unsignedByte"));

    static void add(List<String> lines, String section, Collection<? extends OWLObject> related, String... head) {
        for (OWLObject x : related) {
            String name = x instanceof OWLEntity ? ((OWLEntity) x).getIRI().toString() : null;
            if (name == null) continue;
            lines.add(section + "\t" + String.join("\t", head) + (head.length > 0 ? "\t" : "") + name);
        }
    }

    public static void main(String[] args) throws Exception {
        OWLOntologyManager m = LocalImports.manager();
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
            List<String> dtype = new ArrayList<>(), dinst = new ArrayList<>(), same = new ArrayList<>(),
                diff = new ArrayList<>(), value = new ArrayList<>(), dvalue = new ArrayList<>();
            for (OWLNamedIndividual i : o.getIndividualsInSignature(true)) {
                String n = i.getIRI().toString();
                add(dtype, "dtype", r.getTypes(i, true).getFlattened(), n);
                Set<OWLNamedIndividual> sames = new HashSet<>(r.getSameIndividuals(i).getEntities());
                sames.remove(i);
                add(same, "same", sames, n);
                add(diff, "diff", r.getDifferentIndividuals(i).getFlattened(), n);
                for (OWLObjectProperty p : o.getObjectPropertiesInSignature(true))
                    add(value, "value", r.getObjectPropertyValues(i, p).getFlattened(), n, p.getIRI().toString());
                for (OWLDataProperty p : o.getDataPropertiesInSignature(true))
                    for (OWLLiteral l : r.getDataPropertyValues(i, p)) {
                        // Language tag, else datatype (xsd:string for a plain literal too), as pellet-rs prints.
                        String kind = l.hasLang() ? "@" + l.getLang().toLowerCase()
                            : l.getDatatype().isRDFPlainLiteral() ? "http://www.w3.org/2001/XMLSchema#string"
                            : NUMERIC.contains(l.getDatatype().getIRI().toString().replace("http://www.w3.org/2001/XMLSchema#", "")) ? "number"
                            : l.getDatatype().getIRI().toString();
                        dvalue.add("dvalue\t" + n + "\t" + p.getIRI() + "\t" + l.getLiteral() + "\t" + kind);
                    }
            }
            for (OWLClass c : classes)
                add(dinst, "dinst", r.getInstances(c, true).getFlattened(), c.getIRI().toString());
            for (List<String> l : Arrays.asList(dtype, dinst, same, diff, value, dvalue)) {
                Collections.sort(l);
                for (String s : l) out.print(s + "\n");
            }
        }
        out.flush();
    }
}

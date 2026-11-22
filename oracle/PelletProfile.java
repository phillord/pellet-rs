import java.io.File;
import java.io.PrintStream;
import org.semanticweb.owlapi.io.FileDocumentSource;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.profiles.*;
import com.clarkparsia.pellet.owlapiv3.PelletReasoner;
import com.clarkparsia.pellet.owlapiv3.PelletReasonerFactory;
import com.clarkparsia.pellet.expressivity.Expressivity;

/**
 * Profile oracle: print one TSV line for the ontology in args[0]:
 *   pellet_el TAB expressivity-string TAB owlapi EL TAB QL TAB RL TAB DL TAB non-EL-flags TAB first-OWLAPI-EL-violation
 * non-EL-flags lists the Expressivity flags that make isEL() false (comma separated).
 * pellet_el is Expressivity.isEL(), the test Pellet itself uses to choose its EL classifier.
 * The OWL API columns are the OWL2ELProfile etc. verdicts (true/false), as `pellet info` prints.
 * Imports are not followed (missing imports are ignored), as in horned-owl.
 * Neither involves classification; the ontology is loaded and the reasoner only prepared.
 */
public class PelletProfile {
    public static void main(String[] args) throws Exception {
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        // Imports are not followed: horned-owl does not resolve them either, so both see the same axioms.
        final IRI root = IRI.create(new File(args[0]));
        m.addIRIMapper(new OWLOntologyIRIMapper() {
            public IRI getDocumentIRI(IRI iri) { return iri.equals(root) ? iri : IRI.create("file:///nonexistent/" + iri.getFragment()); }
        });
        OWLOntologyLoaderConfiguration cfg = new OWLOntologyLoaderConfiguration()
            .setMissingImportHandlingStrategy(MissingImportHandlingStrategy.SILENT);
        OWLOntology o = m.loadOntologyFromOntologyDocument(new FileDocumentSource(new File(args[0])), cfg);
        PrintStream out = new PrintStream(System.out, false, "UTF-8");
        PelletReasoner r = PelletReasonerFactory.getInstance().createReasoner(o);
        r.prepareReasoner();
        Expressivity e = r.getKB().getExpressivityChecker().getExpressivity();
        StringBuilder sb = new StringBuilder();
        sb.append(e.isEL()).append("\t").append(e);
        String flags = "";
        String[] names = { "negation", "allValues", "inverse", "functionality", "cardinality", "cardinalityQ",
            "functionalityD", "cardinalityD", "irreflexivity", "disjointRoles", "asymmetry", "datatype", "keys",
            "individual", "nominals" };
        boolean[] vals = { e.hasNegation(), e.hasAllValues(), e.hasInverse(), e.hasFunctionality(),
            e.hasCardinality(), e.hasCardinalityQ(), e.hasFunctionalityD(), e.hasCardinalityD(),
            e.hasIrreflexivity(), e.hasDisjointRoles(), e.hasAsymmmetry(), e.hasDatatype(), e.hasKeys(),
            e.hasIndividual(), !e.getNominals().isEmpty() };
        for (int i = 0; i < names.length; i++) if (vals[i]) flags += (flags.isEmpty() ? "" : ",") + names[i];
        String viol = "";
        OWLProfile[] ps = { new OWL2ELProfile(), new OWL2QLProfile(), new OWL2RLProfile(), new OWL2DLProfile() };
        for (OWLProfile p : ps) {
            OWLProfileReport rep = p.checkOntology(o);
            sb.append('\t').append(rep.isInProfile());
            if (p instanceof OWL2ELProfile && !rep.getViolations().isEmpty())
                viol = rep.getViolations().get(0).toString().replace('\t', ' ').replace('\n', ' ');
        }
        sb.append('\t').append(flags).append('\t').append(viol);
        out.print(sb + "\n");
        out.flush();
    }
}

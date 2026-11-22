import java.io.File;
import java.io.PrintStream;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.io.FileDocumentSource;
import org.semanticweb.owlapi.model.*;

/**
 * Print the owl:imports of each document given, resolved by OWL API (entities, xml:base and every
 * syntax handled), without loading the imports:
 *   file TAB import-IRI        one line per import
 *   file TAB !ERROR TAB msg    the file could not be parsed
 * Used by corpus/fetch_imports.py to walk an import closure.
 */
public class ListImports {
    public static void main(String[] args) throws Exception {
        PrintStream out = new PrintStream(System.out, false, "UTF-8");
        for (String a : args) {
            try {
                OWLOntologyManager m = OWLManager.createOWLOntologyManager();
                m.getIRIMappers().add(new LocalImports(null));
                OWLOntologyLoaderConfiguration cfg = new OWLOntologyLoaderConfiguration()
                    .setMissingImportHandlingStrategy(MissingImportHandlingStrategy.SILENT);
                OWLOntology o = m.loadOntologyFromOntologyDocument(new FileDocumentSource(new File(a)), cfg);
                for (OWLImportsDeclaration d : o.getImportsDeclarations()) out.print(a + "\t" + d.getIRI() + "\n");
            } catch (Throwable t) {
                out.print(a + "\t!ERROR\t" + String.valueOf(t.getMessage()).replace('\n', ' ').replace('\t', ' ') + "\n");
            }
        }
        out.flush();
    }
}

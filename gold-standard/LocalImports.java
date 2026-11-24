import java.io.File;
import java.util.HashMap;
import java.util.Map;
import javax.xml.parsers.DocumentBuilderFactory;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.w3c.dom.*;

/**
 * Local-only import resolution shared by the gold standard runners.
 *
 * The mapping is the OASIS XML catalog written by corpus/fetch_imports.py (the same file horned-owl
 * reads through horned-catalog), found via the system property imports.catalog. An import IRI that
 * is listed resolves to the catalog's file; one that is not resolves to a file that does not exist,
 * so the load fails rather than reaching the network (the containers also run with --network none).
 * A local file: IRI (the root document) maps to itself.
 */
public class LocalImports implements OWLOntologyIRIMapper {
    private final Map<String, IRI> map = new HashMap<>();

    public LocalImports(String catalog) throws Exception {
        if (catalog == null) return;
        File cat = new File(catalog).getAbsoluteFile();
        DocumentBuilderFactory f = DocumentBuilderFactory.newInstance();
        f.setNamespaceAware(true);
        Document d = f.newDocumentBuilder().parse(cat);
        NodeList l = d.getElementsByTagNameNS("*", "uri");
        for (int i = 0; i < l.getLength(); i++) {
            Element e = (Element) l.item(i);
            map.put(e.getAttribute("name"), IRI.create(new File(cat.getParentFile(), e.getAttribute("uri"))));
        }
    }

    /** A manager that resolves imports only through the catalog named by imports.catalog; nothing is fetched. */
    public static OWLOntologyManager manager() throws Exception {
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        m.getIRIMappers().clear();
        m.getIRIMappers().add(fromProperty());
        return m;
    }

    public static LocalImports fromProperty() throws Exception {
        return new LocalImports(System.getProperty("imports.catalog"));
    }

    public IRI getDocumentIRI(IRI iri) {
        IRI local = map.get(iri.toString());
        if (local != null) return local;
        return iri.getScheme() != null && iri.getScheme().equals("file") ? iri : IRI.create("file:///nonexistent/imports/" + Integer.toHexString(iri.toString().hashCode()));
    }
}

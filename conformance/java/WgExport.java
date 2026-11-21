import java.io.File;
import java.io.FileInputStream;
import java.io.PrintStream;
import java.util.*;

import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.formats.*;
import org.semanticweb.owlapi.model.*;

import com.clarkparsia.owlwg.TestCollection;
import com.clarkparsia.owlwg.owlapi3.testcase.impl.OwlApi3TestCaseFactory;
import com.clarkparsia.owlwg.testcase.*;

/**
 * Exports the premise (and conclusion) of every DIRECT-semantics W3C test as functional syntax
 * and RDF/XML, so reasoners without an OWL API binding can be driven from files.
 * Imports are merged into the premise. Writes OUTDIR/manifest.tsv:
 *   id kind status profiles dir concl
 * where concl lists the conclusion as "A<B;..." when every axiom is a SubClassOf or
 * EquivalentClasses between named classes, and "OTHER" otherwise ("-" for non-entailment kinds
 * is never used: non-entailment tests also list their conclusion).
 *
 * Usage: WgExport TEST_ONTOLOGY RESULTS_ONTOLOGY ALL.rdf OUTDIR
 */
public class WgExport {
	static String sc(OWLClassExpression c) {
		return c.isAnonymous() ? null : c.asOWLClass().getIRI().toString();
	}

	static String concl(OWLOntology o) {
		StringBuilder sb = new StringBuilder();
		for (OWLAxiom ax : o.getLogicalAxioms()) {
			if (ax instanceof OWLSubClassOfAxiom) {
				OWLSubClassOfAxiom s = (OWLSubClassOfAxiom) ax;
				String a = sc(s.getSubClass()), b = sc(s.getSuperClass());
				if (a == null || b == null) return "OTHER";
				sb.append(a).append('<').append(b).append(';');
			} else if (ax instanceof OWLEquivalentClassesAxiom) {
				List<String> n = new ArrayList<String>();
				for (OWLClassExpression c : ((OWLEquivalentClassesAxiom) ax).getClassExpressions()) {
					if (sc(c) == null) return "OTHER";
					n.add(sc(c));
				}
				for (String a : n) for (String b : n) if (!a.equals(b)) sb.append(a).append('<').append(b).append(';');
			} else return "OTHER";
		}
		return sb.length() == 0 ? "OTHER" : sb.toString();
	}

	static SerializationFormat pick(Set<SerializationFormat> have) {
		for (SerializationFormat f : new SerializationFormat[] {
				SerializationFormat.RDFXML, SerializationFormat.FUNCTIONAL, SerializationFormat.OWLXML })
			if (have.contains(f)) return f;
		return null;
	}

	/** Premise with its imports closure merged into one fresh ontology. */
	static OWLOntology merged(OWLOntology o) throws Exception {
		OWLOntologyManager m = OWLManager.createOWLOntologyManager();
		OWLOntology r = m.createOntology();
		for (OWLOntology i : o.getImportsClosure()) m.addAxioms(r, i.getAxioms());
		return r;
	}

	static void save(OWLOntology o, File dir, String base) throws Exception {
		o.getOWLOntologyManager().saveOntology(o, new FunctionalSyntaxDocumentFormat(), IRI.create(new File(dir, base + ".ofn")));
		o.getOWLOntologyManager().saveOntology(o, new RDFXMLDocumentFormat(), IRI.create(new File(dir, base + ".owl")));
	}

	public static void main(String[] a) throws Exception {
		OWLOntologyManager m = OWLManager.createOWLOntologyManager();
		m.loadOntologyFromOntologyDocument(new File(a[0]));
		m.loadOntologyFromOntologyDocument(new File(a[1]));
		OWLOntology cases = m.loadOntologyFromOntologyDocument(new FileInputStream(a[2]));
		List<TestCase<OWLOntology>> all =
			new TestCollection<OWLOntology>(new OwlApi3TestCaseFactory(), cases).asList();
		File out = new File(a[3]);
		out.mkdirs();
		PrintStream mf = new PrintStream(new File(out, "manifest.tsv"), "UTF-8");
		mf.println("id\tkind\tstatus\tprofiles\tdir\tconcl\texport");
		for (TestCase<OWLOntology> t : all) {
			if (!t.getApplicableSemantics().contains(Semantics.DIRECT)) continue;
			String id = t.getIdentifier();
			String kind = WgRun.kind(t);
			String dir = id.replaceAll("[^A-Za-z0-9_.-]", "_");
			String concl = "-", status = "ok";
			try {
				File d = new File(out, dir);
				d.mkdirs();
				PremisedTest<OWLOntology> p = (PremisedTest<OWLOntology>) t;
				SerializationFormat pf = pick(p.getPremiseFormats());
				if (pf == null) throw new Exception("no premise format");
				save(merged(p.parsePremiseOntology(pf)), d, "premise");
				if (kind.endsWith("entailment")) {
					EntailmentTest<OWLOntology> e = (EntailmentTest<OWLOntology>) t;
					SerializationFormat cf = pick(e.getConclusionFormats());
					if (cf == null) throw new Exception("no conclusion format");
					OWLOntology c = merged(e.parseConclusionOntology(cf));
					concl = concl(c);
					save(c, d, "conclusion");
				}
			} catch (Throwable e) {
				status = "FAILED: " + e.getClass().getSimpleName();
			}
			mf.println(id + "\t" + kind + "\t" + t.getStatus() + "\t" + WgRun.tags(t.getSatisfiedConstraints())
				+ "\t" + dir + "\t" + concl + "\t" + status);
			try { t.dispose(); } catch (Throwable x) { }
		}
		mf.close();
		System.exit(0);
	}
}

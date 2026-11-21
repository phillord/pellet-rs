import static com.clarkparsia.owlwg.testcase.TestVocabulary.Class.*;

import java.io.File;
import java.io.FileInputStream;
import java.io.PrintStream;
import java.util.*;
import java.util.concurrent.*;

import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.io.OWLParserException;
import org.semanticweb.owlapi.reasoner.*;

import com.clarkparsia.owlwg.TestCollection;
import com.clarkparsia.owlwg.owlapi3.testcase.impl.OwlApi3TestCaseFactory;
import com.clarkparsia.owlwg.testcase.*;

/**
 * Runs the W3C OWL 2 test cases (an owl.semanticweb.org export, e.g. all.rdf) against any
 * OWL API 4 reasoner factory, using Pellet's own owlwg parsing harness (test-jar).
 * The expected result is the one the test carries (its kind). Output: one TSV row per test.
 *
 * Usage: WgRun REASONER_NAME FACTORY_CLASS TEST_ONTOLOGY.owl RESULTS_ONTOLOGY.owl ALL.rdf OUT.tsv TIMEOUT_MS [ID_SUBSTRING]
 */
public class WgRun {
	static String kind(TestCase<OWLOntology> t) {
		if (t instanceof PositiveEntailmentTest) return "entailment";
		if (t instanceof NegativeEntailmentTest) return "non-entailment";
		if (t instanceof ConsistencyTest) return "consistency";
		return "inconsistency";
	}

	static String tags(Collection<?> c) {
		List<String> l = new ArrayList<String>();
		for (Object o : c) l.add(o.toString());
		Collections.sort(l);
		return l.isEmpty() ? "-" : String.join(",", l);
	}

	static SerializationFormat pick(Set<SerializationFormat> have) {
		for (SerializationFormat f : new SerializationFormat[] {
				SerializationFormat.RDFXML, SerializationFormat.FUNCTIONAL, SerializationFormat.OWLXML })
			if (have.contains(f)) return f;
		return null;
	}

	/** Returns "PASS", "FAIL" or throws. */
	static String check(OWLReasonerFactory rf, TestCase<OWLOntology> t) throws Exception {
		String k = kind(t);
		boolean ent = k.endsWith("entailment");
		PremisedTest<OWLOntology> p = (PremisedTest<OWLOntology>) t;
		SerializationFormat pf = pick(p.getPremiseFormats());
		if (pf == null) throw new NoFormat("premise");
		OWLOntology premise = p.parsePremiseOntology(pf);
		OWLOntology concl = null;
		if (ent) {
			SerializationFormat cf = pick(((EntailmentTest<OWLOntology>) t).getConclusionFormats());
			if (cf == null) throw new NoFormat("conclusion");
			concl = ((EntailmentTest<OWLOntology>) t).parseConclusionOntology(cf);
		}
		OWLReasoner r = rf.createNonBufferingReasoner(premise);
		try {
			boolean consistent = r.isConsistent();
			if (!ent) return consistent == k.equals("consistency") ? "PASS" : "FAIL";
			// An inconsistent premise entails everything.
			boolean entailed = !consistent || r.isEntailed(concl.getLogicalAxioms());
			return entailed == k.equals("entailment") ? "PASS" : "FAIL";
		} finally {
			try { r.dispose(); } catch (Throwable x) { }
		}
	}

	static class NoFormat extends Exception { NoFormat(String m) { super(m); } }

	static String clean(Throwable e) {
		String s = e.getClass().getSimpleName() + ": " + e.getMessage();
		return s.replaceAll("[\\t\\r\\n]+", " ").substring(0, Math.min(160, s.replaceAll("[\\t\\r\\n]+", " ").length()));
	}

	public static void main(String[] a) throws Exception {
		final String name = a[0];
		final OWLReasonerFactory rf = (OWLReasonerFactory) Class.forName(a[1]).newInstance();
		long timeout = Long.parseLong(a[6]);
		String only = a.length > 7 ? a[7] : null;

		OWLOntologyManager m = OWLManager.createOWLOntologyManager();
		m.loadOntologyFromOntologyDocument(new File(a[2]));
		m.loadOntologyFromOntologyDocument(new File(a[3]));
		OWLOntology cases = m.loadOntologyFromOntologyDocument(new FileInputStream(a[4]));
		List<TestCase<OWLOntology>> all =
			new TestCollection<OWLOntology>(new OwlApi3TestCaseFactory(), cases).asList();
		Collections.sort(all, new Comparator<TestCase<OWLOntology>>() {
			public int compare(TestCase<OWLOntology> x, TestCase<OWLOntology> y) {
				return x.getIdentifier().compareTo(y.getIdentifier());
			}
		});

		PrintStream out = new PrintStream(new File(a[5]), "UTF-8");
		out.println("id\tkind\tstatus\tsemantics\tprofiles\treasoner\tresult\tms\tdetail");
		for (final TestCase<OWLOntology> t : all) {
			String id = t.getIdentifier();
			if (only != null && !id.contains(only)) continue;
			String head = id + "\t" + kind(t) + "\t" + t.getStatus() + "\t" + tags(t.getApplicableSemantics())
				+ "\t" + tags(t.getSatisfiedConstraints()) + "\t" + name + "\t";
			String result, detail = "";
			long t0 = System.currentTimeMillis();
			if (!t.getApplicableSemantics().contains(Semantics.DIRECT)) {
				result = "OUT_OF_SCOPE";
			} else {
				final Object[] box = new Object[2];
				Thread th = new Thread(new Runnable() {
					public void run() {
						try { box[0] = check(rf, t); } catch (Throwable e) { box[1] = e; }
					}
				});
				th.setDaemon(true);
				th.start();
				th.join(timeout);
				if (th.isAlive()) {
					th.stop();
					result = "TIMEOUT";
				} else if (box[0] != null) {
					result = (String) box[0];
				} else {
					Throwable e = (Throwable) box[1];
					Throwable root = e;
					while (root.getCause() != null && root.getCause() != root) root = root.getCause();
					String cn = e.getClass().getSimpleName() + "/" + root.getClass().getSimpleName();
					if (e instanceof NoFormat || e instanceof OntologyParseException
							|| root instanceof OWLOntologyCreationException || root instanceof OWLParserException)
						result = "PARSE_ERROR";
					else if (cn.contains("Unsupported") || cn.contains("Unimplemented"))
						result = "UNSUPPORTED";
					else if (e instanceof OutOfMemoryError || e instanceof StackOverflowError)
						result = "ERROR";
					else
						result = "ERROR";
					detail = clean(root.getClass() == e.getClass() ? e : root);
				}
			}
			long ms = System.currentTimeMillis() - t0;
			out.println(head + result + "\t" + ms + "\t" + detail);
			out.flush();
			System.err.println(name + " " + id + " " + result + " " + ms + "ms");
			try { t.dispose(); } catch (Throwable x) { }
		}
		out.close();
		System.exit(0);
	}
}

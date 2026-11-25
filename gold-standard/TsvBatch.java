import java.io.ByteArrayOutputStream;
import java.io.PrintStream;

/**
 * Gold standard runner for the DL classifier (TASK-24): PelletTsv (or the class named by
 * -Dtsv.main, e.g. PropertyTsv for TASK-27) on each ontology file given,
 * in one JVM, 60 s for each, in the layout
 *   FILE TAB path
 *   (PelletTsv's lines, or a single "error TAB message" if it fails or times out)
 * The output of each file is what `pellet-rs classify --format tsv` prints for it, which
 * gold-standard/classify_crosscheck.sh compares.
 */
public class TsvBatch {
    // -Dpellet.noCD=true: classify without the completely-defined optimisation (USE_CD_CLASSIFICATION
    // off), the path pellet-rs implements before TASK-71.
    static final long TIMEOUT_MS = 60000;

    public static void main(String[] args) throws Exception {
        if (Boolean.getBoolean("pellet.noCD")) org.mindswap.pellet.PelletOptions.USE_CD_CLASSIFICATION = false;
        PrintStream real = new PrintStream(System.out, false, "UTF-8");
        for (String path : args) {
            real.print("FILE\t" + path + "\n");
            final ByteArrayOutputStream buffer = new ByteArrayOutputStream();
            final PrintStream captured = new PrintStream(buffer, true, "UTF-8");
            final String[] error = {null};
            Thread worker = new Thread(() -> {
                try {
                    System.setOut(captured);
                    Class.forName(System.getProperty("tsv.main", "PelletTsv")).getMethod("main", String[].class)
                        .invoke(null, (Object) new String[] {path});
                } catch (Throwable t) {
                    Throwable c = t instanceof java.lang.reflect.InvocationTargetException && t.getCause() != null ? t.getCause() : t;
                    error[0] = String.valueOf(c.getMessage()).replace('\n', ' ');
                }
            });
            worker.start();
            worker.join(TIMEOUT_MS);
            if (worker.isAlive()) {
                worker.stop(); // deprecated, but the only way to end a stuck classification
                error[0] = "timeout";
            }
            if (error[0] != null) real.print("error\t" + error[0] + "\n");
            else real.print(buffer.toString("UTF-8"));
            real.flush();
        }
    }
}

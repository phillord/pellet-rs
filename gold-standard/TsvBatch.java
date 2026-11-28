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

    // After worker.stop() a thread stuck where ThreadDeath cannot reach it (a catch-all in Pellet, a
    // loop with no safepoint) keeps running and burns a CPU for the rest of the batch. We then hand the
    // remaining files to a fresh JVM and halt this one (TASK-235).
    static final long KILL_GRACE_MS = 5000;

    public static void main(String[] args) throws Exception {
        if (Boolean.getBoolean("pellet.noCD")) org.mindswap.pellet.PelletOptions.USE_CD_CLASSIFICATION = false;
        PrintStream real = new PrintStream(System.out, false, "UTF-8");
        for (int i = 0; i < args.length; i++) {
            String path = args[i];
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
                worker.join(KILL_GRACE_MS);
            }
            if (error[0] != null) real.print("error\t" + error[0] + "\n");
            else real.print(buffer.toString("UTF-8"));
            real.flush();
            if (worker.isAlive()) {
                if (i + 1 < args.length) System.exit(restart(java.util.Arrays.copyOfRange(args, i + 1, args.length)));
                Runtime.getRuntime().halt(0);
            }
        }
    }

    /** Runs TsvBatch on the files in a new JVM with this one's options, output straight to ours. */
    static int restart(String[] rest) throws Exception {
        java.util.List<String> cmd = new java.util.ArrayList<>();
        cmd.add(System.getProperty("java.home") + "/bin/java");
        cmd.addAll(java.lang.management.ManagementFactory.getRuntimeMXBean().getInputArguments());
        cmd.add("-cp"); cmd.add(System.getProperty("java.class.path"));
        cmd.add("TsvBatch");
        cmd.addAll(java.util.Arrays.asList(rest));
        Process p = new ProcessBuilder(cmd).redirectOutput(ProcessBuilder.Redirect.INHERIT)
            .redirectError(ProcessBuilder.Redirect.INHERIT).start();
        int rc = p.waitFor();
        Runtime.getRuntime().halt(rc);
        return rc;
    }
}

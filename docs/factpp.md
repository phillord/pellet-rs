# FaCT++ and JFact as cross-check reasoners

Task: TASK-79 (W3C results: TASK-80, `conformance/RESULTS.md`). Background and licence notes: `reports/factplusplus.md`. External
tools only; nothing is copied from them. Pellet remains the ground truth.

## Run

    gold-standard/factpp/build.sh                 # once; about 70 s
    gold-standard/factpp/run.sh ONT.ofn           # TSV on stdout
    REASONER=jfact gold-standard/factpp/run.sh ONT.ofn
    TIMEOUT=60 gold-standard/factpp/run.sh ONT.ofn

Output is exactly the Pellet gold standard format (`gold-standard/PelletTsv.java`): `consistent`,
`unsat`, `sub`, `type` lines. `gold-standard/factpp/FactTsv.java` is a copy of that runner
with the reasoner factory swapped, so normalisation is identical (unsatisfiable
classes are listed under `unsat` and excluded from `sub`; bottom equivalence is
therefore not an issue). One JVM per ontology; `timeout` (default 300 s, env
`TIMEOUT`) kills it, giving exit 124. Banner and JVM warnings go to stderr, so
stdout is clean. Native crashes kill only that JVM; exit status is non-zero.

## Build recipe (what build.sh does)

Everything lives in `$FACT_DIR` (default `~/src/rust/reasoners/fact-plus-plus`,
outside the pellet-rs repo, never committed).

1. `git clone https://bitbucket.org/dtsarkov/factplusplus`, check out
   `650a50ce78a2f9c7fd609a2ee82b72b6e25f34ee` (master, 2017-12-05; there is no
   `Release-1.6.5` tag in the clone; its version string reads 1.7.0-SNAPSHOT).
2. Native: `cmake -DCMAKE_BUILD_TYPE=Release -DCMAKE_POLICY_VERSION_MINIMUM=3.5
   -DCMAKE_CXX_FLAGS="-include cstdint -w"` then build. The two flags cover CMake 4
   and a missing `<cstdint>` include; no source edits. Output:
   `build/FaCT++.JNI/libFaCTPlusPlusJNI.so`.
3. Java wrapper (OWL API 4.3.1): `mvn package` in `FaCT++.Java` inside docker
   `maven:3.6-jdk-8` (the same image as the Pellet gold standard), repository
   `$FACT_DIR/m2`; classpath written to `cp.txt`. Only Java compilation runs in
   docker; the `.so` is built on the host.
4. Harness compiled and run on **host JDK 11** (`JAVA11_HOME` to override). The
   host-built `.so` needs the host glibc (it does not load inside the JDK 8 image),
   and JDK 17+ breaks OWL API 4.3.1 (old Guice/cglib), so 11 is the only fit.
5. JFact 4.0.4 (the OWL API 4 release, LGPL) is downloaded from Maven Central into
   `$FACT_DIR/jfact/`; it is selected by `-Dreasoner=jfact`.

## Results on gold-standard/samples (2026-11-21)

`small`, `unsat`, `indiv`: FaCT++ output is byte-identical to the Pellet TSVs, and so
is JFact's. About 0.5 s each. The W3C suite is run by `conformance/run_factpp.sh` (TASK-80).

## Decision on JFact

Keep it, as an optional second cross-check only (`REASONER=jfact`), since it costs
nothing to carry: the same harness, one jar. It shares a lineage with FaCT++, and
ORE 2015 showed it slower and less robust, so FaCT++ is the primary. Revisit once
TASK-80 shows how often they differ.

## Caveats

- Unsupported datatypes/constructs throw rather than degrade: a non-zero exit is
  "error", not "disagrees".
- Only parser formats OWL API 4.3.1 reads; use `.ofn`/RDF.
- Disagreement with Pellet is not automatically a Pellet bug (ORE 2015 recorded
  wrong answers from FaCT++).

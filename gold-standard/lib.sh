# Shared by the gold standard and conformance scripts; source it, do not run it. POSIX sh, so it
# works from both sh and bash scripts.
#
# Provides the Pellet build location (PJ, LIB, PLIB), the FaCT++ locations (FACT, J11), and for
# the docker (Pellet 2.4 / OWL API on maven:3.6-jdk-8) scripts:
#   pj_docker SECS SCRIPT [DOCKER_OPTION...]   run SCRIPT (sh -c) in the container; SECS > 0 puts a wall-clock cap on it
#   pj_javac_cmd CLASSDIR SOURCE...            the javac command line, for use inside pj_docker
#   pj_compile CLASS...                        compile LocalImports and the CLASSes into $CLS (needs HERE, CLS)
#   pj_run_class NAME SECS CLASS PATH TSV      java CLASS on /d/PATH (needs DATA, CLS), stdout to TSV.part, stderr to TSV.err
#   corpus_data_dir                            corpus/data: $PELLET_CORPUS_DATA, else this checkout's, else the main worktree's (needs HERE)
#   avail_mb                                   MemAvailable in MB
#   fail_detail ERRFILE                        first exception/error line of a Java stderr capture
#   record_failure CONTAINER FAILFILE ID STATUS SECONDS RC DETAIL

PJ=${PELLET_JAVA:-$HOME/src/rust/reasoners/pellet-java}
LIB=/pj/src/cli/target/pelletcli/lib      # inside the container
PLIB=$LIB
FACT=${FACT_DIR:-$HOME/src/rust/reasoners/fact-plus-plus}
J11=${JAVA11_HOME:-/usr/lib/jvm/java-11-openjdk-amd64}
XMX=${XMX:-4g}                            # java heap inside the container
MEM=${MEM:-6g}                            # docker memory cap, also the swap cap, so no swap is used
# JAVA_OPTS: extra java options for pj_run_class, e.g. -Xss512m (Pellet overflows the default stack on GALEN)

# The container has no network and is capped, so a runaway JVM cannot take the machine down.
# $PJ is mounted at /pj, the working directory is /tmp and HOME is /tmp (the user is the caller's).
pj_docker() {
  _secs=$1; _script=$2; shift 2
  set -- run --rm --network none --memory="$MEM" --memory-swap="$MEM" -u "$(id -u):$(id -g)" -e HOME=/tmp \
    -v "$PJ":/pj -w /tmp "$@" --entrypoint sh maven:3.6-jdk-8 -c "$_script"
  if [ "$_secs" -gt 0 ]; then timeout -k 10 "$_secs" docker "$@"; else docker "$@"; fi
}

# Compile gold-standard/*.java (mounted at /h) against the Pellet jars into CLASSDIR: LocalImports plus the given classes.
pj_javac_cmd() {
  _dir=$1; shift
  _srcs=/h/LocalImports.java
  for _c in "$@"; do _srcs="$_srcs /h/$_c.java"; done
  echo "javac -nowarn -cp '$LIB/*' -d $_dir $_srcs"
}

pj_compile() { pj_docker 0 "$(pj_javac_cmd /cls "$@")" -v "$HERE":/h -v "$CLS":/cls; }

pj_run_class() {
  pj_docker "$2" "java -Xmx$XMX ${JAVA_OPTS:-} -Dimports.catalog=/d/imports/catalog.xml -cp '/cls:$LIB/*' $3 '/d/$4'" \
    --name "$1" -v "$DATA":/d:ro -v "$CLS":/cls >"$5.part" 2>"$5.err"
}

corpus_data_dir() {
  if [ -n "${PELLET_CORPUS_DATA:-}" ]; then readlink -f "$PELLET_CORPUS_DATA"; return; fi
  _d=$HERE/..
  while [ "$_d" != / ] && [ ! -e "$_d/corpus/data" ] && [ ! -e "$_d/main/corpus/data" ]; do _d=$(dirname "$(readlink -f "$_d")"); done
  if [ -e "$_d/corpus/data" ]; then readlink -f "$_d/corpus/data"; else readlink -f "$_d/main/corpus/data"; fi
}

avail_mb() { awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo; }

fail_detail() { grep -v '^[[:space:]]*at ' "$1" | grep -iE 'exception|error|outofmemory' | head -1 | tr '\t' ' '; }

# Kill the named container (a timeout leaves it running) and append "id status seconds detail (rc=N)" to FAILFILE.
record_failure() {
  docker kill "$1" >/dev/null 2>&1
  printf '%s\t%s\t%s\t%s (rc=%s)\n' "$3" "$4" "$5" "$7" "$6" >>"$2"
}

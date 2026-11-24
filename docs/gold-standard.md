# Reference Java Pellet (gold standard): build recipe

Ground truth for pellet-rs is stardog-union/pellet, built from a pinned commit.

- Repo: https://github.com/stardog-union/pellet
- Pinned commit: `4c7d16bd1811ec04117fa4cd96ed592c6cfa956b` (master HEAD,
  2017-01-04, "Revert travis changes"; version 2.4.0-SNAPSHOT).
- OWL API: the pom asks for the range `[4.0.2,4.2)`; this resolves to
  **4.1.4** (the newest in range). Jena 2.13.0.
- JDK: **8** is required. JDK 11+ fails to compile (`javax.xml.bind.DatatypeConverter`
  was removed). The host has JDK 11/17/21/25 only, so the build and the run use
  the Docker image `maven:3.6-jdk-8`.

## Layout

Everything lives in `~/src/rust/reasoners/pellet-java/` (outside the pellet-rs
repo; do not commit it): `src/` (clone), `m2/` (local Maven repo, so the build
is isolated from `~/.m2`), `t/` (test ontologies).

## Build

```
mkdir -p pellet-java/m2 && cd pellet-java
git clone https://github.com/stardog-union/pellet.git src
git -C src checkout 4c7d16bd1811ec04117fa4cd96ed592c6cfa956b
docker run --rm -u $(id -u):$(id -g) -e HOME=/tmp -v $PWD/src:/work -v $PWD/m2:/m2 \
  -w /work maven:3.6-jdk-8 \
  mvn -B -q -Dmaven.repo.local=/m2 -DskipTests -Dmaven.javadoc.skip=true install
```

Takes a few minutes. A long ANTLR `NullPointerException` stack trace appears
during the jena/query module; it is a harmless warning and the build still
succeeds. Output: `src/cli/target/pelletcli/{bin,lib}` (also
`src/distribution/target/pellet-2.4.0-SNAPSHOT-dist.zip`). Tests were skipped.

## Run

```
cd pellet-java
docker run --rm -u $(id -u):$(id -g) -v $PWD:/w -w /w maven:3.6-jdk-8 \
  sh src/cli/target/pelletcli/bin/pellet classify t/small.ofn
```

`t/small.ofn` (functional syntax, 3 subclass axioms plus an equivalence)
prints the taxonomy:

```
 owl:Thing
    t:C
       t:B = t:E
          t:A
    t:D
```

Other commands: `pellet consistency|realize|unsatisfiable|...` (see
`pellet help`). Progress and OWL API WARN lines go to stdout/stderr and must be
filtered by the TSV runner (next task).

FaCT++ / JFact cross-check runner: see `factpp.md`.

# Night runs (TASK-187)

One entry point for everything too big to run in the daytime (GO, EFO, GALEN, NCIT) and for the
6 hour conformance run of TASK-77. Daytime tasks time and profile on small ontologies and put
anything bigger in the queue below.

- `bench/nightly.sh [options]` runs `bench/night.py run --wait-backup 60 --build [options]`. The busy
  check (memory, load) comes first; only then are the release binary and the test binaries built
  (`--build`, under the same `systemd-run` cap, `--build-timeout` per command), so the run never
  trips on its own compile load.
- `bench/night.py` is the shared machinery; `--profile` picks what is run:
  - `nightly` (default): the queue, then GO, EFO, GALEN, NCIT, FTC, TCO for each of `--tools`
    (default `pellet-rs,whelk-rs,elk`, optionally `hermit-rs,rustdl`), using `bench/run_bench.py`'s command
    lines, then the `compare` stage (see "Comparisons against ELK").
  - `overnight` (TASK-77, TASK-202), stages in the order run (default budgets in minutes under "Budgets and the
    deadline"):
    `conformance` (`cargo test --release --test conformance pellet_rs_over_the_el_corpus`: EL corpus, wg,
    whelk), `w3c`, `roundtrip` (`ROUNDTRIP_FULL=1`), `bioportal` (`BIOPORTAL_FULL=1`, no size cap), then
    `queue` (TASK-268; see "Asking for a one-off check"; `--budget queue=0` leaves the queue alone).
    Optional stages:
    `--w3c-extra` adds `w3c-extra`: the W3C cases outside the gate (status null or EXTRACREDIT, DL profile,
    premise exported or recovered; 42 in 2026-12), each in its own process (TASK-222): the job is
    `cargo test --release --test w3c` with `W3C_ONLY=<id>`, `W3C_ALSO_STATUS=<its status>`, the test's own case cap
    `--w3c-extra-timeout` (10 s) and a process cap of that plus 60 s, in its own 4G scope. A case that overflows
    its stack, exhausts memory or hangs (the combined run hit 1500 s) costs only its own job (`error(-6)`,
    `killed(oom?)`, `timeout` in the report, row `w3c-extra/<id>`). Not a gate: a failure is reported but does not
    set exit status 1. The counts of the cases are summed per stage and compared with the previous run only. It needs
    `conformance/data/export/manifest.tsv` (this checkout's or the main worktree's), else the stage is skipped.
    The cases with a night-sized limit (`W3C_EXTRA_HEAVY`, 600 s each, 8G) run last and rotate (TASK-283): the
    one run longest ago comes first (by `history.tsv`), and one starts only with its whole 660 s left, so those
    that do not fit are first the next night. As different ones run from night to night, each has its own result
    counts (`w3c-extra/<id>: ...`), compared with its own last run, and is not in the stage's sums.
    `--random` adds `random` (measured about 0.06 s per file, 40 files of merge:16 in 2.5 s, so the 8000 `merge` and `funcinv` files take about 10 min, TASK-209, and the 2000 key files about 2 more): `gold-standard/random_night.sh` generates random ontologies
    (`random_alc.py` modes `merge`, `funcinv`, `finkey` and `pigkey`) and compares satisfiability of every class and the
    consistency with Java Pellet (`sat_crosscheck.sh`; Pellet in one 6g container, pellet-rs one 4G-capped
    process per file). `--random-specs MODE:SIZE:COUNT,..`, default `merge:8:2000,merge:12:2000,merge:16:2000,funcinv:10:1000,funcinv:15:1000,finkey:8:1000,pigkey:8:1000`
    (`finkey` and `pigkey` ignore the size);
    the seed is the date, so every night draws new files. Each spec prints `random MODE SIZE: N ontologies, D differ`;
    a directory with differences is kept under `runs/<stamp>-overnight/random/` (`differing.txt`, `pellet.out`, `rust.out`).
    For `finkey` and `pigkey` (HasKey over data values; TASK-290) Pellet misses what the tableau finds, so every
    ontology is also put to HermiT (`hermit_check.py --all`, hermit-rs's release build or `$HERMIT`) and D counts
    those where HermiT does not agree with pellet-rs or gives no answer; the line before it gives the difference
    from Pellet. 2000 of each agreed with HermiT (2026-12-05).
    Not a gate: known deviations (docs/deviations.md) show as differences, so only a change of D from the
    previous run is flagged.
    `--with-big` appends the `nightly` profile's large set (GO, EFO, GALEN, NCIT, FTC, TCO; stages `bench`
    and `compare`; per job `--job-timeout` 900 s, 10G for GO and 6G otherwise, `--mem` overrides). Without
    `--ids`, that is the whole set; `--ids corpus/FAO` runs a small one. `--with-big` ends with `chain-dr` (see "Role chains
    with domains and ranges").
    Every budget is a flag:
    `--budget conformance=..,w3c=..,roundtrip=..,bioportal=..,queue=..,w3c-extra=..,random=..,bench=..,compare=..,chain-dr=..`; so are
    `--w3c-timeout`, `--compare-timeout`, `--conformance-timeout`, `--roundtrip-timeout`, `--roundtrip-classify`, `--roundtrip-classify-budget`, `--bioportal-timeout`,
    `--w3c-extra-timeout` (per case, seconds), `--job-timeout`, `--chain-dr-timeout`, `--chain-dr-ids`.
    The whole night, one command: `bench/nightly.sh --profile overnight --w3c-extra --with-big`.
    The Pellet gold standard (`corpus/data/gold-standard`, `conformance/data`) is read from the cache,
    never regenerated. `--dry-run` prints the plan without building or running anything.
- A new profile is a function in `night.py` returning `(stage, budget_min, [Job, ...])`, with its defaults in
  `BUDGETS` and `DEADLINE_MIN`;
  budgets, deadline, caps, busy check, history, report and queue come with it.

## Budgets and the deadline (TASK-268, TASK-283)

Default budgets in minutes (`BUDGETS` in `night.py`), in the order the stages run. "Used" is the first full
run, 2026-12-05 (`--w3c-extra --with-big`, no `--random`; budgets then: bench 120, compare 40, chain-dr 40;
208 of 360 minutes used in all):

| stage | overnight | nightly | used 2026-12-05 | what takes the time |
|---|---|---|---|---|
| conformance | 10 | - | 1.3 | |
| w3c | 5 | - | 0.4 | |
| roundtrip | 15 | - | 1.5 | about 4 min with `--roundtrip-classify all` (estimate) |
| bioportal | 10 | - | 0.6 | |
| queue | 60 | 60 | 49.5, not all run | what is queued: 4 GO runs of 5 min, EFO and GALEN timing out at 900 s |
| w3c-extra | 25 | - | 25.0, not all run | 37 quick cases about 30 s; the 4 heavy ones 11 min each, 2 fit |
| random | 20 | - | not run | about 10 min (TASK-209) |
| bench | 65 | 180 | 53.6 | pellet-rs: GO 291 s, EFO, GALEN, NCIT time out at 900 s, FTC and TCO 12 s; whelk-rs with conversions 2.5 min (NCIT out of memory at 6G); ELK 1 min |
| compare | 45 | 45 | 38.3 | GO 5, EFO 11, GALEN 10, NCIT 12 min (pellet-rs times out at 600 s on the last three) |
| chain-dr | 90 | - | 37.2, not all run | see "Role chains with domains and ranges" |
| **total** | **345** | **285** | | |
| deadline (`--deadline-min`) | 360 | 300 | | |

A budget is what a stage is sure of. What it leaves unused is added to the next stage's, and what that one
leaves to the one after, so the time the early stages do not need reaches the stages with work waiting; the
last, `chain-dr`, gets whatever is left. A stage with budget 0 is switched off and takes none of it. The
report's stage table shows the minutes carried over. The one-job stages (the gates and `random`) have their own
budget as the job's time limit, so they gain nothing from it. With the times of 2026-12-05 `chain-dr` would get
about 2 hours, and the run would end nearer its deadline than before.

The 15 min left over is for `--build`, which counts against the deadline. Since a stage only passes on what it
did not use, each still has its own budget whatever the earlier ones took. The deadline cuts something only if
the build takes over 15 min, or `--budget`/`--deadline-min` say otherwise; it cuts what runs last: `chain-dr`
(its ontologies rotate), then `compare`, then `bench` (where pellet-rs's jobs run first, so the whelk-rs and
ELK timings go first). The gates run first and are never the ones cut. The queue follows them: tasks are
waiting for its answers, and it loses nothing by running out of time.

The `--job-timeout` of 900 s stays: GO needs a third of it, and a shorter one would only hide progress on EFO,
GALEN and NCIT, which none of the other budgets now needs the time of.

## What a run does

1. Takes a lock (a second run exits), waits up to `--wait-backup` minutes for `~/bin/local/backup`
   (nightly.sh: 60), then checks free memory (`--min-free-gb`, default 16) and load
   (`--max-load`). Too busy: logs a `skipped-busy` history row and exits 0.
2. Runs each job alone under `systemd-run --user --scope -p MemoryMax=NG -p MemorySwapMax=0`
   (6G; GO 10G; stage tests 8-10G; `--mem` overrides). Job timeout = min(`--job-timeout`, what is
   left of the stage budget, what is left of the global deadline); a job is not started with
   less than `--min-job-s` left. Budgets: `--budget bench=120,queue=30` or
   `--budget w3c=60,roundtrip=60,bioportal=240` (minutes); `--deadline-min` is global.
3. Records status, wall, user, peak RSS (`/usr/bin/time`; see below) and, for pellet-rs classify, a checksum
   (sha256 of the sorted output lines). Each job is compared with the last ok run of the same
   tool and job: `CHANGED` (checksum), `slower` (over 1.25x and 5 s), `faster`, `same`, `new`.
4. Appends to `history.tsv` (one row per job per run; plot or `grep` it for regressions) and writes
   `reports/<stamp>-<profile>.md` (stages with budget and use, jobs, changes, test summary lines).
   Exit status is 1 if a checksum changed or a stage job (cargo/shell) failed, else 0.

State is in `$NIGHTLY_DIR` (default `~/.local/state/pellet-nightly`, outside git): `reports/`,
`history.tsv`, `runs/<stamp>-<profile>/` (per job `.err`: with `PELLET_PROF=1`, set by default for
pellet-rs, it holds the phase timers; `--no-prof` turns it off), `queue.txt`, `queue-done.tsv`.
A job whose scope ran out of memory is `killed(oom?)`, read from the scope's `Result` (systemd ends what is left
of the scope with SIGTERM, so before TASK-277 these showed as `error(-15)`).
`/usr/bin/time` dies with a job the runner kills (time limit) or the OOM killer ends, so such a row has the
scope's cgroup figures instead and `peak=cgroup` in its note: `memory.peak` (page cache included, as the
memory cap counts it; polled, so growth in the last 50 ms before the end can be missed) and the cgroup's user
time. Without a figure both are `-`, as for `pellet-java` (the JVM is in a container). Before TASK-309 such
rows held the size of the runner itself.
A job that is killed still has the progress line (classes placed, tests, expansions, backtracks)
and the report so far that `PELLET_PROF` prints once a minute (TASK-178).
The corpus data is read from `corpus/data` of the checkout (gitignored; in a worktree set
`PELLET_DATA`); a missing binary or input makes that job `skipped` with the reason.

### Absorption statistics (TASK-216)

With `PELLET_PROF=1` a classification that goes to the tableau also writes what absorption made of the TBox
to stderr (`kb::stats`), so for `bench/GO` they are in `runs/<stamp>-<profile>/bench-pellet-rs-bench_GO.err`
(`--profile overnight --with-big` or `nightly`; no queue entry is needed): `grep -E '^(absorption|unfolding)'`.

- `absorption:` totals; `absorption role R:` per role, the domains absorbed from general axioms (guarded:
  a disjunction with `all(R, not X)`, `X` named; lazy: waiting for `X`, TASK-188), the guarded
  disjunctions unfolded from names, negated names and left general, and whether a lazy rule could apply to
  `R` (every neighbour an edge); `absorption name N role R:` the 20 pairs with the most. These are written
  when the TBox is prepared, so a timed out or killed job still has them.
- `unfolding applications ...; eager domain applications ...`: types the run added by each route, and how
  many were guarded disjunctions. Only in the report at the end of a successful classification.

An EL ontology is saturated without absorption and has no `absorption` lines.

## Baselines and regressions (TASK-202)

Each stage's summary lines are parsed into counts (`parse_metrics`) and checked (`check_metrics`) against
`BASELINES` in `night.py` and against the previous run (`metrics.json` in the state directory, updated
only for sets without a regression, so a regression keeps being flagged until fixed):

| set | baseline (2026-12-05) |
|---|---|
| conformance (pellet-rs) | 172 pass / 0 fail / 5 known / 54 skip |
| W3C EL | 66 pass / 0 fail / 17 skip |
| W3C other DL | 205 pass / 0 fail / 189 skip |
| BioPortal stage 2 (no cap) | agree 126 / known 5 / disagree 0 / timeout 0 |
| `compare` of GO, pellet-rs against ELK | missing 0 / extra 14 (right answers, see "Comparisons against ELK") |

The extra stage has no baseline; its failures are not regressions, only a change from the previous run is. A regression is fewer passes (agree, same) or more failures (fail, disagree, timeout, unexpected pass,
DIFFER, FAILED) than either reference, any change of an `extra` count of a `compare` (see "Comparisons
against ELK"), or a failure count above its baseline (for the roundtrip, which has
none, above zero) however long it has been there; other changes (known, skip,
more passes) are listed as notes, since they mean the baseline should be updated. The report's "Result
counts" section has the table and the exit status is 1 on a regression. Edit `BASELINES` when a task
changes the numbers on purpose.

## Comparisons against ELK (TASK-204)

`GO.ofn` is expected to show `pellet-rs: 0 missing, 14 extra` and `whelk: 0 missing, 0 extra` (TASK-295, GO of
2026-06-15):
ELK and whelk-rs do not use GO's `InverseObjectProperties(part_of has_part)`. A membrane that is part of an
organelle is then a membrane part of it, so the organelle is membrane-bounded and the membrane an organelle
membrane (filopodium, microvillus, thylakoid, postsynaptic membranes and the extrinsic components of
these). Checked on `robot extract --method BOT` modules, not on all of GO: on that of the 16 classes in
the 14 pairs, Pellet (the gold standard) and hermit-rs agree with pellet-rs; on that of the membrane
classes (Pellet does not finish it), pellet-rs without the axiom gives exactly ELK's answer.

Pellet gives no gold standard for GO, EFO, GALEN or NCIT, so the `compare` stage uses ELK's answer in its
place: one job per ontology (`--ids` replaces the four), tool `compare`, running
`conformance/diff_reasoners.py --reference elk -r pellet-rs,whelk` with `--compare-timeout` (600 s) per
reasoner in one 10G scope. pellet-rs is compared on `consistent`, `unsat`, `sub` and `type`, whelk-rs
on all but `type`.

Each `compare FILE REASONER: M missing, E extra` line is a pair of result counts (TASK-300). They are of
entailments: a class one side finds unsatisfiable has all that side's superclasses (only the `unsat` itself
counts, not the `sub` lines it lacks), an inconsistent ontology entails everything, and `sub` lines are the
whole closure, equivalents included.

- `missing`: ELK entails it and the reasoner does not. ELK is sound, so for pellet-rs any is a regression
  (exit status 1), baseline or not; for whelk-rs a rise since the previous run is.
- `extra`: the reasoner entails it and ELK does not. ELK is incomplete outside OWL EL, so pellet-rs may well
  have some. A change either way is a regression: a new one may be unsound, a lost one is an entailment gone.
  A baseline in `BASELINES` decides (GO: 14), else the previous run. Without either, the first count is
  accepted as it is. Only the number is compared: one extra replacing another passes.

A reasoner that does not answer has its outcome in place of the counts. For a set with a baseline (pellet-rs
on GO, in the `compare` stage) that is a regression too ("no count"), as is a job that dies; elsewhere (EFO,
GALEN, NCIT) it is only listed in "Output of stage jobs". If ELK does not answer the job is `error(2)`. The
first 100 differences per reasoner, missing ones first, are in `runs/<stamp>-<profile>/*compare*.out`; for
all of them, rerun by hand with `--limit` and `--out`. A `metrics.json` entry from when there was one count
(`differ`) is read as nothing missing or extra if it was 0, and ignored otherwise.

The `bench` stage times whelk-rs and ELK as tools `whelk-rs` and `elk` (history rows per tool and id; no
checksum). ELK's wall time includes the JVM start and the TSV writing; its heap is the job's cap less
2 GB. whelk-rs reads RDF/XML, so a missing `corpus/data/bench-corpus/owl/<name>.owl` is made by a `robot`
job in front of it (its time is not whelk-rs's); delete the file if the source ontology changes.

## Role chains with domains and ranges (TASK-237)

`kb::chain_implied` (TASK-169) adds general axioms for the domains and ranges of the edges a role chain
implies; a general axiom holds of every node, so they can be costly. The `chain-dr` stage (`overnight
--with-big`) times them on the 40 of the 112 BioPortal ontologies over 8 MB that spell both a property chain
and a domain or range (`bench/chain_dr.json`, written by `bench/select_chain_dr.py`, a text search; the sizes
are of the uncompressed download, or of the documents inside a zipped one). Per ontology:

- a `robot` job converts the ontology-corpus download (`ONT_CORPUS`) to
  `corpus/data/bench-corpus/chain-dr/<name>.ofn`, once (10G; imports are fetched by ROBOT, so a dead one
  fails the conversion, which is tried again the next night; the two runs are then skipped);
- `chain-dr/<name>`: `pellet-rs classify` with `PELLET_PROF=1`, which reports `chain-implied axioms: N`;
- `chain-dr/<name>-no-implied`: the same with `PELLET_NO_CHAIN_IMPLIED=1` (the answers may then be
  incomplete). Skipped when the first did not run, or when it would be the same run: no such axiom, or an EL
  ontology that never reached the tableau.

The report's "With and without chain_implied" table has the count, both times and whether the answers agree.
Neither a failure nor a difference between the two is a gate (a checksum that changes from one night to the
next is, as for any pellet-rs job). Each classification has `--chain-dr-timeout` (300 s) and 6G; a pair starts
only with both limits left. Cost: at most the stage budget (`--budget chain-dr=60`, minutes; `0` runs nothing)
plus what the earlier stages left of theirs. All 40 at the limit would be about 400 min, so the ontologies run
longest ago come first (never run: smallest first) and the set is covered over several nights.

Measured 2026-12-05 (the smallest ontologies, 9 to 12 MB): the conversions take 1 to 7 s each, about 2 min for
all, once. CARO (3.8 s with, 1.2 s without) and CDNO (1.8 s, 1.7 s) finish, with the same answers both ways; ENVO,
PLANP and ODAE time out both ways, as does OAE without (600 s a pair; six minutes on average over the five pairs).
The default 90 min is 9 pairs at worst and about 15 at that average.

**What the axioms cost (TASK-277).** Only CARO shows a cost. Each of its axioms is a disjunction that goes on every
node (3.2 million unfoldings against 0.35 million), most of them over roles that no restriction or assertion uses
(34 of its 158 object properties occur in one). A narrower form was tried, each disjunction a domain of the roles
that can start the chain: 3.9 s to 3.2 s on CARO only, as nearly every node has such an edge, so it was not kept.
Until TASK-277 the count included a universal restriction per range, which absorption turned into a range of the
role (applied to built edges only, so of no effect): the counts of 2026-12-05 are twice what is reported now.

`CHAIN_DR_UNUSABLE` in `night.py` lists the entries that are not tried, with the reason (`--chain-dr-ids` naming
one tries it anyway): BIOMODELS, OCDARWNE and OCDARWN are zips of 121 to 281 MB, which robot reads as an invalid
ontology; INBANCIDO and DINTO import documents that cannot be fetched; ONTOPSYCARE has `xml:lang="r"` in the
download, which is not a language tag (BCP 47): robot copies it to the OFN, where horned-owl rejects the document
(its RDF/XML reader rejects the original too). Pellet's parser accepts such a tag.

`--chain-dr-ids CARO,ENVO` restricts the set. A first look by hand:
`bench/nightly.sh --profile overnight --with-big --budget conformance=0,w3c=0,roundtrip=0,bioportal=0,queue=0,bench=0,compare=0,chain-dr=240`.

## Asking for a one-off check from a task

```
bench/night.py enqueue bench/EFO tool=pellet-rs timeout=1200 mem=8 extra="--no-caches" "# TASK-123 after change X"
```

(`tool=compare` queues a comparison; its `timeout` is per reasoner.)
Line format `ID [tool=..] [timeout=SECS] [mem=GB] [prof=0|1] [extra="CLI args"] [# note]`; ids are
manifest ids (`bench/GO`, `corpus/FTC`). Both profiles run the queue, in its own stage budget (first in
`nightly`, after the gates in `overnight`). A job is started only if its whole `timeout` is left of that
budget (a `timeout` beyond the budget: the budget less a minute); one that ran, whatever its result, is
moved to `queue-done.tsv`, and the others stay queued. A line no run could use (unknown option or tool, a
`timeout` that is not whole seconds, unbalanced quotes) is refused by `enqueue`; one written into the file by
hand is reported as a skipped job and stays queued. Repeated requests for one job keep separate output
files (`...-2.err`). The next report
lists them with the task's note. Read the result from the report, `history.tsv` and `runs/`.

## Scheduling

A systemd user timer, installed 2026-12-04 (TASK-200), runs the whole night at 01:30 from the `main`
checkout (so the binary is `main`'s, and what is merged runs unattended). The units, in
`~/.config/systemd/user/`:

```
# pellet-nightly.service
[Unit]
Description=pellet-rs night job (TASK-200)
[Service]
Type=oneshot
Environment=PATH=%h/.cargo/bin:%h/bin:%h/.local/bin:/usr/local/bin:/usr/bin:/bin
ExecStart=%h/src/rust/reasoners/pellet-rs/main/bench/nightly.sh --profile overnight --w3c-extra --with-big
# pellet-nightly.timer
[Unit]
Description=Run the pellet-rs night job at 01:30
[Timer]
OnCalendar=*-*-* 01:30
Persistent=false
[Install]
WantedBy=timers.target
```

There is no `--random`. The run can wait 60 min for the backup before its 6 hour deadline starts, so it may
still be running in the morning.

Beware: stopping and restarting the timer after 01:30 started the job at once, despite `Persistent=false`
(seen 2026-12-05 01:45).

## What "roundtrip" means (TASK-77, decided without asking)

The task names roundtripping but no tool existed, and the corpus harness (horned-corpus) is a
separate crate. `tests/roundtrip.rs` is the smallest useful reading: for every manifest document
(BioPortal `corpus/` and the W3C `wg/` cases; whelk fixtures excluded; over `ROUNDTRIP_MAX_MB`,
default 100, skipped) it reads the file with horned-owl 5.0.0, writes it as OWL functional syntax,
OWL/XML and RDF/XML, reads each copy back and compares the axiom sets; then runs `pellet-rs classify
--format tsv` on the original and on written copies and compares the hierarchies, so a writer or parser
change cannot change reasoning results. Imports are not followed (both sides see the same document).
In the axiom comparison an `xsd:string`-typed literal equals the simple literal (OWL 2 has them as one).
`corpus/roundtrip_known.txt` lists the understood differences (all horned-owl reader/writer behaviour:
`_:` kept on anonymous individual names in OFN, RDF/XML writer
losses); anything else fails, as does a listed document that now round-trips. The output is
`roundtrip.tsv` (columns `ofn owx rdf cls_ofn cls_owx cls_rdf`) and `roundtrip-summary.txt` in
`runs/<stamp>-overnight/roundtrip/`.

### Classification in the roundtrip stage (TASK-250)

Which copies are classified, and how long it may take, are flags of `night.py run` (environment
variables of `tests/roundtrip.rs` in brackets):

- `--roundtrip-classify owx|ofn,owx,rdf|all|none` (`ROUNDTRIP_CLASSIFY`, default `owx`): the written copies
  whose classification is compared with the original's. A difference in an unlisted document is a finding
  (`DIFFER`, stage fails); an RDF-only difference in a known document (lost axioms) shows in `cls_rdf` and
  the note only.
- `--roundtrip-timeout SECS` (`ROUNDTRIP_CLASSIFY_SECS`, 60): cap on each classification; a timeout on
  both sides is "not compared".
- `--roundtrip-classify-budget SECS` (`ROUNDTRIP_CLASSIFY_BUDGET_SECS`, default 240, 0 = unlimited): total
  classification time of the stage. Each classification gets the lesser of the cap and what is left;
  when it is spent the remaining documents (manifest order) are `budget` (not compared) and counted
  in the summary line `classification: compared N, differing N, not compared N, over budget N`, which
  the report carries (as information, not a regression).

Measured cost (2026-11-30, 8 MB size cap, daytime, `ROUNDTRIP_MAX_MB=8`; 226 documents, same hardware):
see the table below; the earlier full-corpus (100 MB cap) figure for the default `owx` was about 2 min
for the whole stage, almost all of it classification. Not yet measured uncapped (night job).

| `--roundtrip-classify` | stage wall | classification time | comparisons |
|---|---|---|---|
| `none` | not measured (about 11 s of the 74 s is the roundtrip itself) | 0 | 0 |
| `owx` (default, as before) | 74 s | 63 s | 176 (0 differ) |
| `all` | 142 s | 131 s | 523 (1 differ, 5 not compared) |
| `all`, budget 20 s | 30 s | 19 s | 421 (102 over budget) |

The one differing classification is `wg/FS2RDF-domain-range-simple-ar`, a known document whose RDF
copy loses domain/range axioms (the writer bug already listed), so the classification follows the
axiom difference; the five "not compared" are the known RDF re-read failures. The 8 MB cap leaves out the
biggest ontologies, which are the ones that dominate the uncapped run: extrapolating from the earlier
2 min total for `owx`, `all` is about 4 min and still inside the 15 min stage budget; the default
240 s classification budget keeps the default `owx` run near its old size and bounds `all`.

Classifying all three syntaxes about doubles the classification time (four runs per document instead of
two), so it is opt-in. Pass `--roundtrip-classify all --roundtrip-classify-budget 600` for it in the
overnight job; the stage budget (15 min) and `--deadline-min` still bound everything.

The report's stage blocks hold each test's summary lines (the runners print to stderr, so both
streams are searched): libtest's `test result`, `conformance [...]`, `bioportal stage 2` and
`roundtrip:` lines, plus any failing case lines.

## Not done

The `xsd:string` literal normalisation in the roundtrip comparison (TASK-202 looked: it needs a walk over
annotated axioms in `tests/roundtrip.rs`, not a small change; the two known entries stay listed).
A graphical history plot (`bench/history_summary.py` prints sparklines).

## Extras (TASK-201)

- **History summary.** `bench/history_summary.py [--all] [--last N] [--ratio R] [--min-delta S] [--tool T]`
  reads `history.tsv` and prints, per tool and job, a sparkline and the wall times of the last N ok runs,
  flagged `SLOWER`/`FASTER` (last run against the median of the earlier ones, same 1.25x and 5 s test as the
  report's `slower`), `CHANGED` (checksum) and `FAILING` (last run not ok after an ok one). Exit status 1 for
  SLOWER, CHANGED or FAILING, so cron can mail it.
- **Java Pellet timing column.** `--tools pellet-rs,pellet-java` adds, per id, a `pellet-java` job:
  `gold-standard/time_pellet.sh ID` runs Pellet (PelletTsv, docker, capped by `MEM`/`XMX`/`TIMEOUT`, see
  `gold-standard/lib.sh`) and prints load, consistency, classify and total milliseconds inside the JVM.
  It needs no gold standard (GO, EFO, GALEN, NCIT have none) and keeps no output. The history row holds
  the docker wall time and `jvm_total_s`/`classify_s` in its note; the report has a "Java Pellet timing"
  table with pellet-rs wall / JVM total (the JVM figure leaves out the JVM start and the TSV writing).
  The job is a docker client under the systemd scope; the JVM is capped by docker, not the scope.
- **Fixed operand orders.** `pellet-rs --operand-order desc|asc` (`Options::operand_order`, loader
  `load_with`) fixes the order of and/or operands, so the order disjunctions are searched in (TASK-175,
  TASK-183, TASK-192); answers never change, times can. `night.py run --orders desc,asc` runs each
  pellet-rs bench job once per order, named `bench/GO [asc]`, each with its own history. A checksum that
  differs between orders of one ontology is an `ORDER DISAGREEMENT` in the report and makes the exit
  status 1. The queue takes it too: `bench/GO extra="--operand-order asc"`.

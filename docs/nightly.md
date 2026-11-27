# Night runs (TASK-187)

One entry point for everything too big to run in the daytime (GO, EFO, GALEN, NCIT) and for the
6 hour conformance run of TASK-77. Daytime tasks time and profile on small ontologies and put
anything bigger in the queue below.

- `bench/nightly.sh [options]` builds the release binary and runs `bench/night.py run`.
- `bench/night.py` is the shared machinery; `--profile` picks what is run:
  - `nightly` (default): the queue, then GO, EFO, GALEN, NCIT, FTC, TCO for each of `--tools`
    (`pellet-rs`, optionally `hermit-rs,rustdl`), using `bench/run_bench.py`'s command lines.
  - `overnight` (TASK-77): `w3c` (`cargo test --release --test w3c`), `roundtrip`
    (`--roundtrip-cmd` or `$NIGHTLY_ROUNDTRIP_CMD`; skipped and reported while none exists),
    `bioportal` (`BIOPORTAL_FULL=1 cargo test --release --test bioportal`). Deadline 360 min.
- A new profile is a function in `night.py` returning `(stage, default_budget_min, [Job, ...])`;
  budgets, deadline, caps, busy check, history, report and queue come with it.

## What a run does

1. Takes a lock (a second run exits), waits up to `--wait-backup` minutes for `~/bin/local/backup`
   (nightly.sh: 60), then checks free memory (`--min-free-gb`, default 16) and load
   (`--max-load`). Too busy: logs a `skipped-busy` history row and exits 0.
2. Runs each job alone under `systemd-run --user --scope -p MemoryMax=NG -p MemorySwapMax=0`
   (6G; GO 10G; stage tests 8-10G; `--mem` overrides). Job timeout = min(`--job-timeout`, what is
   left of the stage budget, what is left of the global deadline); a job is not started with
   less than `--min-job-s` left. Budgets: `--budget bench=120,queue=30` or
   `--budget w3c=60,roundtrip=60,bioportal=240` (minutes); `--deadline-min` is global.
3. Records status, wall, user, peak RSS (`/usr/bin/time`) and, for pellet-rs classify, a checksum
   (sha256 of the sorted output lines). Each job is compared with the last ok run of the same
   tool and job: `CHANGED` (checksum), `slower` (over 1.25x and 5 s), `faster`, `same`, `new`.
4. Appends to `history.tsv` (one row per job per run; plot or `grep` it for regressions) and writes
   `reports/<stamp>-<profile>.md` (stages with budget and use, jobs, changes, test summary lines).
   Exit status is 1 if a checksum changed or a stage job (cargo/shell) failed, else 0.

State is in `$NIGHTLY_DIR` (default `~/.local/state/pellet-nightly`, outside git): `reports/`,
`history.tsv`, `runs/<stamp>-<profile>/` (per job `.err`: with `PELLET_PROF=1`, set by default for
pellet-rs, it holds the phase timers; `--no-prof` turns it off), `queue.txt`, `queue-done.tsv`.
The corpus data is read from `corpus/data` of the checkout (gitignored; in a worktree set
`PELLET_DATA`); a missing binary or input makes that job `skipped` with the reason.

## Asking for a one-off check from a task

```
bench/night.py enqueue bench/EFO tool=pellet-rs timeout=1200 mem=8 extra="--no-caches" "# TASK-123 after change X"
```

Line format `ID [tool=..] [timeout=SECS] [mem=GB] [prof=0|1] [extra="CLI args"] [# note]`; ids are
manifest ids (`bench/GO`, `corpus/FTC`). Queued jobs run first, in their own stage budget, and
are moved to `queue-done.tsv` with their result; ones not reached stay queued. The next report
lists them with the task's note. Read the result from the report, `history.tsv` and `runs/`.

## Scheduling

Cron (as the user; pellet-rs checkout `main`, so the binary is `main`'s):

```
30 1 * * * ~/src/rust/reasoners/pellet-rs/main/bench/nightly.sh >> ~/.local/state/pellet-nightly/cron.log 2>&1
```

systemd user timer (needs `loginctl enable-linger phillord` to run logged out):

```
# ~/.config/systemd/user/pellet-nightly.service
[Service]
Type=oneshot
ExecStart=%h/src/rust/reasoners/pellet-rs/main/bench/nightly.sh
# ~/.config/systemd/user/pellet-nightly.timer
[Timer]
OnCalendar=*-*-* 01:30
Persistent=false
[Install]
WantedBy=timers.target
```

Not installed yet. TASK-77: `bench/nightly.sh --profile overnight --roundtrip-cmd '...'`, or
the same arguments to `bench/night.py run`.

## Not done

Timing several fixed operand orders (needs a pellet-rs option to fix the order), the Java side
(Pellet JVM for comparison), and a history plot.

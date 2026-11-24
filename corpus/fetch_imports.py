#!/usr/bin/env python3
"""Download the owl:imports closure of every corpus ontology once, so that the Pellet gold standard and
pellet-rs (horned-owl) resolve imports locally and see the same axioms.

  corpus/fetch_imports.py            walk the closure, fetch what is missing, rewrite the catalog

Inputs: every file under data/ontology-corpus and data/owl2-wg (the whelk-rs fixtures have no imports).
Imports are listed by gold-standard/ListImports.java (OWL API, so entities, xml:base and every syntax are
handled), run in docker with no network. New imports are fetched one at a time, with a pause between
requests and a generic User-Agent, then walked in turn until nothing new turns up.

Outputs:
  corpus/imports.lock.tsv       committed: iri, status, final URL, sha256, bytes, file, first seen in.
                                Rows are never refetched, so the closure stays what it was on the
                                day of the download (delete a row to refetch it).
  data/imports/files/*          the downloaded documents (gitignored with the rest of data/)
  data/imports/catalog.xml      OASIS XML catalog, import IRI -> file, for ok rows. Read by horned-owl
                                (horned-catalog) and by gold-standard/LocalImports.java.
Rows with status other than ok (unavailable, unparseable) are not in the catalog, so loading an
ontology that needs one fails the same way in both reasoners.
"""
import csv, hashlib, os, re, subprocess, sys, time, urllib.request, urllib.error
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
OUT = DATA / "imports"
FILES = OUT / "files"
LOCK = HERE / "imports.lock.tsv"
GOLD_STANDARD = HERE.parent / "gold-standard"
PELLET_JAVA = Path(os.environ.get("PELLET_JAVA", Path.home() / "src/rust/reasoners/pellet-java"))
LIB = "/pj/src/cli/target/pelletcli/lib"
UA = "owl-corpus-import-cache/1.0 (one-off download of owl:imports for reproducible reasoner tests)"
ACCEPT = "application/rdf+xml, application/xml;q=0.5, text/xml;q=0.3, */*;q=0.2"
DELAY = float(os.environ.get("DELAY", "2"))
MAX_BYTES = 300 * 1024 * 1024
COLS = ["iri", "status", "final_url", "sha256", "bytes", "file", "first_seen_in", "note"]


def docker(script, extra_mounts=()):
    cmd = ["docker", "run", "--rm", "--network", "none", "--memory=6g", "--memory-swap=6g",
           "-u", f"{os.getuid()}:{os.getgid()}", "-e", "HOME=/tmp",
           "-v", f"{PELLET_JAVA}:/pj", "-v", f"{GOLD_STANDARD}:/h", "-v", f"{DATA}:/d:ro",
           "-v", f"{OUT}/.cls:/cls", "-w", "/tmp", "--entrypoint", "sh", "maven:3.6-jdk-8", "-c", script]
    return subprocess.run(cmd, capture_output=True, text=True, check=True).stdout


def compile_tools():
    (OUT / ".cls").mkdir(parents=True, exist_ok=True)
    docker(f"javac -nowarn -cp '{LIB}/*' -d /cls /h/LocalImports.java /h/ListImports.java")


def list_imports(paths):
    """{path: [import iri]} and {path: error} for files under DATA."""
    imports, errors = {}, {}
    for i in range(0, len(paths), 100):
        chunk = [f"/d/{p.relative_to(DATA)}" for p in paths[i:i + 100]]
        out = docker(f"java -Xmx2g -cp '/cls:{LIB}/*' ListImports " + " ".join(f"'{c}'" for c in chunk))
        for line in out.splitlines():
            f, a, *rest = line.split("\t")
            p = DATA / f[3:]
            if a == "!ERROR":
                errors[p] = rest[0] if rest else ""
            else:
                imports.setdefault(p, []).append(a)
    return imports, errors


def load_lock():
    if not LOCK.exists():
        return {}
    with open(LOCK, newline="") as f:
        return {r["iri"]: r for r in csv.DictReader(f, delimiter="\t")}


def save_lock(lock):
    with open(LOCK, "w", newline="") as f:
        w = csv.DictWriter(f, COLS, delimiter="\t", lineterminator="\n")
        w.writeheader()
        for iri in sorted(lock):
            w.writerow(lock[iri])
    cat = ['<?xml version="1.0" encoding="UTF-8"?>',
           '<catalog xmlns="urn:oasis:names:tc:entity:xmlns:xml:catalog">']
    for iri in sorted(lock):
        r = lock[iri]
        if r["status"] == "ok":
            esc = lambda s: s.replace("&", "&amp;").replace('"', "&quot;").replace("<", "&lt;")
            cat.append(f'  <uri name="{esc(iri)}" uri="{esc(r["file"])}"/>')
    cat.append("</catalog>")
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "catalog.xml").write_text("\n".join(cat) + "\n")


def fetch(iri):
    """(status, final_url, body or note)."""
    req = urllib.request.Request(iri, headers={"User-Agent": UA, "Accept": ACCEPT})
    try:
        with urllib.request.urlopen(req, timeout=90) as r:
            body = r.read(MAX_BYTES + 1)
            final = r.geturl()
    except urllib.error.HTTPError as e:
        return "unavailable", "", f"HTTP {e.code}"
    except Exception as e:
        return "unavailable", "", f"{type(e).__name__}: {e}"[:200]
    if len(body) > MAX_BYTES:
        return "unavailable", final, "too large"
    if re.match(rb"\s*(<!doctype html|<html)", body[:200], re.I):
        return "unavailable", final, "HTML page, not an ontology"
    return "ok", final, body


def main():
    compile_tools()
    FILES.mkdir(parents=True, exist_ok=True)
    lock = load_lock()
    base = sorted(p for d in ("ontology-corpus", "owl2-wg") for p in (DATA / d).iterdir() if p.is_file())
    todo, seen_files = base, set()
    first_seen = {}
    while todo:
        imports, errors = list_imports(todo)
        for p, msg in errors.items():
            print(f"unparseable {p.name}: {msg}", file=sys.stderr)
            iri = next((i for i, r in lock.items() if r["file"] and (OUT / r["file"]) == p), None)
            if iri:
                lock[iri].update(status="unparseable", note=msg[:200])
        seen_files.update(todo)
        new_files = []
        for p, iris in sorted(imports.items()):
            for iri in iris:
                first_seen.setdefault(iri, p.name if p.parent != FILES else "import")
                if iri in lock:
                    continue
                print(f"fetch {iri}", file=sys.stderr)
                status, final, body = fetch(iri)
                row = dict(iri=iri, status=status, final_url=final, sha256="", bytes="", file="",
                           first_seen_in=first_seen[iri], note="")
                if status == "ok":
                    name = hashlib.sha256(iri.encode()).hexdigest()[:10] + "_" + re.sub(r"[^A-Za-z0-9._-]", "_", iri.rsplit("/", 1)[-1])[-60:]
                    (FILES / name).write_bytes(body)
                    row.update(sha256=hashlib.sha256(body).hexdigest(), bytes=len(body), file=f"files/{name}")
                    new_files.append(FILES / name)
                else:
                    row["note"] = body
                    print(f"  {status}: {body}", file=sys.stderr)
                lock[iri] = row
                save_lock(lock)
                time.sleep(DELAY)
        # An already-downloaded file whose own imports were never walked (interrupted run).
        for r in lock.values():
            f = OUT / r["file"] if r["file"] else None
            if f and f not in seen_files and f not in new_files:
                new_files.append(f)
        todo = [f for f in new_files if f not in seen_files]
    save_lock(lock)
    ok = sum(r["status"] == "ok" for r in lock.values())
    print(f"{len(lock)} imports in the closure: {ok} ok, {len(lock) - ok} not usable", file=sys.stderr)


if __name__ == "__main__":
    main()

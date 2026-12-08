#!/usr/bin/env python3
"""Select the BioPortal ontologies above the 8 MB cap that have both property chains and a domain or range
(TASK-237), for the night job's `chain-dr` stage: writes bench/chain_dr.json.

    python3 bench/select_chain_dr.py      # ONT_CORPUS: ontology-corpus checkout, default ~/src/rust/ontology-corpus

Each `corpus/<name>.gz` whose documents (those inside, for a zip) are over the cap is searched as a byte stream for the spellings
of chains, domains and ranges in OFN, OWL/XML, RDF/XML, Turtle, Manchester and OBO; nothing is parsed, so memory
stays flat. The counts are of spellings: a domain may be a data or annotation property's, or on a role no chain
reaches, so a selected ontology need not get any chain-implied axiom (the job's `chain-implied axioms:` line says).
"""
import contextlib, gzip, json, os, struct, sys, tempfile, zipfile

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "chain_dr.json")
CORPUS = os.path.join(os.environ.get("ONT_CORPUS", os.path.expanduser("~/src/rust/ontology-corpus")), "corpus")
CAP_MB = 8
PATTERNS = {
    "chain": [b"ObjectPropertyChain", b"propertyChainAxiom", b"SubPropertyChain:", b"\nholds_over_chain:",
              b"\ntransitive_over:"],
    "domain": [b"ObjectPropertyDomain", b"rdfs:domain", b"rdf-schema#domain", b" Domain:", b"\ndomain:"],
    "range": [b"ObjectPropertyRange", b"rdfs:range", b"rdf-schema#range", b" Range:", b"\nrange:"],
}


def count(stream, chunk=1 << 20):
    """{kind: occurrences of its patterns} in the byte `stream`, read a chunk at a time."""
    found = dict.fromkeys(PATTERNS, 0)
    keep = max(len(p) for ps in PATTERNS.values() for p in ps) - 1
    tail = b""
    while block := stream.read(chunk):
        data = tail + block
        for kind, patterns in PATTERNS.items():
            # Those wholly inside the tail were counted with the previous chunk.
            found[kind] += sum(data.count(p) - tail.count(p) for p in patterns)
        tail = data[-keep:]
    return found


@contextlib.contextmanager
def opened(path):
    """(stream, None) for the gzip of a document, (None, zip) for the gzip of a zip of documents."""
    with gzip.open(path, "rb") as f:
        if f.peek(4)[:4] != b"PK\x03\x04":
            yield f, None
            return
        with tempfile.TemporaryFile(dir=HERE) as tmp:  # zipfile seeks; not /tmp, which is RAM
            while block := f.read(1 << 20):
                tmp.write(block)
            with zipfile.ZipFile(tmp) as z:
                yield None, z


def scan(path):
    """The counts for one corpus file, summed over the documents of a zip."""
    with opened(path) as (f, z):
        if z is None:
            return count(f)
        total = dict.fromkeys(PATTERNS, 0)
        for member in z.namelist():
            with z.open(member) as m:
                for k, n in count(m).items():
                    total[k] += n
        return total


def uncompressed_mb(path):
    """The size in MB of what `path` holds: that gzip records (modulo 4 GB), or of the documents of a zip;
    0 if `path` is not gzip."""
    with open(path, "rb") as f:
        if f.read(2) != b"\x1f\x8b":
            return 0.0
        f.seek(-4, os.SEEK_END)
        size = struct.unpack("<I", f.read(4))[0]
    with opened(path) as (_, z):
        if z is not None:
            size = sum(i.file_size for i in z.infolist())
    return size / (1 << 20)


def main():
    sizes = {n[:-3]: uncompressed_mb(os.path.join(CORPUS, n)) for n in os.listdir(CORPUS) if n.endswith(".gz")}
    big = sorted((mb, name) for name, mb in sizes.items() if mb > CAP_MB)
    selected = []
    for mb, name in big:
        found = scan(os.path.join(CORPUS, name + ".gz"))
        if found["chain"] and (found["domain"] or found["range"]):
            selected.append({"name": name, "mb": round(mb, 1), **found})
            print(name, round(mb, 1), found, file=sys.stderr, flush=True)
    with open(OUT, "w") as f:
        head = {"cap_mb": CAP_MB, "scanned": len(big)}
        rows = ",\n".join("  " + json.dumps(e) for e in selected)
        f.write(json.dumps(head)[:-1] + ', "entries": [\n' + rows + "\n]}\n")
    print(f"{len(selected)} of {len(big)} ontologies over {CAP_MB} MB: {OUT}", file=sys.stderr)


if __name__ == "__main__":
    main()

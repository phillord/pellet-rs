#!/usr/bin/env python3
"""Build corpus/manifest.json and extract the fetched data under corpus/data/.

Usage: corpus/build_manifest.py   (see corpus/README.md for the inputs)

Inputs (override with env vars):
  WHELK_RS      whelk-rs checkout           default ../../whelk-rs/master (from the workspace)
  PELLET_JAVA   pellet-java clone (src/)    default ../../pellet-java
  ONT_CORPUS    ontology-corpus checkout    default ~/src/rust/ontology-corpus
Output: manifest.json (committed) and data/ (gitignored; derived, re-creatable).
"""
import gzip, json, os, re, sys, xml.etree.ElementTree as ET
from pathlib import Path

HERE = Path(__file__).resolve().parent
WS = HERE.parents[2]  # workspace root (reasoners/)
WHELK = Path(os.environ.get("WHELK_RS", WS / "whelk-rs/master"))
PJ = Path(os.environ.get("PELLET_JAVA", WS / "pellet-java"))
OC = Path(os.environ.get("ONT_CORPUS", Path.home() / "src/rust/ontology-corpus"))
DATA = HERE / "data"

T = "{http://www.w3.org/2007/OWL/testOntology#}"
R = "{http://www.w3.org/1999/02/22-rdf-syntax-ns#}"
EXT = {"rdf_xml": "owl", "owl_xml": "owx", "ofn": "ofn", "turtle": "ttl", "omn": "omn"}


def entry(**kw):
    return kw


def whelk_entries():
    root = WHELK / "src/data/inference-tests"
    out = []
    for d in sorted(p for p in root.iterdir() if p.is_dir()):
        asserted = d / f"{d.name}-asserted.owx"
        ent = d / f"{d.name}-entailed.owx"
        inv = d / f"{d.name}-invalid.owx"
        exp = {"kind": "subsumptions"}
        if ent.exists():
            exp["entailed"] = f"{d.name}/{ent.name}"
        if inv.exists():
            exp["not_entailed"] = f"{d.name}/{inv.name}"
        out.append(entry(id=f"whelk/{d.name}", source="whelk-rs inference-tests", root="whelk",
                         path=f"{d.name}/{asserted.name}", format="owl_xml", expected=exp))
    return out


def wg_entries():
    """OWL 2 WG test cases tagged with the EL profile, from Pellet's test resources."""
    rdf = PJ / "src/owlapi/src/test/resources/test_data/owlwg/semantics-direct.rdf"
    out = []
    odir = DATA / "owl2-wg"
    odir.mkdir(parents=True, exist_ok=True)
    for e in ET.parse(rdf).getroot():
        if e.tag != T + "TestCase":
            continue
        if "EL" not in [x.get(R + "resource").split("#")[-1] for x in e.findall(T + "profile")]:
            continue
        types = {x.get(R + "resource").split("#")[-1] for x in e.findall(R + "type")}
        ident = e.find(T + "identifier").text
        st = e.find(T + "status")
        status = st.get(R + "resource").split("#")[-1] if st is not None else "None"
        alt = e.find(T + "alternativeSemanticsTest") is not None

        def text(tag):
            x = e.find(T + tag)
            return x.text if x is not None else None

        def write(role, name):  # prefer functional syntax, else RDF/XML
            fs, rx = text(f"fs{name}Ontology"), text(f"rdfXml{name}Ontology")
            if fs is not None:
                p, fmt, body = f"{ident}.{role}.ofn", "ofn", fs
            elif rx is not None:
                p, fmt, body = f"{ident}.{role}.owl", "rdf_xml", rx
            else:
                return None, None
            (odir / p).write_text(body, encoding="utf-8")
            return f"owl2-wg/{p}", fmt

        if "ProfileIdentificationTest" in types and not types & {"ConsistencyTest", "InconsistencyTest"}:
            prem, fmt = write("input", "Input")
            exp = {"kind": "profile", "profile": "EL"}
        else:
            prem, fmt = write("premise", "Premise")
            if "InconsistencyTest" in types:
                exp = {"kind": "inconsistent"}
            elif "PositiveEntailmentTest" in types:
                exp = {"kind": "entails", "conclusion": write("conclusion", "Conclusion")[0]}
            elif "NegativeEntailmentTest" in types:
                exp = {"kind": "not_entails", "non_conclusion": write("nonconclusion", "NonConclusion")[0]}
            else:
                exp = {"kind": "consistent"}
        if prem is None:
            continue
        ent = entry(id=f"wg/{ident}", source="OWL 2 WG test cases (semantics-direct)", root="data",
                    path=prem, format=fmt, status=status, expected=exp)
        if alt:
            ent["alternative_semantics"] = True
        if text("importedOntology") is not None:
            ent["needs_import"] = True
        out.append(ent)
    return sorted(out, key=lambda x: x["id"])


def corpus_entries():
    """EL-conformant (per horned-profile), fully-read ontologies from ontology-corpus."""
    res = OC / "results"
    src, prof, reas = {}, {}, {}
    for l in open(res / "profile-full.jsonl"):
        d = json.loads(l)
        if d["record"] == "source":
            src[d["ontology"]] = d
        elif d["record"] == "profile":
            prof[d["ontology"]] = d
    for l in open(res / "reason-full.jsonl"):
        d = json.loads(l)
        if d["record"] == "reason":
            reas.setdefault(d["ontology"], {})[d["reasoner"]] = d["outcome"]
    odir = DATA / "ontology-corpus"
    odir.mkdir(parents=True, exist_ok=True)
    out = []
    for name in sorted(prof):
        s = src[name]
        if not (prof[name]["horned"]["el"]["conformant"] and s["outcome"] == "ok" and s["is_complete"]):
            continue
        if s["source_format"] == "turtle":  # horned-owl has no Turtle reader
            continue
        gz = OC / "corpus" / f"{name}.gz"
        if not gz.exists():
            continue
        fmt = s["source_format"]
        p = odir / f"{name}.{EXT[fmt]}"
        if not p.exists():
            p.write_bytes(gzip.open(gz).read())
        out.append(entry(id=f"corpus/{name}", source="ontology-corpus (BioPortal)", root="data",
                         path=f"ontology-corpus/{p.name}", format=fmt,
                         expected={"kind": "gold-standard", "status": "pending"},
                         crosscheck={r: reas.get(name, {}).get(r) for r in ("elk", "hermit")}))
    return out


def main():
    entries = whelk_entries() + wg_entries() + corpus_entries()
    manifest = {
        "version": 1,
        "roots": {
            "whelk": {"env": "WHELK_RS_FIXTURES", "default": "../../../whelk-rs/master/src/data/inference-tests"},
            "data": {"default": "data"},
        },
        "entries": entries,
    }
    (HERE / "manifest.json").write_text(json.dumps(manifest, indent=1) + "\n")
    print(len(entries), "entries", file=sys.stderr)


main()

#!/usr/bin/env python3
"""Recover the premises the OWL API could not export (TASK-222).

usage: export_failed.py [DATA_DIR]   (default conformance/data; needs fetch.sh and export.sh)

`export.sh` converts each W3C premise with the OWL API. Four DIRECT-semantics cases fail there:

* WebOnt-miscellaneous-001, -002: the premise's ontology IRI is also the IRI of one of its imports
  (the Wine and Food ontologies import each other), which the OWL API refuses to load as a closure
  (OWLOntologyRenameException). Nothing is wrong with the test. Here the premise and its imports are
  written as RDF/XML without their `owl:imports` (`premise.owl`, `import<N>.owl`), and `export.sh`
  merges them into `premise.ofn` with `gold-standard/ToFunctional.java`. (pellet-rs cannot read them
  as RDF/XML: horned-owl's closure reader overflows its stack on the import cycle, and its RDF reader
  leaves triples of these two unmapped.)
* WebOnt-miscellaneous-202, -203: the OWL API cannot store the rdf:XMLLiteral literals
  (OWLOntologyStorageException; -204, the same shape, does export). Here the premise is written as
  functional syntax from the `rdf:parseType="Literal"` elements of the test, with the literal text
  as it stands in the test (not canonicalised: that is the reasoner's job, and the point of -202).

A case whose directory then has a `premise.ofn` gets `recovered:ofn` in the `export` column of
`export/manifest.tsv`, and tests/w3c.rs runs it like an exported one. Run it again after the
conversion (`export.sh` does). The other failed row (an OWL API NullPointerException on a case without a
status) stays failed.
"""
import re
import sys
import xml.etree.ElementTree as ET
from pathlib import Path

data = Path(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).parent / "data")
export = data / "export"
T = "{http://www.w3.org/2007/OWL/testOntology#}"
R = "{http://www.w3.org/1999/02/22-rdf-syntax-ns#}"
RDF_ABOUT, RDF_RESOURCE = R + "about", R + "resource"

root = ET.parse(data / "w3c" / "all.rdf").getroot()
cases = {t.find(T + "identifier").text: t for t in root.iter(T + "TestCase")}
documents = {t.get(RDF_ABOUT): t for t in root.iter("{http://www.w3.org/2002/07/owl#}Thing")}


def text(element, name):
    child = element.find(T + name)
    return None if child is None else child.text


def rdf_xml(case, directory):
    """The premise and the imports it names, without their `owl:imports`, as files to merge."""
    imports = re.compile(r"<owl:imports\s[^>]*/>")
    (directory / "premise.owl").write_text(imports.sub("", text(case, "rdfXmlPremiseOntology")))
    for i, ref in enumerate(case.findall(T + "importedOntology")):
        doc = documents[ref.get(RDF_RESOURCE)]
        (directory / f"import{i}.owl").write_text(imports.sub("", text(doc, "rdfXmlInputOntology")))


def ofn_literal(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"^^rdf:XMLLiteral'


def ofn(case, directory):
    """A premise of one individual with `rdf:parseType="Literal"` values (the shape of -202, -203)."""
    source = text(case, "rdfXmlPremiseOntology")
    base = re.search(r'xml:base="([^"]+)"', source).group(1)
    prop = re.search(r'<first:(\w+)\s+rdf:parseType="Literal"', source).group(1)
    values = re.findall(r'<first:%s\s+rdf:parseType="Literal">(.*?)</first:%s>' % (prop, prop), source, re.S)
    lines = ["Prefix(owl:=<http://www.w3.org/2002/07/owl#>)", "Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)", "Ontology(",
             f"Declaration(DataProperty(<{base}#{prop}>))", f"FunctionalDataProperty(<{base}#{prop}>)",
             "ClassAssertion(owl:Thing _:x)"]
    lines += [f"DataPropertyAssertion(<{base}#{prop}> _:x {ofn_literal(v)})" for v in values]
    (directory / "premise.ofn").write_text("\n".join(lines) + ")\n")


rows = [l.split("\t") for l in (export / "manifest.tsv").read_text().splitlines()]
for row in rows[1:]:
    ident, status = row[0], row[6]
    if not status.startswith("FAILED"):
        continue
    directory = export / row[4]
    case = cases[ident]
    source = text(case, "rdfXmlPremiseOntology") or ""
    if row[1] in ("consistency", "inconsistency"):
        if case.find(T + "importedOntology") is not None:
            directory.mkdir(exist_ok=True)
            rdf_xml(case, directory)
        elif 'parseType="Literal"' in source:
            directory.mkdir(exist_ok=True)
            ofn(case, directory)
    if (directory / "premise.ofn").exists():
        row[6] = "recovered:ofn"
    print(ident, row[6])
(export / "manifest.tsv").write_text("\n".join("\t".join(r) for r in rows) + "\n")

#!/usr/bin/env python3
"""Random ALC ontologies for cross-checking the tableau against the gold standard (TASK-68).

usage: random_alc.py OUTDIR [COUNT] [SEED] [MAX_AXIOMS] [MODE]
MAX_AXIOMS (default 7) raises the axiom count, which makes unsatisfiable classes more common.
MODE is `degen` or `degend` (TASK-246: `shiqf` / `data` with degenerate fillers and cardinalities: min 0, max over Bottom,
Top or complements of those, data fillers spelled as Literal or its complement; files degen-NNN, degend-NNN), `alc` (default), `shi`, `card`, `shiq`, `func`, `shiqf`, `sroiq`, `top`, `shoiq` or `data`. With `top` (TASK-135)
the `shi` mode also uses owl:topObjectProperty as a role in restrictions, domains, ranges and
SubObjectPropertyOf (it is not simple, so never in a number restriction); files top-NNN.
With `anon` (TASK-133) `shoiq` also puts anonymous individuals (_:a0.._:a2) in the class and
property assertions; files anon-NNN.
The other modes:  With `shi` (TASK-18) the roles
also appear inverted (ObjectInverseOf) in restrictions, domains, ranges and SubObjectPropertyOf, and the
role axioms TransitiveObjectProperty, SymmetricObjectProperty and InverseObjectProperties are
added; files are named shi-NNN.ofn. With `card` (TASK-69) the class expressions also have min,
max and exact cardinalities, qualified or not, with n from 0 to 3 (ALC plus Q: transitive roles
stay out, since a number restriction over a non-simple role is not allowed in OWL 2); `shiq`
is `shi` and `card` together, with the number restrictions over the plain roles only
(simple roles), files card-NNN and shiq-NNN. With `func` (TASK-126) the `card` mode also has
FunctionalObjectProperty and InverseFunctionalObjectProperty axioms (and, being inverse-functional,
already has inverse roles); `shiqf` is `shiq` with them; `gci` (TASK-188) is `func` (no inverse roles) and `gcii` is `shi` (no number restrictions), with half the axioms absorbable domain GCIs `some(r, Ci) SubClassOf D` and their surroundings (the lazy domains are off with inverse roles and number restrictions together); files func-NNN and shiqf-NNN.
With `funcinv` (TASK-254) a dedicated generator for the shape that exposed the blocking bug of TASK-252: FunctionalObjectProperty
and InverseFunctionalObjectProperty on the simple roles r0, r1, inverse roles, sub-role axioms (r0, r1 and their inverses) and chains
into the complex role r2, existential chains that reach back to the start (A SubClassOf some(r, B), B SubClassOf some(s-, A), with
two to three links), qualified and unqualified cardinalities over r0, r1, and the nominal-child shape of TASK-151 (a nominal
with an edge to an anonymous node: SubClassOf(ObjectOneOf(i) some(r, C)), ObjectHasValue, property assertions). MAX_AXIOMS is
the size, so use 10 to 15; files funcinv-NNN.
With `chaindr` (TASK-203) `sroiq` also gets about a third of its axioms as chains into r2 and domains or ranges
of r2, its inverse, r0 and r1: the axioms of src/kb/chain_implied.rs; files chaindr-NNN.
With `sroiq` (TASK-20) the roles r0 and r1 are simple and r2 is the complex one: restrictions
use all three, inverted or not; ObjectHasSelf, ReflexiveObjectProperty, IrreflexiveObjectProperty,
AsymmetricObjectProperty, SymmetricObjectProperty, DisjointObjectProperties (r0, r1 only, which
must be simple), sub-roles r0, r1 below r2 and chains of two or three roles into r2 (regular: r2
only at either end) are added; no number restrictions; files sroiq-NNN.
With `shoiq` (TASK-19) `shiqf` also gets nominals and individuals i0..i2: ObjectOneOf and
ObjectHasValue in class expressions, and ClassAssertion, ObjectPropertyAssertion, SameIndividual and
DifferentIndividuals axioms; files shoiq-NNN. The cross-check then compares consistency and the
unsatisfiable classes of the whole ontology, ABox included.
With `self` (TASK-294) `shoiq` also has ObjectHasSelf anywhere, as a filler too; with `selfpos` only where it is not
negated (not under a complement, a max or exact filler, the left of SubClassOf, EquivalentClasses or
DisjointClasses); files self-NNN and selfpos-NNN. Pellet is often wrong here (docs/deviations.md, `not(self(r))`).
With `cdloop` (TASK-344) the ontologies are for CD classification: class names on the left of most axioms
(so that little is general) and no nominals, over C0..C7. Each file takes its own mix of ObjectHasSelf,
reflexive roles and the top role (self loops), inverse roles, unions and complements, equivalences, number
restrictions, domains and ranges (also complex ones), role chains and (in half the files) assertions; files
cdloop-NNN. Compare `classify` with and without --no-cd, and with Pellet (classify_crosscheck.sh, NO_CD=1 too).
With `cdback` (TASK-347) each file builds around one way for what a successor says to come back: an inverse
role, a Self or reflexive role, a chain whose only inverse is a step, the top role with nominals absorbed onto
individuals, an absorbed range, or a domain that reads a class name. A class has several told conjuncts and
successors with unions and complements in their universals. Names are C0..C6; files cdback-NNN. Also compare
`classify` with and without --no-cd (`option_crosscheck.py cd`).
With `topabox` (TASK-349) owl:topObjectProperty ties the individuals i0..i2 to the classes C0..C3: universals over it,
its inverse, a property equivalent to it, above it or fed by it through a chain, in assertions (also nested),
domains, ranges, definitions and axioms, and existentials over it on the left. Four more classes D0..D3 are defined
as `Ci and not Cj`, so that a subsumption shows as an unsatisfiable class; files topabox-NNN. Pellet leaves the
individuals out of its class tests, so ask HermiT about every file (hermit_check.py --all).
With `forced` (TASK-160) the `shiqf` mode over three roles deliberately breaks the OWL 2 DL simple-role
restrictions: any role (inverted or not) may be transitive, the target of a role chain, or have sub-roles, and
any role may then be used in a number restriction, ObjectHasSelf, FunctionalObjectProperty,
InverseFunctionalObjectProperty, IrreflexiveObjectProperty, AsymmetricObjectProperty or DisjointObjectProperties.
Pellet is lenient: it forces such a role simple and drops its transitivity and chains (docs/architecture.md, 14.x),
so this checks pellet-rs does the same; files forced-NNN.
With `merge` (TASK-199) `forced` also gets the nominals and individuals of `shoiq` and more functional and
inverse functional roles, so that nodes are merged (by functional roles, maximum restrictions, nominals) as often as
possible: the mode for looking for rules that go on with a node an earlier merge has pruned; files merge-NNN.
With `dataf` (TASK-158) the `data` mode uses xsd:float and xsd:double ranges and literals instead of the
numbers (NaN, INF, signed zeros, small values and facets over them); files dataf-NNN.
With `datak` (TASK-234) the `data` mode uses the date kinds (date, gYear, gYearMonth, gMonthDay, gDay, gMonth),
xsd:anyURI, xsd:duration, xsd:hexBinary and xsd:base64Binary: two of them per ontology, as named ranges, DataOneOf,
min/max facets (date kinds, including zones) and the Boolean combinations; files datak-NNN. Pellet throws on a
`date` range and has no binary types, and HermiT refuses what is outside the OWL 2 datatype map, so differences
are expected (docs/deviations.md), also where a zoned literal is exactly fourteen hours from an unzoned bound
("--02-14:00" against "--02"; TASK-284). Left out: the literal "--01Z"^^xsd:gMonth, which Pellet takes
to be ill typed (docs/deviations.md).
With `datakey` (TASK-222) the `data` mode also has HasKey axioms over the data properties (and sometimes
an object property), and DataPropertyAssertion axioms whose literals are one value spelled in different
datatypes of the integer family (1 as xsd:int, xsd:integer, xsd:byte, "01"), ClassAssertion and DifferentIndividuals
axioms, so that keys fire only when the literals are compared by value; files datakey-NNN. Decimals are left
out: Pellet takes "1.0"^^xsd:decimal, "1"^^xsd:decimal and "1"^^xsd:integer as different key values (BigDecimal equality), we
take them as one value (docs/deviations.md, datatype-repros/key-decimal-*.ofn).
With `finkey` (TASK-288) the ontologies are HasKey axioms over two data properties and individuals i0..i3, mostly
different, each given values from ranges of at most four: xsd:boolean, short integer intervals (also as two derived
types or with a complement), float and double ranges at the zeros, DataOneOf, and zoned dateTime instants (a value
per offset), so that keys fire because the individuals cannot all differ; files finkey-NNN. Pellet misses most of
these, so ask HermiT about the differences (hermit_check.py). Left out: unzoned dateTime and length ranges, on which
Pellet throws.
With `pigkey` (TASK-290) there is a HasKey over d0 and up to eight individuals, more or fewer than the three to six
integers they may take as values (DataOneOf, intervals, assertions, a sub-property), some choices between ranges and
classes, and all or some of the individuals different: the pigeonholes the tableau matches as a whole; files
pigkey-NNN. Ask HermiT about every file (hermit_check.py --all).
With `data` (TASK-70) the `func` mode also has the data properties d0 and d1 and individuals i0..i2:
DataSomeValuesFrom, DataAllValuesFrom, DataHasValue and data cardinalities over data ranges (integers,
decimals, bytes, facet restrictions, DataOneOf and the Boolean
combinations), DataPropertyRange, DataPropertyDomain, FunctionalDataProperty, DisjointDataProperties,
SubDataPropertyOf, and DataPropertyAssertion, NegativeDataPropertyAssertion and ClassAssertion axioms;
files data-NNN. Left out because Pellet answers wrongly there (see docs/architecture.md, 15.4):
owl:rational and owl:real (Pellet gives them a different primitive datatype from xsd:decimal and
the integers, so it finds their intersection empty), and xsd:string and xsd:boolean as named
ranges (their `intersect` ignores the complement). The cross-check compares consistency and the unsatisfiable classes, ABox included.
Writes OUTDIR/MODE-NNN.ofn: TBox and role axioms only (SubClassOf, EquivalentClasses,
DisjointClasses, SubObjectPropertyOf, ObjectPropertyDomain, ObjectPropertyRange) over classes
C0..C4 and roles r0, r1, with class expressions as the mode allows, cyclic definitions included.
Then compare `gold standard`-style: SatBatch.java (Pellet) against examples/sat_dump.rs (pellet-rs).
"""
import functools
import os
import random
import sys

out = sys.argv[1]
count = int(sys.argv[2]) if len(sys.argv) > 2 else 200
rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
max_axioms = int(sys.argv[4]) if len(sys.argv) > 4 else 7
mode = sys.argv[5] if len(sys.argv) > 5 else "alc"
assert mode in ("alc", "shi", "card", "shiq", "func", "shiqf", "sroiq", "top", "shoiq", "data", "dataf", "datak", "datakey", "forced", "merge", "gci", "gcii", "chaindr", "degen", "degend", "anon", "funcinv", "finkey", "pigkey", "self", "selfpos", "cdloop", "cdback", "topabox"), mode
selfs = mode in ("self", "selfpos")
merge = mode == "merge"
nom = mode in ("shoiq", "merge", "anon", "funcinv", "self", "selfpos")
shi = mode in ("shi", "shiq", "shiqf", "top", "shoiq", "anon", "forced", "merge", "gcii", "degen", "degend", "self", "selfpos")
forced = mode in ("forced", "merge")
top = mode == "top"
data = mode in ("data", "dataf", "datak", "datakey", "degend")
kinds = mode == "datak"
floats = mode == "dataf"
degen = mode in ("degen", "degend")
card = mode in ("card", "shiq", "func", "shiqf", "shoiq", "data", "dataf", "datak", "datakey", "forced", "merge", "gci", "degen", "degend", "anon", "self", "selfpos")
func = mode in ("func", "shiqf", "shoiq", "anon", "data", "dataf", "datak", "datakey", "forced", "merge", "gci", "degen", "degend", "self", "selfpos")
sroiq = mode in ("sroiq", "chaindr")
chaindr = mode == "chaindr"
nroles = 3 if sroiq or forced or mode in ("funcinv", "cdback") else 2
os.makedirs(out, exist_ok=True)


TOP = "<http://www.w3.org/2002/07/owl#topObjectProperty>"


def role(simple_only=False):
    r = TOP if top and not simple_only and rng.randrange(5) == 0 else ":r%d" % rng.randrange(nroles)
    return "ObjectInverseOf(%s)" % r if (shi or sroiq) and rng.randrange(3) == 0 else r


def simple():
    return ":r%d" % rng.randrange(2)


def chain_axiom():
    """A regular chain into r2: r2 only first or last (or both for r2 o r2), or neither."""
    def end():
        r = ":r%d" % rng.randrange(2)
        return "ObjectInverseOf(%s)" % r if rng.randrange(4) == 0 else r
    shape = rng.randrange(5)
    if shape == 0:
        roles = [end(), end()]
    elif shape == 1:
        roles = [end(), end(), end()]
    elif shape == 2:
        roles = [":r2", end()]
    elif shape == 3:
        roles = [end(), ":r2"]
    else:
        roles = [":r2", ":r2"]
    return "SubObjectPropertyOf(ObjectPropertyChain(%s) :r2)" % " ".join(roles)


def sroiq_axiom():
    k = rng.randrange(11)
    if k < 3:
        return chain_axiom()
    if k == 3:
        return "SubObjectPropertyOf(%s :r2)" % simple()
    if k == 4:
        return "ReflexiveObjectProperty(:r%d)" % rng.randrange(3)
    if k == 5:
        return "IrreflexiveObjectProperty(%s)" % simple()
    if k == 6:
        return "AsymmetricObjectProperty(%s)" % simple()
    if k == 7:
        return "DisjointObjectProperties(:r0 :r1)"
    if k == 8:
        return "SymmetricObjectProperty(%s)" % simple()
    if k == 9:
        return "SubObjectPropertyOf(:r0 :r1)"
    return "TransitiveObjectProperty(:r2)"


def forced_axiom():
    """A role axiom that is not valid OWL 2 DL once another axiom makes the role non-simple."""
    k = rng.randrange(16)
    r = ":r%d" % rng.randrange(3)
    if k < 3:
        return "TransitiveObjectProperty(%s)" % r
    if k < 6:
        # Mostly regular (r only first or last, the other links other roles): irregular chains are a
        # separate decline in the tableau, but a sub-role axiom can still make one.
        others = [x for x in (":r0", ":r1", ":r2") if x != r]

        def end():
            x = rng.choice(others)
            return "ObjectInverseOf(%s)" % x if rng.randrange(3) == 0 else x
        shape = rng.randrange(5)
        ends = ([end(), end()], [end(), end(), end()], [r, end()], [end(), r], [r, r])[shape]
        return "SubObjectPropertyOf(ObjectPropertyChain(%s) %s)" % (" ".join(ends), r)
    if k < 8:
        return "SubObjectPropertyOf(%s %s)" % (role(), role())
    kind = ["FunctionalObjectProperty", "InverseFunctionalObjectProperty", "IrreflexiveObjectProperty",
            "AsymmetricObjectProperty", "ReflexiveObjectProperty", "SymmetricObjectProperty"]
    if k >= 14:
        return "DisjointObjectProperties(%s %s)" % tuple(rng.sample([":r0", ":r1", ":r2"], 2))
    kind = kind[k - 8]
    return "%s(%s)" % (kind, r)


under_negation = False


def negated(make, *args):
    """make(*args) for a negated position, where `selfpos` puts no ObjectHasSelf."""
    global under_negation
    outer, under_negation = under_negation, True
    result = make(*args)
    under_negation = outer
    return result


def pair(depth):
    """Two different operands: the OWL API collapses a repeated operand, and Pellet then drops
    DisjointClasses(C, C) where the OWL specification makes C unsatisfiable."""
    while True:
        a, b = cls(depth), cls(depth)
        if a != b:
            return a, b


def degenerate(depth):
    """TASK-246: a class expression that means Top or Bottom, or a restriction that does (min 0, max
    with a Bottom filler, a complement of one, a complement of Thing), as a filler or on its own."""
    d = max(depth - 1, 0)
    c = cls(d)
    r = role(True)
    return rng.choice([
        "owl:Nothing", "owl:Thing",
        "ObjectComplementOf(owl:Thing)", "ObjectComplementOf(owl:Nothing)",
        "ObjectMinCardinality(0 %s %s)" % (r, c), "ObjectMinCardinality(0 %s)" % r,
        "ObjectComplementOf(ObjectMinCardinality(0 %s %s))" % (r, c),
        "ObjectComplementOf(ObjectMinCardinality(0 %s))" % r,
        "ObjectMaxCardinality(0 %s %s)" % (r, c), "ObjectMaxCardinality(%d %s owl:Nothing)" % (rng.randrange(4), r),
        "ObjectComplementOf(ObjectMaxCardinality(%d %s owl:Nothing))" % (rng.randrange(4), r),
        "ObjectMinCardinality(%d %s owl:Nothing)" % (rng.randrange(4), r),
        "ObjectExactCardinality(0 %s %s)" % (r, c), "ObjectExactCardinality(%d %s owl:Nothing)" % (rng.randrange(4), r),
        "ObjectMaxCardinality(%d %s owl:Thing)" % (rng.randrange(4), r),
        "ObjectComplementOf(ObjectMaxCardinality(%d %s owl:Thing))" % (rng.randrange(4), r),
        "ObjectSomeValuesFrom(%s owl:Nothing)" % r, "ObjectAllValuesFrom(%s owl:Thing)" % r,
        "ObjectUnionOf(%s ObjectComplementOf(%s))" % (c, c), "ObjectIntersectionOf(%s ObjectComplementOf(%s))" % (c, c),
        "ObjectComplementOf(ObjectUnionOf(%s ObjectComplementOf(%s)))" % (c, c),
    ])


def number(depth):
    """A min, max or exact cardinality, qualified (Thing is the unqualified one in the OWL API)."""
    kind = rng.choice(["Min", "Max", "Exact"])
    if degen and depth > 1 and rng.randrange(2):
        return "Object%sCardinality(%d %s %s)" % (kind, rng.choice([0, 1, 1, 2, 3]), role(True), degenerate(depth - 1))
    make = cls if kind == "Min" else functools.partial(negated, cls)
    filler = " " + make(depth - 1) if rng.randrange(3) else ""
    return "Object%sCardinality(%d %s%s)" % (kind, rng.randrange(4), role(True), filler)


def individual():
    return ":i%d" % rng.randrange(3)


def assertee():
    """An individual of an assertion; in the `anon` mode (TASK-133) often an anonymous one."""
    if mode == "anon" and rng.randrange(3) == 0:
        return "_:a%d" % rng.randrange(3)
    return individual()


XSD = "http://www.w3.org/2001/XMLSchema#"
NAMED_RANGES = ["xsd:integer", "xsd:integer", "xsd:decimal", "xsd:byte", "xsd:nonNegativeInteger"]


FLOAT_TYPES = ["xsd:float", "xsd:double"]
FLOAT_VALUES = ["0.0", "-0.0", "1.0", "-1.5", "2.5", "NaN", "INF", "-INF", "1e-45", "3.4e38"]


def float_literal(ty=None):
    return '"%s"^^%s' % (rng.choice(FLOAT_VALUES), ty or rng.choice(FLOAT_TYPES))


def dprop():
    return ":d%d" % rng.randrange(2)


def number_literal(decimal=False):
    if decimal and rng.randrange(2):
        return '"%d.5"^^xsd:decimal' % rng.randrange(-2, 4)
    return '"%d"^^xsd:integer' % rng.randrange(-2, 5)


# TASK-234: kind -> (literals, bounds for min/max facets or None). Close values, so that adjacent
# days and years, equal durations spelled differently, and zoned against unzoned all come up.
KINDS = {
    "gYear": (["2000", "2001", "2002", "1999", "0001", "-0001", "2000Z", "2001+14:00", "12345678901234567890"], True),
    "date": (["2000-01-01", "2000-01-02", "2000-01-03", "2000-02-29", "2000-01-01Z", "2000-01-02-14:00"], True),
    "gYearMonth": (["2000-01", "2000-02", "2001-01", "2000-12", "2000-01Z"], True),
    "gMonthDay": (["--01-01", "--01-02", "--02-29", "--12-31", "--01-01Z"], True),
    "gDay": (["---01", "---02", "---31", "---01Z"], True),
    "gMonth": (["--01", "--02", "--12", "--01+01:00", "--02-14:00"], True),
    "anyURI": (["http://x/a", "http://x/b", "http://x/a/b", "urn:x", "", "a%20b"], False),
    "duration": (["P1Y", "P12M", "P1D", "PT24H", "P1M", "P30D", "PT0S", "-P1D", "P1Y1M", "PT1.5S"], False),
    "hexBinary": (["0A", "0a", "FF", "", "0AFF", "00"], False),
    "base64Binary": (["AA==", "AQI=", "/w==", "", "AAAA"], False),
}
kind_pair = []


def kind_literal(kind):
    return '"%s"^^xsd:%s' % (rng.choice(KINDS[kind][0]), kind)


def kind_range(kind, depth):
    k = rng.randrange(8 if depth else 5)
    if k < 3:
        return "xsd:" + kind
    if k < 5 and KINDS[kind][1]:
        facets = rng.sample(["xsd:minInclusive", "xsd:minExclusive", "xsd:maxInclusive", "xsd:maxExclusive"],
                            rng.randrange(1, 3))
        return "DatatypeRestriction(xsd:%s %s)" % (kind, " ".join(
            "%s %s" % (f, kind_literal(kind)) for f in facets))
    if k < 5:
        return "DataOneOf(%s)" % " ".join(sorted(set(kind_literal(kind) for _ in range(rng.randrange(1, 4)))))
    if k == 5:
        return "DataComplementOf(%s)" % kind_range(rng.choice(kind_pair), depth - 1)
    a, b = (kind_range(rng.choice(kind_pair), depth - 1) for _ in range(2))
    if a == b:
        return a
    return "Data%sOf(%s %s)" % ("Intersection" if k == 6 else "Union", a, b)


def dliteral():
    if mode == "datakey":
        return key_literal()
    if kinds:
        return kind_literal(rng.choice(kind_pair)) if rng.randrange(8) else '"a"'
    if floats:
        return float_literal() if rng.randrange(6) else '"a"'
    k = rng.randrange(8)
    if k < 6:
        return number_literal(True)
    if k == 6:
        return '"a"' if rng.randrange(2) else '"b"'
    return '"true"^^xsd:boolean'


def drange(depth):
    if kinds:
        return kind_range(rng.choice(kind_pair), depth)
    k = rng.randrange(9 if depth else 5)
    if floats and k in (0, 1, 2, 8):
        return rng.choice(FLOAT_TYPES)
    if floats and k == 3:
        base = rng.choice(FLOAT_TYPES)
        facets = rng.sample(["xsd:minInclusive", "xsd:minExclusive", "xsd:maxInclusive", "xsd:maxExclusive"],
                            rng.randrange(1, 3))
        return "DatatypeRestriction(%s %s)" % (base, " ".join(
            "%s %s" % (f, float_literal(base)) for f in facets))
    if floats and k == 4:
        n = rng.randrange(1, 4)
        return "DataOneOf(%s)" % " ".join(sorted(set(float_literal() for _ in range(n))))
    if k < 3:
        return rng.choice(NAMED_RANGES)
    if k == 3:
        base = rng.choice(["xsd:integer", "xsd:decimal", "xsd:integer"])
        facets = rng.sample(["xsd:minInclusive", "xsd:minExclusive", "xsd:maxInclusive", "xsd:maxExclusive"],
                            rng.randrange(1, 3))
        return "DatatypeRestriction(%s %s)" % (base, " ".join(
            "%s %s" % (f, number_literal(base == "xsd:decimal")) for f in facets))
    if k == 4:
        n = rng.randrange(1, 4)
        if rng.randrange(4) == 0:
            return "DataOneOf(%s)" % " ".join(sorted(set(rng.choice(['"a"', '"b"', '"true"^^xsd:boolean']) for _ in range(n))))
        return "DataOneOf(%s)" % " ".join(sorted(set(number_literal(True) for _ in range(n))))
    if k == 5:
        return "DataComplementOf(%s)" % drange(depth - 1)
    if k in (6, 7):
        a, b = drange(depth - 1), drange(depth - 1)
        return "DataIntersectionOf(%s %s)" % (a, b) if a != b and k == 6 else (
            "DataUnionOf(%s %s)" % (a, b) if a != b else a)
    return rng.choice(NAMED_RANGES)


def ddegenerate(depth):
    """TASK-246: a data range that is all of rdfs:Literal or nothing, however spelled."""
    r = drange(max(depth - 1, 0))
    return rng.choice([
        "rdfs:Literal", "DataComplementOf(rdfs:Literal)", "DataUnionOf(%s DataComplementOf(%s))" % (r, r),
        "DataIntersectionOf(%s DataComplementOf(%s))" % (r, r),
        "DataComplementOf(DataUnionOf(%s DataComplementOf(%s)))" % (r, r),
    ])


def dnumber(depth):
    kind = rng.choice(["Min", "Max", "Exact"])
    if degen and depth > 1 and rng.randrange(2):
        return "Data%sCardinality(%d %s %s)" % (kind, rng.choice([0, 1, 1, 2, 3]), dprop(), ddegenerate(depth - 1))
    rng_ = " " + drange(depth - 1) if rng.randrange(3) else ""
    return "Data%sCardinality(%d %s%s)" % (kind, rng.randrange(4), dprop(), rng_)


def cls(depth):
    if selfs and rng.randrange(6) == 0 and not (mode == "selfpos" and under_negation):
        return "ObjectHasSelf(%s)" % role(True)
    k = rng.randrange((16 if nom else 14 if forced else 13 if card else 11 if sroiq else 10) if depth else 3)
    if data and depth and rng.randrange(3) == 0:
        k = rng.randrange(5)
        if k == 0:
            return "DataSomeValuesFrom(%s %s)" % (dprop(), drange(depth - 1))
        if k == 1:
            return "DataAllValuesFrom(%s %s)" % (dprop(), drange(depth - 1))
        if k == 2:
            return "DataHasValue(%s %s)" % (dprop(), dliteral())
        return dnumber(depth)
    if nom and k >= 13:
        if k == 13:
            return "ObjectOneOf(%s)" % individual()
        if k == 14:
            return "ObjectOneOf(%s %s)" % tuple(rng.sample([":i0", ":i1", ":i2"], 2))
        return "ObjectHasValue(%s %s)" % (simple() if rng.randrange(2) else role(), individual())
    if sroiq and k == 10:
        return "ObjectHasSelf(%s)" % simple()
    if forced and k == 13:
        return "ObjectHasSelf(%s)" % role()
    if degen and depth and k >= 3 and rng.randrange(6) == 0:
        return degenerate(depth)
    if k >= 10:
        return number(depth)
    if k < 3:
        return ":C%d" % rng.randrange(5)
    if k == 3:
        return "ObjectComplementOf(%s)" % negated(cls, depth - 1)
    if k in (4, 5):
        return "ObjectIntersectionOf(%s %s)" % pair(depth - 1)
    if k == 6:
        return "ObjectUnionOf(%s %s)" % pair(depth - 1)
    name = "ObjectSomeValuesFrom" if k in (7, 8) else "ObjectAllValuesFrom"
    return "%s(%s %s)" % (name, role(), cls(depth - 1))


def write(n, axioms):
    decls = ["Declaration(Class(:C%d))" % i for i in range({"cdloop": 8, "cdback": 7, "topabox": 4}.get(mode, 5))]
    if mode == "topabox":
        decls += ["Declaration(Class(:D%d))" % i for i in range(4)]
    individuals = {"finkey": 4, "pigkey": 8, "cdloop": 3, "cdback": 2, "topabox": 3}.get(mode, 3 if nom or data else 0)
    decls += ["Declaration(NamedIndividual(:i%d))" % i for i in range(individuals)]
    decls += ["Declaration(ObjectProperty(:r%d))" % i for i in range(nroles)]
    if data or mode in ("finkey", "pigkey"):
        decls += ["Declaration(DataProperty(:d%d))" % i for i in range(2)]
    with open(os.path.join(out, "%s-%03d.ofn" % (mode, n)), "w") as f:
        f.write("Prefix(:=<http://example.org/t#>)\nPrefix(xsd:=<%s>)\nPrefix(owl:=<http://www.w3.org/2002/07/owl#>)\nPrefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\nOntology(<http://example.org/t%d>\n" % (XSD, n))
        f.write("\n".join(decls + axioms) + "\n)\n")



def funcinv_ontology():
    """TASK-254: one ontology of the `funcinv` mode, as a list of axioms."""
    def srole():
        r = ":r%d" % rng.randrange(2)
        return "ObjectInverseOf(%s)" % r if rng.randrange(2) else r

    def arole():
        r = ":r%d" % rng.randrange(3)
        return "ObjectInverseOf(%s)" % r if rng.randrange(2) else r

    def named():
        return ":C%d" % rng.randrange(5)

    def filler():
        k = rng.randrange(8)
        if k < 5:
            return named()
        if k == 5:
            return "ObjectComplementOf(%s)" % named()
        if k == 6:
            return "ObjectIntersectionOf(%s)" % " ".join(rng.sample([":C%d" % i for i in range(5)], 2))
        return "ObjectSomeValuesFrom(%s %s)" % (arole(), named())

    def card():
        kind = rng.choice(["Min", "Max", "Max", "Exact"])
        q = " " + filler() if rng.randrange(2) else ""
        return "Object%sCardinality(%d %s%s)" % (kind, rng.choice([1, 1, 2]), srole(), q)

    def cycle():
        n = rng.randrange(2, 4)
        cs = rng.sample(range(5), n)
        out = []
        for i in range(n):
            a, b = cs[i], cs[(i + 1) % n]
            out.append("SubClassOf(:C%d ObjectSomeValuesFrom(%s :C%d))" % (a, arole(), b))
        return out

    def nominal_child():
        i = individual()
        k = rng.randrange(5)
        if k == 0:
            return "SubClassOf(ObjectOneOf(%s) ObjectSomeValuesFrom(%s %s))" % (i, arole(), filler())
        if k == 1:
            return "SubClassOf(ObjectOneOf(%s) %s)" % (i, rng.choice([card(), named()]))
        if k == 2:
            return "ClassAssertion(%s %s)" % (rng.choice([named(), card(), filler()]), i)
        if k == 3:
            return "ObjectPropertyAssertion(:r%d %s %s)" % (rng.randrange(2), i, individual())
        return "SubClassOf(%s ObjectOneOf(%s))" % (named(), i)

    axioms = []
    n = max(rng.randrange(max_axioms - 3, max_axioms + 1), 4)
    while len(axioms) < n:
        k = rng.randrange(20)
        if k < 4:
            axioms += cycle()
        elif k < 7:
            axioms.append(rng.choice(["Functional", "InverseFunctional"]) + "ObjectProperty(:r%d)" % rng.randrange(2))
        elif k < 9:
            axioms.append("SubObjectPropertyOf(%s %s)" % tuple(rng.sample([":r0", "ObjectInverseOf(:r0)", ":r1", "ObjectInverseOf(:r1)"], 2))
                          if rng.randrange(3) else "SubObjectPropertyOf(%s :r2)" % srole())
        elif k == 9:
            axioms.append(chain_axiom())
        elif k == 10:
            axioms.append("InverseObjectProperties(:r0 :r1)")
        elif k < 13:
            axioms.append("SubClassOf(%s %s)" % (named(), card()))
        elif k < 15:
            axioms.append("SubClassOf(%s %s)" % (rng.choice([named(), card()]), filler()))
        elif k < 17:
            axioms.append("SubClassOf(%s ObjectAllValuesFrom(%s %s))" % (named(), arole(), filler()))
        elif k == 17:
            axioms.append("DisjointClasses(%s)" % " ".join(rng.sample([":C%d" % i for i in range(5)], 2)))
        else:
            axioms.append(nominal_child())
    return axioms


def cdloop_ontology():
    """TASK-344: one ontology of the `cdloop` mode, as a list of axioms."""
    selves, reflexive, inverses, unions, numbers = (rng.randrange(2) for _ in range(5))
    chains = rng.randrange(4) == 0
    top_role = rng.randrange(6) == 0
    # Names in a random order, so that a subsumee is as often placed before its subsumer as after.
    names = rng.sample([":C%d" % i for i in range(8)], 8)

    def named():
        return rng.choice(names)

    def role(restricted=False):
        # r2 is the one with chains, so it is not in number or Self restrictions.
        if top_role and not restricted and rng.randrange(8) == 0:
            return TOP
        r = ":r%d" % rng.randrange(2 if restricted else 3)
        return "ObjectInverseOf(%s)" % r if inverses and rng.randrange(3) == 0 else r

    def expr(depth):
        k = rng.randrange(14 if depth else 3)
        if k < 3:
            return named()
        if k == 3:
            return "ObjectComplementOf(%s)" % (named() if rng.randrange(3) else expr(depth - 1))
        if k == 4:
            return "ObjectIntersectionOf(%s %s)" % (expr(depth - 1), expr(depth - 1))
        if k == 5 and unions:
            return "ObjectUnionOf(%s %s)" % (expr(depth - 1), expr(depth - 1))
        if k in (6, 7, 8):
            return "ObjectAllValuesFrom(%s %s)" % (role(), expr(depth - 1))
        if k in (9, 10):
            return "ObjectSomeValuesFrom(%s %s)" % (role(), expr(depth - 1))
        if k in (11, 12) and selves:
            return "ObjectHasSelf(%s)" % role(True)
        if k == 13 and numbers:
            return "Object%sCardinality(%d %s %s)" % (
                rng.choice(["Min", "Max", "Max", "Exact"]), rng.randrange(3), role(True), expr(depth - 1))
        return named()

    def axiom():
        k = rng.randrange(25)
        if k == 24 and inverses:
            return rng.choice(["InverseObjectProperties(:r0 :r1)", "SymmetricObjectProperty(:r%d)" % rng.randrange(2)])
        if k < 11:
            return "SubClassOf(%s %s)" % (named(), expr(2))
        if k < 14:
            return "EquivalentClasses(%s %s)" % (named(), expr(2))
        if k == 14:
            return "DisjointClasses(%s %s)" % tuple(rng.sample(names, 2))
        if k == 15:
            return "SubClassOf(%s %s)" % (expr(1), expr(1))
        if k == 16:
            return "ObjectPropertyDomain(%s %s)" % (role(True), expr(rng.randrange(3)))
        if k == 17:
            return "ObjectPropertyRange(%s %s)" % (role(True), expr(rng.randrange(3)))
        if k == 18 and reflexive:
            return "ReflexiveObjectProperty(%s)" % role(True)
        if k == 19:
            return "SubObjectPropertyOf(%s %s)" % (role(True), role())
        if k == 20 and chains:
            return rng.choice(["SubObjectPropertyOf(ObjectPropertyChain(%s %s) :r2)" % (role(True), role(True)),
                               "TransitiveObjectProperty(:r2)"])
        if k == 21 and numbers:
            return "FunctionalObjectProperty(%s)" % role(True)
        return "SubClassOf(%s %s)" % (named(), named())

    axioms = [axiom() for _ in range(rng.randrange(3, max_axioms + 1))]
    if rng.randrange(2):
        individuals = [":i0", ":i1", ":i2"]
        for _ in range(rng.randrange(1, 5)):
            if rng.randrange(2):
                axioms.append("ClassAssertion(%s %s)" % (expr(1), rng.choice(individuals)))
            else:
                axioms.append("ObjectPropertyAssertion(:r%d %s %s)" % (
                    rng.randrange(3), rng.choice(individuals), rng.choice(individuals)))
    return axioms


def cdback_ontology():
    """TASK-347: one ontology of the `cdback` mode, as a list of axioms."""
    names = rng.sample([":C%d" % i for i in range(7)], 7)
    how = rng.choice(["inverse", "self", "reflexive", "chain", "chain", "nominal", "range", "domain"])
    r, s, t = ":r0", ":r1", ":r2"
    inv = "ObjectInverseOf(%s)"
    thing = "owl:Thing"

    def named():
        # Few names, so that what comes back meets what a class says itself; mostly not the
        # child's or the parent's, which would close a cycle.
        return rng.choice(names[rng.choice([2, 2, 2, 0]):rng.choice([4, 5, 7])])

    def literal():
        return named() if rng.randrange(3) else "ObjectComplementOf(%s)" % named()

    def back():
        if how == "inverse" or how == "domain":
            return inv % r
        if how in ("self", "reflexive", "range"):
            return rng.choice([r, r, inv % r]) if how != "reflexive" else r
        if how == "chain":
            return t
        return "owl:topObjectProperty"

    def returning():
        """What a successor can say that reaches its predecessor."""
        k = rng.randrange(6)
        if k == 0:
            return "ObjectUnionOf(ObjectAllValuesFrom(%s %s) ObjectAllValuesFrom(%s %s))" % (back(), literal(), back(), literal())
        if k == 1:
            return "ObjectAllValuesFrom(%s ObjectUnionOf(%s %s))" % (back(), literal(), literal())
        if k == 2:
            return "ObjectAllValuesFrom(%s ObjectAllValuesFrom(%s %s))" % (back(), r, literal())
        return "ObjectAllValuesFrom(%s %s)" % (back(), literal())

    def edge():
        k = rng.randrange(6)
        if how == "self" and k < 3:
            return "ObjectHasSelf(%s)" % r
        if k == 5:
            return literal()
        filler = rng.choice([thing, named(), returning()])
        return "ObjectSomeValuesFrom(%s %s)" % (r, filler)

    def parent_body():
        k = rng.randrange(6)
        if k == 0:
            return edge()
        if k == 5:
            return "ObjectIntersectionOf(%s ObjectAllValuesFrom(%s ObjectUnionOf(%s %s)))" % (edge(), back(), literal(), literal())
        if k == 1:
            return "ObjectAllValuesFrom(%s %s)" % (r, returning())
        if k == 2:
            return "ObjectAllValuesFrom(%s ObjectUnionOf(%s %s))" % (back(), literal(), literal())
        if k == 3:
            # A conjunction written so that only its normal form shows it.
            return "ObjectComplementOf(ObjectUnionOf(ObjectComplementOf(%s) ObjectComplementOf(%s)))" % (named(), edge())
        return "ObjectIntersectionOf(%s ObjectAllValuesFrom(%s %s))" % (edge(), r, returning())

    child, parent, other = names[0], names[1], names[2]
    axioms = ["SubClassOf(%s %s)" % (child, parent)]
    for _ in range(rng.randrange(0, 3)):
        k = rng.randrange(5)
        if k == 0:
            axioms.append("SubClassOf(%s ObjectComplementOf(%s))" % (child, named()))
        elif k == 1:
            axioms.append("SubClassOf(%s ObjectAllValuesFrom(%s %s))" % (child, r, returning()))
        elif k == 2:
            axioms.append("SubClassOf(%s %s)" % (child, other))
        elif k == 3:
            axioms.append("DisjointClasses(%s %s)" % (child, rng.choice(names[2:4])))
        else:
            axioms.append("SubClassOf(%s %s)" % (child, literal()))
    if rng.randrange(2):
        # What the child says against one of the choices that come back.
        axioms.append("SubClassOf(%s ObjectComplementOf(%s))" % (child, rng.choice(names[2:4])))
    for _ in range(rng.randrange(1, 4)):
        axioms.append("SubClassOf(%s %s)" % (rng.choice([parent, parent, other, named()]), parent_body()))
    for _ in range(rng.randrange(0, 3)):
        axioms.append("SubClassOf(%s %s)" % (named(), rng.choice([edge(), returning(), literal(), named()])))
    if how == "reflexive":
        axioms.append("ReflexiveObjectProperty(%s)" % r)
        if rng.randrange(3) == 0:
            axioms.append("ObjectPropertyDomain(%s %s)" % (r, "ObjectSomeValuesFrom(%s %s)" % (s, named())))
    if how == "chain":
        chain = rng.choice([[inv % r, r, inv % r], [inv % r, r, inv % r], [inv % r, r], [r, inv % r], [inv % r, inv % r]])
        axioms.append("SubObjectPropertyOf(ObjectPropertyChain(%s) %s)" % (" ".join(chain), t))
        # The universals over the chain's role usually sit a step down.
        for _ in range(rng.randrange(1, 3)):
            deep = "ObjectAllValuesFrom(%s %s)" % (t, literal())
            if rng.randrange(2):
                deep = "ObjectAllValuesFrom(%s %s)" % (r, deep)
            axioms.append("SubClassOf(%s %s)" % (rng.choice([child, parent, other]), deep))
        axioms.append("SubClassOf(%s ObjectSomeValuesFrom(%s %s))" % (parent, r, rng.choice([thing, other, named()])))
        if rng.randrange(2):
            # Deeper successors of a kind, for blocking.
            axioms.append("SubClassOf(%s ObjectSomeValuesFrom(%s %s))" % (other, r, other))
    if how == "nominal":
        for _ in range(rng.randrange(1, 4)):
            left = rng.choice(["ObjectOneOf(:i0)", "ObjectOneOf(:i0 :i1)", "ObjectSomeValuesFrom(%s ObjectOneOf(:i0))" % r])
            right = rng.choice([returning(), "ObjectAllValuesFrom(owl:topObjectProperty ObjectUnionOf(%s %s))" % (literal(), literal()), literal()])
            axioms.append("SubClassOf(%s %s)" % (left, right))
    if how == "range":
        for _ in range(rng.randrange(1, 3)):
            axioms.append("SubClassOf(owl:Thing ObjectAllValuesFrom(%s %s))" % (rng.choice([r, r, inv % r]), literal()))
        axioms.append("SubClassOf(%s ObjectSomeValuesFrom(%s %s))" % (parent, rng.choice([r, inv % r]), thing))
    if how == "domain":
        for _ in range(rng.randrange(1, 3)):
            axioms.append("SubClassOf(ObjectSomeValuesFrom(%s %s) ObjectAllValuesFrom(%s %s))" % (back(), named(), back(), literal()))
        axioms.append("SubClassOf(%s ObjectSomeValuesFrom(%s %s))" % (parent, r, thing))
    rng.shuffle(axioms)
    return axioms


def topabox_ontology():
    """TASK-349: one ontology of the `topabox` mode, as a list of axioms."""
    # How the universal role is named: itself, inverted, or another property that is it.
    how = rng.choice(["top", "top", "top", "inverse", "equivalent", "super", "chain"])
    universal = {"top": "owl:topObjectProperty", "inverse": "ObjectInverseOf(owl:topObjectProperty)",
                 "equivalent": ":r1", "super": ":r1", "chain": ":r1"}[how]
    individuals = [":i0", ":i1", ":i2"]

    def named():
        return ":C%d" % rng.randrange(4)

    def literal():
        return named() if rng.randrange(2) else "ObjectComplementOf(%s)" % named()

    def filler():
        return literal() if rng.randrange(2) else "ObjectUnionOf(%s %s)" % (literal(), literal())

    def everywhere():
        """What an element says of every element (through the chain: of every `r0` successor)."""
        return "ObjectAllValuesFrom(%s %s)" % (universal, filler())

    def expr():
        k = rng.randrange(8)
        if k < 3:
            return everywhere()
        if k == 3:
            return "ObjectSomeValuesFrom(:r0 %s)" % rng.choice([everywhere(), literal()])
        if k == 4:
            return "ObjectUnionOf(%s %s)" % (everywhere(), literal())
        if k == 5:
            return "ObjectComplementOf(ObjectSomeValuesFrom(%s %s))" % (universal, literal())
        return literal()

    axioms = []
    if how == "equivalent":
        axioms.append("EquivalentObjectProperties(:r1 owl:topObjectProperty)")
    elif how == "super":
        axioms.append("SubObjectPropertyOf(owl:topObjectProperty :r1)")
    elif how == "chain":
        axioms.append("SubObjectPropertyOf(ObjectPropertyChain(owl:topObjectProperty :r0) :r1)")
        axioms.append("SubClassOf(%s ObjectSomeValuesFrom(:r0 owl:Thing))" % named())
    for _ in range(rng.randrange(1, 4)):
        axioms.append("ClassAssertion(%s %s)" % (expr(), rng.choice(individuals)))
    if rng.randrange(3) == 0:
        axioms.append("ObjectPropertyAssertion(:r0 %s %s)" % (rng.choice(individuals), rng.choice(individuals)))
    for _ in range(rng.randrange(2, max_axioms + 1)):
        k = rng.randrange(10)
        if k == 0:
            axioms.append("ObjectPropertyDomain(:r0 %s)" % everywhere())
        elif k == 1:
            axioms.append("ObjectPropertyRange(:r0 %s)" % everywhere())
        elif k == 2:
            axioms.append("EquivalentClasses(%s %s)" % (named(), everywhere()))
        elif k == 3:
            axioms.append("SubClassOf(%s %s)" % (named(), expr()))
        elif k == 4:
            axioms.append("SubClassOf(ObjectSomeValuesFrom(%s %s) %s)" % (universal, literal(), literal()))
        elif k == 5:
            axioms.append("DisjointClasses(%s %s)" % tuple(rng.sample([":C%d" % i for i in range(4)], 2)))
        elif k == 6:
            axioms.append("SubClassOf(%s ObjectSomeValuesFrom(%s %s))" % (named(), rng.choice([":r0", universal])
                          if how != "chain" else ":r0", literal()))
        else:
            axioms.append("SubClassOf(%s %s)" % (named(), literal()))
    for d in range(4):
        axioms.append("EquivalentClasses(:D%d ObjectIntersectionOf(:C%d ObjectComplementOf(:C%d)))"
                      % ((d,) + tuple(rng.sample(range(4), 2))))
    return axioms


SPELLINGS = {
    0: ['"0"^^xsd:integer', '"0"^^xsd:int', '"0"^^xsd:byte', '"+0"^^xsd:integer', '"00"^^xsd:long'],
    1: ['"1"^^xsd:integer', '"1"^^xsd:int', '"1"^^xsd:short', '"01"^^xsd:integer', '"+1"^^xsd:int'],
    2: ['"2"^^xsd:integer', '"2"^^xsd:long', '"2"^^xsd:nonNegativeInteger'],
}


def key_literal():
    """TASK-222: a number in one of several spellings (no strings: Pellet merges the values of a
    functional property across datatypes, datatype-repros/functional-merges-values-of-different-types.ofn)."""
    return rng.choice(SPELLINGS[rng.randrange(3)])


def datakey_axioms():
    """TASK-222: HasKey axioms and the assertions that make them fire."""
    axioms = []
    for _ in range(rng.randrange(1, 3)):
        objects, datas = rng.choice([("", ":d0"), ("", ":d1"), ("", ":d0 :d1"), (":r0", ":d0"), (":r1", ":d1 :d0")])
        axioms.append("HasKey(%s (%s) (%s))" % (rng.choice([":C%d" % rng.randrange(5), "owl:Thing"]), objects, datas))
    for _ in range(rng.randrange(3, 8)):
        axioms.append("DataPropertyAssertion(%s %s %s)" % (dprop(), individual(), key_literal()))
    for _ in range(rng.randrange(0, 3)):
        axioms.append("ClassAssertion(:C%d %s)" % (rng.randrange(5), individual()))
    for _ in range(rng.randrange(0, 3)):
        axioms.append("ObjectPropertyAssertion(:r%d %s %s)" % (rng.randrange(2), individual(), individual()))
    if rng.randrange(3) == 0:
        axioms.append("DifferentIndividuals(%s)" % " ".join(rng.sample([":i0", ":i1", ":i2"], 2)))
    return axioms


def interval(datatype, low, high):
    return 'DatatypeRestriction(%s xsd:minInclusive "%s"^^%s xsd:maxInclusive "%s"^^%s)' % (
        datatype, low, datatype, high, datatype)


# TASK-288: family -> (its datatype, literals). The datetime literals are two instants, one at two offsets.
FINITE = {
    "boolean": ("xsd:boolean", ["true", "false"]),
    "integer": ("xsd:integer", ["0", "1", "2", "3"]),
    "float": ("xsd:float", ["0.0", "-0.0", "1.0"]),
    "double": ("xsd:double", ["0.0", "-0.0", "1.0"]),
    "dateTime": ("xsd:dateTime", ["2000-01-01T00:00:00Z", "2000-01-01T01:00:00+01:00", "2000-01-02T00:00:00Z"]),
}


def finite_literal(family):
    datatype, forms = FINITE[family]
    return '"%s"^^%s' % (rng.choice(forms), datatype)


def finite_range(family):
    """A range of the family with few values (a dateTime instant has one for each offset)."""
    datatype, forms = FINITE[family]
    if rng.randrange(5) == 0:
        return "DataOneOf(%s)" % " ".join(sorted(set(finite_literal(family) for _ in range(rng.randrange(1, 4)))))
    if family == "boolean":
        if rng.randrange(4) == 0:
            return "DataIntersectionOf(xsd:boolean DataComplementOf(DataOneOf(%s)))" % finite_literal(family)
        return datatype
    if family == "integer":
        low = rng.randrange(3)
        high = low + rng.choice([0, 0, 1, 1, 2, 3])
        k = rng.randrange(6)
        if k == 0:
            return "DataIntersectionOf(xsd:nonNegativeInteger xsd:nonPositiveInteger)"
        if k == 1:
            return ('DataIntersectionOf(DatatypeRestriction(xsd:integer xsd:minInclusive "%d"^^xsd:integer) '
                    'DataComplementOf(DatatypeRestriction(xsd:integer xsd:minExclusive "%d"^^xsd:integer)))') % (low, high)
        return interval(datatype, low, high)
    if family == "dateTime":
        form = rng.choice(forms)
        return interval(datatype, form, form)
    low, high = rng.choice([("0.0", "0.0"), ("-0.0", "-0.0"), ("-0.0", "0.0"), ("1.0", "1.0")])
    return interval(datatype, low, high)


def finkey_ontology():
    """TASK-288: one ontology of the `finkey` mode, as a list of axioms."""
    families = rng.sample(sorted(FINITE), rng.choice([1, 1, 1, 2]))
    individuals = [":i%d" % i for i in range(4)]

    def family():
        return rng.choice(families)

    def restriction():
        k = rng.randrange(10)
        p = ":d0" if rng.randrange(4) else ":d1"
        if k < 5:
            return "DataSomeValuesFrom(%s %s)" % (p, finite_range(family()))
        if k == 5:
            return "DataHasValue(%s %s)" % (p, finite_literal(family()))
        if k == 6:
            return "DataMinCardinality(2 %s %s)" % (p, finite_range(family()))
        if k == 7:
            return "DataAllValuesFrom(%s %s)" % (p, finite_range(family()))
        if k == 8:
            return "ObjectUnionOf(DataSomeValuesFrom(%s %s) :C%d)" % (p, finite_range(family()), rng.randrange(2))
        return ":C%d" % rng.randrange(2)

    key = "HasKey(%s () (%s))" % (rng.choice(["owl:Thing", "owl:Thing", ":C0"]), rng.choice([":d0", ":d0", ":d0 :d1"]))
    axioms = [key]
    shared = restriction()
    for i in individuals[:rng.randrange(2, 5)]:
        axioms.append("ClassAssertion(%s %s)" % (shared if rng.randrange(2) else restriction(), i))
        if rng.randrange(3) == 0:
            axioms.append("ClassAssertion(%s %s)" % (restriction(), i))
    if rng.randrange(4):
        axioms.append("DifferentIndividuals(%s)" % " ".join(individuals[:rng.choice([2, 3, 3, 4])]))
    for _ in range(rng.randrange(0, 4)):
        k = rng.randrange(6)
        p = ":d%d" % rng.randrange(2)
        if k == 0:
            axioms.append("DataPropertyRange(%s %s)" % (p, finite_range(family())))
        elif k == 1:
            axioms.append("FunctionalDataProperty(%s)" % p)
        elif k == 2:
            axioms.append("SubDataPropertyOf(:d1 :d0)")
        elif k == 3:
            axioms.append("DataPropertyAssertion(%s %s %s)" % (p, rng.choice(individuals), finite_literal(family())))
        elif k == 4:
            axioms.append("NegativeDataPropertyAssertion(%s %s %s)" % (p, rng.choice(individuals), finite_literal(family())))
        else:
            axioms.append("SubClassOf(:C%d %s)" % (rng.randrange(2), restriction()))
    return axioms


def pigkey_ontology():
    """TASK-290: one ontology of the `pigkey` mode, as a list of axioms."""
    k = rng.randrange(3, 7)

    def literal():
        return '"%d"^^xsd:integer' % rng.randrange(k)

    def values():
        form = rng.randrange(4)
        if form == 0:
            return interval("xsd:integer", 0, k - 1)
        if form == 1:
            low = rng.randrange(k - 1)
            return interval("xsd:integer", low, rng.randrange(low, k))
        size = rng.choice([k, k, k - 1, 2, 1])
        return "DataOneOf(%s)" % " ".join('"%d"^^xsd:integer' % v for v in sorted(rng.sample(range(k), size)))

    sub_property = rng.randrange(4) == 0

    def some():
        p = ":d1" if sub_property and rng.randrange(3) == 0 else ":d0"
        return "DataSomeValuesFrom(%s %s)" % (p, values())

    key_class = rng.choice(["owl:Thing", "owl:Thing", "owl:Thing", ":C0"])
    individuals = [":i%d" % i for i in range(rng.randrange(3, min(k + 3, 9)))]
    shared = some()
    axioms = ["HasKey(%s () (:d0))" % key_class]
    if sub_property:
        axioms.append("SubDataPropertyOf(:d1 :d0)")
    for i in individuals:
        form = rng.randrange(12)
        if form < 4:
            c = shared
        elif form < 7:
            c = some()
        elif form == 7:
            c = "ObjectUnionOf(%s %s)" % (some(), some())
        elif form == 8:
            c = "ObjectUnionOf(%s :C1)" % some()
        elif form == 9:
            c = "ObjectIntersectionOf(%s DataAllValuesFrom(:d0 %s))" % (some(), values())
        elif form == 10:
            c = "ObjectUnionOf(:C1 :C2)"
        else:
            c = None
            axioms.append("DataPropertyAssertion(:d0 %s %s)" % (i, literal()))
        if c:
            axioms.append("ClassAssertion(%s %s)" % (c, i))
        if key_class == ":C0":
            axioms.append("ClassAssertion(%s %s)" % (rng.choice([":C0", ":C0", ":C0", "ObjectUnionOf(:C0 :C2)"]), i))
    if rng.randrange(3):
        axioms.append("DifferentIndividuals(%s)" % " ".join(individuals))
    else:
        for _ in range(rng.randrange(1, 2 * len(individuals))):
            axioms.append("DifferentIndividuals(%s)" % " ".join(rng.sample(individuals, 2)))
    for _ in range(rng.randrange(0, 4)):
        form = rng.randrange(4)
        if form == 0:
            axioms.append("SubClassOf(:C1 %s)" % some())
        elif form == 1:
            axioms.append("SubClassOf(:C2 DataAllValuesFrom(:d0 %s))" % values())
        elif form == 2:
            axioms.append("DisjointClasses(:C1 :C2)")
        else:
            axioms.append("ClassAssertion(ObjectUnionOf(ObjectOneOf(%s) :C1) %s)" % tuple(rng.sample(individuals, 2)))
    return axioms


for n in range(count):
    axioms = []
    if mode == "pigkey":
        write(n, pigkey_ontology())
        continue
    if mode == "finkey":
        write(n, finkey_ontology())
        continue
    if mode == "funcinv":
        write(n, funcinv_ontology())
        continue
    if mode == "cdloop":
        write(n, cdloop_ontology())
        continue
    if mode == "topabox":
        write(n, topabox_ontology())
        continue
    if mode == "cdback":
        write(n, cdback_ontology())
        continue
    if kinds:
        kind_pair = rng.sample(sorted(KINDS), 2)
    for _ in range(rng.randrange(2, max_axioms)):
        k = rng.randrange(15 if shi else 12)
        if chaindr and rng.randrange(3) == 0:
            # TASK-203: a chain into r2 and a domain or range on r2 (or its inverse, or a sub-role
            # that has one), the axioms of chain_implied.rs.
            if rng.randrange(2):
                axioms.append(chain_axiom())
            else:
                s = rng.choice([":r2", ":r2", "ObjectInverseOf(:r2)", ":r0", ":r1"])
                axioms.append("ObjectProperty%s(%s %s)" % (rng.choice(["Domain", "Range"]), s, cls(1)))
            continue
        if sroiq and rng.randrange(3) == 0:
            axioms.append(sroiq_axiom())
            continue
        if forced and rng.randrange(2) == 0:
            axioms.append(forced_axiom())
            continue
        if merge and rng.randrange(3) == 0:
            axioms.append(rng.choice(["Functional", "InverseFunctional"]) + "ObjectProperty(:r%d)" % rng.randrange(3))
            continue
        if mode in ("gci", "gcii") and rng.randrange(2) == 0:
            # TASK-188: `some(r, Ci) SubClassOf D`, which the tableau absorbs as a role domain, and
            # what it needs around it: a subclass hierarchy and existentials with named fillers.
            g = rng.randrange(5)
            c = ":C%d" % rng.randrange(5)
            if g < 2:
                axioms.append("SubClassOf(ObjectSomeValuesFrom(%s %s) %s)" % (role(), c, cls(1)))
            elif g == 2:
                axioms.append("SubClassOf(ObjectSomeValuesFrom(%s %s) %s)" % (role(), c, ":C%d" % rng.randrange(5)))
            elif g == 3:
                axioms.append("SubClassOf(%s ObjectSomeValuesFrom(%s %s))" % (cls(1), role(), c))
            else:
                a, b = rng.sample(range(5), 2)
                axioms.append("SubClassOf(:C%d :C%d)" % (a, b))
            continue
        if card and shi and k == 12:  # a transitive role is not simple, so no number restriction
            k = 13
        if func and rng.randrange(5) == 0:
            k = 15 + rng.randrange(2)
        if k < 7:
            axioms.append("SubClassOf(%s %s)" % (negated(cls, 2), cls(2)))
        elif k < 9:
            axioms.append("EquivalentClasses(:C%d %s)" % (rng.randrange(5), negated(cls, 2)))
        elif k == 9:
            axioms.append("DisjointClasses(%s %s)" % negated(pair, 1))
        elif k == 10:
            axioms.append("SubObjectPropertyOf(%s %s)" % (role(), role()) if shi
                          else "SubObjectPropertyOf(:r0 :r1)")
        elif k == 12:
            axioms.append("TransitiveObjectProperty(:r%d)" % rng.randrange(2))
        elif k == 13:
            axioms.append("InverseObjectProperties(:r0 :r1)")
        elif k == 14:
            axioms.append("SymmetricObjectProperty(:r%d)" % rng.randrange(2))
        elif k in (15, 16):
            kind = "" if k == 15 else "Inverse"
            axioms.append("%sFunctionalObjectProperty(:r%d)" % (kind, rng.randrange(2)))
        else:
            kind = rng.choice(["Domain", "Range"])
            axioms.append("ObjectProperty%s(%s %s)" % (kind, role(), cls(1)))
    if data:
        for _ in range(rng.randrange(0, 4)):
            k = rng.randrange(8)
            if k == 0:
                axioms.append("DataPropertyRange(%s %s)" % (dprop(), drange(1)))
            elif k == 1:
                axioms.append("FunctionalDataProperty(%s)" % dprop())
            elif k == 2:
                axioms.append("DisjointDataProperties(:d0 :d1)")
            elif k == 3:
                axioms.append("SubDataPropertyOf(:d0 :d1)")
            elif k == 4:
                axioms.append("DataPropertyDomain(%s %s)" % (dprop(), cls(1)))
            elif k == 5:
                axioms.append("DataPropertyAssertion(%s %s %s)" % (dprop(), individual(), dliteral()))
            elif k == 6:
                axioms.append("NegativeDataPropertyAssertion(%s %s %s)" % (dprop(), individual(), dliteral()))
            else:
                axioms.append("ClassAssertion(%s %s)" % (cls(1), individual()))
    if nom:
        for _ in range(rng.randrange(0, 5)):
            k = rng.randrange(7)
            if k < 3:
                axioms.append("ClassAssertion(%s %s)" % (cls(1), assertee()))
            elif k < 5:
                axioms.append("ObjectPropertyAssertion(:r%d %s %s)" % (rng.randrange(2), assertee(), assertee()))
            elif k == 5:
                a, b = rng.sample([":i0", ":i1", ":i2"], 2)
                axioms.append("SameIndividual(%s %s)" % (a, b))
            else:
                a, b = rng.sample([":i0", ":i1", ":i2"], 2)
                axioms.append("DifferentIndividuals(%s %s)" % (a, b))
    if mode == "datakey":
        axioms += datakey_axioms()
    write(n, axioms)

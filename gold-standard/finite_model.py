#!/usr/bin/env python3
"""Small finite model finder, to settle by hand whether a class is satisfiable (TASK-307, TASK-312).

usage: finite_model.py FILE.ofn [MAXSIZE [CLASS...]]

For every class of the ontology (or each CLASS listed: `C4`, `:C4`, or `owl:Thing` for consistency
alone) looks for a model with that class non-empty, over domains of 1 to MAXSIZE (default 4)
elements, smallest first. A model found is checked again by direct evaluation of the semantics,
independently of the clause encoding, and printed. Exit status: 0 a model for every class asked,
1 some class without one, 2 input refused.

A model proves the class satisfiable. "no model up to size N" proves nothing about unsatisfiability:
a larger or only infinite model may exist. The solver is a plain DPLL, for repros of a few axioms.

Covered (the SROIQ constructs of `random_alc.py` modes `sroiq` and `chaindr`; also enough for ALC and SHI):
  axioms: SubClassOf, EquivalentClasses, DisjointClasses, SubObjectPropertyOf (also from
    ObjectPropertyChain), ObjectPropertyDomain, ObjectPropertyRange, InverseObjectProperties,
    DisjointObjectProperties, and the Reflexive, Irreflexive, Symmetric, Asymmetric and Transitive
    ObjectProperty axioms; Declaration of Class and ObjectProperty;
  classes: names, owl:Thing, owl:Nothing, ObjectIntersectionOf, ObjectUnionOf,
    ObjectComplementOf, ObjectSomeValuesFrom, ObjectAllValuesFrom, ObjectHasSelf;
  properties: names and ObjectInverseOf of a name;
  names: `:name` only, with Prefix lines and `#` comment lines on lines of their own.
Anything else (number restrictions, nominals, individuals, data, annotations, imports, full IRIs,
the top and bottom properties, other prefixes) is refused: an axiom left out would give a model of
another ontology. OWL 2 DL restrictions (simple roles, regular chains) are not checked.
"""
import itertools
import re
import sys

OWL = "http://www.w3.org/2002/07/owl#"

# Argument sorts: C class expression, R property expression, S sub-property (R or a chain).
# A trailing * lets the last sort repeat zero or more times.
AXIOMS = {
    "SubClassOf": "CC", "EquivalentClasses": "CCC*", "DisjointClasses": "CCC*",
    "SubObjectPropertyOf": "SR", "ObjectPropertyDomain": "RC", "ObjectPropertyRange": "RC",
    "InverseObjectProperties": "RR", "DisjointObjectProperties": "RRR*",
    "ReflexiveObjectProperty": "R", "IrreflexiveObjectProperty": "R", "SymmetricObjectProperty": "R",
    "AsymmetricObjectProperty": "R", "TransitiveObjectProperty": "R",
}
CLASS_EXPRESSIONS = {
    "ObjectIntersectionOf": "CCC*", "ObjectUnionOf": "CCC*", "ObjectComplementOf": "C",
    "ObjectSomeValuesFrom": "RC", "ObjectAllValuesFrom": "RC", "ObjectHasSelf": "R",
}


class Refused(Exception):
    pass


def read_term(toks, pos):
    """The term at toks[pos], a string or a tuple (head, *args), and the position after it."""
    if pos >= len(toks):
        raise Refused("unexpected end of file")
    t = toks[pos]
    pos += 1
    if t in "()":
        raise Refused("unexpected " + t)
    if pos < len(toks) and toks[pos] == "(":
        pos += 1
        args = []
        while pos >= len(toks) or toks[pos] != ")":
            arg, pos = read_term(toks, pos)
            args.append(arg)
        return (t, *args), pos + 1
    return t, pos


def parse(path):
    """The axioms of the ontology (declarations among them), as tuples."""
    body = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            prefix = re.fullmatch(r"Prefix\(\s*([^\s:=()]*):\s*=\s*<([^<>]*)>\s*\)", s)
            if prefix:
                name, iri = prefix.groups()
                if (name == "owl" and iri != OWL) or (name == "" and iri == OWL):
                    raise Refused("unsupported prefix: " + s)
            elif not s.startswith("#"):
                body.append(line)
    text = "".join(body)
    if '"' in text:
        raise Refused("literals and strings are not supported")
    token = r"<[^<>\s]*>|\(|\)|[^\s()<>]+"
    if re.sub(token, "", text).strip():
        raise Refused("cannot tokenise the file")
    toks = re.findall(token, text)
    onto, end = read_term(toks, 0)
    if end != len(toks) or not isinstance(onto, tuple) or onto[0] != "Ontology":
        raise Refused("expected exactly one Ontology(...)")
    args = list(onto[1:])
    for _ in range(2):  # ontology and version IRI
        if args and isinstance(args[0], str) and args[0].startswith("<"):
            del args[0]
    return args


def show(a):
    return a if isinstance(a, str) else "%s(%s)" % (a[0], " ".join(show(x) for x in a[1:]))


def check_term(a, sort, classes, roles):
    """Refuses unless `a` is a supported term of the sort; collects the names it uses."""
    if isinstance(a, str):
        if sort == "C" and a in ("owl:Thing", "owl:Nothing"):
            return
        if not a.startswith(":"):
            raise Refused("unsupported name: " + a)
        (classes if sort == "C" else roles).add(a)
        return
    h = a[0]
    if sort == "C" and h in CLASS_EXPRESSIONS:
        check_args(a, CLASS_EXPRESSIONS[h], classes, roles)
    elif sort in "RS" and h == "ObjectInverseOf" and len(a) == 2 and isinstance(a[1], str):
        check_term(a[1], "R", classes, roles)
    elif sort == "S" and h == "ObjectPropertyChain":
        check_args(a, "RRR*", classes, roles)
    else:
        raise Refused("unsupported expression: " + show(a))


def check_args(a, sorts, classes, roles):
    args, variadic = a[1:], sorts.endswith("*")
    sorts = sorts.rstrip("*")
    if variadic:
        sorts, repeated = sorts[:-1], sorts[-1]
        sorts += repeated * max(len(args) - len(sorts), 0)
    if len(args) != len(sorts):
        raise Refused("wrong number of arguments: " + show(a))
    for x, sort in zip(args, sorts):
        check_term(x, sort, classes, roles)


def load(path):
    """(axioms, class names, property names), refusing whatever is not covered."""
    axioms, classes, roles = [], set(), set()
    for a in parse(path):
        if not isinstance(a, tuple):
            raise Refused("unsupported content: " + a)
        if a[0] == "Declaration":
            d = a[1] if len(a) == 2 else None
            if not (isinstance(d, tuple) and len(d) == 2 and d[0] in ("Class", "ObjectProperty")):
                raise Refused("unsupported declaration: " + show(a))
            check_term(d[1], "C" if d[0] == "Class" else "R", classes, roles)
        elif a[0] in AXIOMS:
            check_args(a, AXIOMS[a[0]], classes, roles)
            axioms.append(a)
        else:
            raise Refused("unsupported axiom: " + show(a))
    return axioms, sorted(classes), sorted(roles)


# Direct semantics: the checker, independent of the clause encoding.
def ext(c, n, C, R):
    dom = set(range(n))
    if isinstance(c, str):
        return dom if c == "owl:Thing" else set() if c == "owl:Nothing" else C[c]
    h = c[0]
    if h == "ObjectIntersectionOf":
        return set.intersection(*[ext(x, n, C, R) for x in c[1:]])
    if h == "ObjectUnionOf":
        return set().union(*[ext(x, n, C, R) for x in c[1:]])
    if h == "ObjectComplementOf":
        return dom - ext(c[1], n, C, R)
    r = rel(c[1], R)
    if h == "ObjectHasSelf":
        return {x for x in dom if (x, x) in r}
    if h not in ("ObjectSomeValuesFrom", "ObjectAllValuesFrom"):
        raise ValueError(h)
    f = ext(c[2], n, C, R)
    if h == "ObjectSomeValuesFrom":
        return {x for x in dom if any((x, y) in r and y in f for y in dom)}
    return {x for x in dom if all((x, y) not in r or y in f for y in dom)}


def rel(r, R):
    if isinstance(r, str):
        return R[r]
    assert r[0] == "ObjectInverseOf", r
    return {(y, x) for x, y in rel(r[1], R)}


def compose(rs, R):
    out = rel(rs[0], R)
    for s in rs[1:]:
        out = {(x, z) for x, y in out for y2, z in rel(s, R) if y == y2}
    return out


def holds(a, n, C, R):
    dom = set(range(n))
    h = a[0]
    e = lambda c: ext(c, n, C, R)
    if h == "SubClassOf":
        return e(a[1]) <= e(a[2])
    if h == "EquivalentClasses":
        return all(e(x) == e(a[1]) for x in a[2:])
    if h == "DisjointClasses":
        return all(not (e(x) & e(y)) for x, y in itertools.combinations(a[1:], 2))
    if h == "SubObjectPropertyOf":
        sub = a[1]
        chain = sub[1:] if isinstance(sub, tuple) and sub[0] == "ObjectPropertyChain" else [sub]
        return compose(chain, R) <= rel(a[2], R)
    r = rel(a[1], R)
    if h == "ObjectPropertyDomain":
        return {x for x, _ in r} <= e(a[2])
    if h == "ObjectPropertyRange":
        return {y for _, y in r} <= e(a[2])
    if h == "ReflexiveObjectProperty":
        return all((x, x) in r for x in dom)
    if h == "IrreflexiveObjectProperty":
        return all((x, x) not in r for x in dom)
    if h == "SymmetricObjectProperty":
        return all((y, x) in r for x, y in r)
    if h == "AsymmetricObjectProperty":
        return all((y, x) not in r for x, y in r)
    if h == "TransitiveObjectProperty":
        return compose([a[1], a[1]], R) <= r
    if h == "InverseObjectProperties":
        return r == {(y, x) for x, y in rel(a[2], R)}
    if h == "DisjointObjectProperties":
        return all(not (rel(x, R) & rel(y, R)) for x, y in itertools.combinations(a[1:], 2))
    raise ValueError(h)


# Clause encoding and DPLL.
def solve(axioms, classes, roles, n, want):
    ids, clauses = {}, []

    def var(key):
        if key not in ids:
            ids[key] = len(ids) + 1
        return ids[key]

    true = var("true")
    clauses.append([true])

    def redge(r, x, y):
        if isinstance(r, str):
            return var((r, x, y))
        return redge(r[1], y, x)

    def conj(ls):
        v = var(("aux", len(ids)))
        for l in ls:
            clauses.append([-v, l])
        clauses.append([v] + [-l for l in ls])
        return v

    def disj(ls):
        return -conj([-l for l in ls])

    memo = {}

    def lit(c, x):
        if (c, x) not in memo:
            if isinstance(c, str):
                l = true if c == "owl:Thing" else -true if c == "owl:Nothing" else var((c, x))
            elif c[0] == "ObjectIntersectionOf":
                l = conj([lit(d, x) for d in c[1:]])
            elif c[0] == "ObjectUnionOf":
                l = disj([lit(d, x) for d in c[1:]])
            elif c[0] == "ObjectComplementOf":
                l = -lit(c[1], x)
            elif c[0] == "ObjectHasSelf":
                l = redge(c[1], x, x)
            elif c[0] == "ObjectSomeValuesFrom":
                l = disj([conj([redge(c[1], x, y), lit(c[2], y)]) for y in range(n)])
            else:
                l = conj([disj([-redge(c[1], x, y), lit(c[2], y)]) for y in range(n)])
            memo[(c, x)] = l
        return memo[(c, x)]

    D = range(n)
    for a in axioms:
        h = a[0]
        if h == "SubClassOf":
            clauses += [[-lit(a[1], x), lit(a[2], x)] for x in D]
        elif h == "EquivalentClasses":
            for c in a[2:]:
                for x in D:
                    clauses += [[-lit(a[1], x), lit(c, x)], [lit(a[1], x), -lit(c, x)]]
        elif h == "DisjointClasses":
            clauses += [[-lit(c, x), -lit(d, x)] for c, d in itertools.combinations(a[1:], 2) for x in D]
        elif h == "SubObjectPropertyOf":
            sub = a[1]
            chain = sub[1:] if isinstance(sub, tuple) and sub[0] == "ObjectPropertyChain" else [sub]
            for xs in itertools.product(D, repeat=len(chain) + 1):
                clauses.append([-redge(s, xs[i], xs[i + 1]) for i, s in enumerate(chain)] + [redge(a[2], xs[0], xs[-1])])
        else:
            for x in D:
                if h == "ReflexiveObjectProperty":
                    clauses.append([redge(a[1], x, x)])
                if h == "IrreflexiveObjectProperty":
                    clauses.append([-redge(a[1], x, x)])
                for y in D:
                    if h == "ObjectPropertyDomain":
                        clauses.append([-redge(a[1], x, y), lit(a[2], x)])
                    elif h == "ObjectPropertyRange":
                        clauses.append([-redge(a[1], x, y), lit(a[2], y)])
                    elif h == "SymmetricObjectProperty":
                        clauses.append([-redge(a[1], x, y), redge(a[1], y, x)])
                    elif h == "AsymmetricObjectProperty":
                        clauses.append([-redge(a[1], x, y), -redge(a[1], y, x)])
                    elif h == "DisjointObjectProperties":
                        clauses += [[-redge(r, x, y), -redge(s, x, y)] for r, s in itertools.combinations(a[1:], 2)]
                    elif h == "InverseObjectProperties":
                        clauses += [[-redge(a[1], x, y), redge(a[2], y, x)], [redge(a[1], x, y), -redge(a[2], y, x)]]
                    elif h == "TransitiveObjectProperty":
                        clauses += [[-redge(a[1], x, y), -redge(a[1], y, z), redge(a[1], x, z)] for z in D]
    clauses.append([lit(want, 0)])

    def assign(cls, l):
        out = []
        for c in cls:
            if l in c:
                continue
            if -l in c:
                c = [m for m in c if m != -l]
                if not c:
                    return None
            out.append(c)
        return out

    def dpll(cls, model):
        while True:
            unit = next((c[0] for c in cls if len(c) == 1), None)
            if unit is None:
                break
            model.add(unit)
            cls = assign(cls, unit)
            if cls is None:
                return None
        if not cls:
            return model
        branch = min(cls, key=len)[0]
        for l in (-abs(branch), abs(branch)):
            rest = assign(cls, l)
            if rest is not None:
                m = dpll(rest, model | {l})
                if m is not None:
                    return m
        return None

    m = dpll(clauses, set())
    if m is None:
        return None
    C = {c: {x for x in D if ids.get((c, x)) in m} for c in classes}
    R = {r: {(x, y) for x in D for y in D if ids.get((r, x, y)) in m} for r in roles}
    return C, R


def main(argv):
    if len(argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    try:
        axioms, classes, roles = load(argv[1])
        maxsize = int(argv[2]) if len(argv) > 2 else 4
        if maxsize < 1:
            raise Refused("MAXSIZE must be at least 1")
        wants = [w if w.startswith(":") or w == "owl:Thing" else ":" + w for w in argv[3:]]
        for w in wants:
            if w != "owl:Thing" and w not in classes:
                raise Refused("no such class: " + w)
    except (Refused, OSError, ValueError, RecursionError) as e:
        print("refused:", e, file=sys.stderr)
        return 2
    sys.setrecursionlimit(100000)
    status = 0
    for want in wants or classes or ["owl:Thing"]:
        for n in range(1, maxsize + 1):
            found = solve(axioms, classes, roles, n, want)
            if found:
                C, R = found
                if not (all(holds(a, n, C, R) for a in axioms) and ext(want, n, C, R)):
                    raise RuntimeError("the checker rejects the model for " + want)
                print(want, "size", n, "classes", {k[1:]: sorted(v) for k, v in C.items() if v},
                      "roles", {k[1:]: sorted(v) for k, v in R.items() if v})
                break
        else:
            print(want, "no model up to size", maxsize)
            status = 1
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv))

use super::*;
use crate::options::{Control, Interruption, Options, Watch};
use crate::terms::Facet;
use std::time::Duration;

struct Fixture {
    r: DatatypeReasoner,
    string: DataExpr,
    plain: DataExpr,
    boolean: DataExpr,
}

fn fixture() -> Fixture {
    let r = DatatypeReasoner::new();
    let named = |iri| DataExpr::Named(r.lookup(iri).unwrap());
    Fixture {
        string: named(XSD_STRING),
        plain: named(RDF_PLAIN_LITERAL),
        boolean: named(XSD_BOOLEAN),
        r,
    }
}

fn not(e: &DataExpr) -> DataExpr {
    DataExpr::Not(Box::new(e.clone()))
}

fn lit(r: &DatatypeReasoner, lexical: &str, iri: &str) -> Literal {
    Literal {
        lexical: lexical.into(),
        lang: "".into(),
        datatype: r.lookup(iri).unwrap(),
    }
}

fn one_of(r: &DatatypeReasoner, lexical: &str, iri: &str) -> DataExpr {
    DataExpr::Value(lit(r, lexical, iri))
}

fn sat(f: &Fixture, ranges: &[DataExpr]) -> bool {
    f.r.is_satisfiable(ranges).unwrap()
}

#[test]
fn trivial_ranges() {
    let f = fixture();
    assert!(sat(&f, &[]));
    assert!(sat(&f, &[DataExpr::Top]));
    assert!(!sat(&f, &[DataExpr::Bottom]));
    assert!(!sat(&f, &[not(&DataExpr::Top)]));
    assert!(sat(&f, &[f.string.clone(), DataExpr::Top]));
    assert!(!sat(&f, &[f.string.clone(), DataExpr::Bottom]));
}

#[test]
fn named_datatypes() {
    let f = fixture();
    assert!(sat(&f, std::slice::from_ref(&f.string)));
    assert!(sat(&f, std::slice::from_ref(&f.boolean)));
    assert!(sat(&f, &[f.string.clone(), f.plain.clone()]));
    // Different primitive datatypes are disjoint.
    assert!(!sat(&f, &[f.string.clone(), f.boolean.clone()]));
    assert!(!sat(&f, &[f.plain.clone(), f.boolean.clone()]));
}

#[test]
fn complements() {
    let f = fixture();
    assert!(!sat(&f, &[f.boolean.clone(), not(&f.boolean)]));
    assert!(!sat(&f, &[f.string.clone(), not(&f.string)]));
    // Everything outside a datatype is satisfiable, as the domain is infinite.
    assert!(sat(&f, &[not(&f.boolean)]));
    assert!(sat(&f, &[not(&f.boolean), not(&f.string)]));
    assert!(sat(&f, &[f.string.clone(), not(&f.boolean)]));
    // Plain literals with a language tag are not strings, and every string is a plain literal.
    assert!(sat(&f, &[f.plain.clone(), not(&f.string)]));
    assert!(!sat(&f, &[f.string.clone(), not(&f.plain)]));
    // Pellet answers satisfiable for `boolean and not(boolean)` from the datatype reasoner
    // because `RestrictedBooleanDatatype.intersect` ignores `negated`; this is the exact answer.
    assert!(!sat(
        &f,
        &[DataExpr::And(vec![f.boolean.clone(), not(&f.boolean)])]
    ));
}

#[test]
fn enumerations() {
    let f = fixture();
    let r = &f.r;
    let t = one_of(r, "true", XSD_BOOLEAN);
    let fl = one_of(r, "false", XSD_BOOLEAN);
    let a = one_of(r, "a", XSD_STRING);
    assert!(sat(&f, &[t.clone(), f.boolean.clone()]));
    assert!(!sat(&f, &[t.clone(), not(&f.boolean)]));
    assert!(!sat(&f, &[t.clone(), f.string.clone()]));
    assert!(!sat(&f, &[t.clone(), fl.clone()]));
    assert!(!sat(&f, &[t.clone(), not(&t)]));
    assert!(sat(&f, &[t.clone(), not(&fl)]));
    assert!(sat(&f, &[a.clone(), f.string.clone(), f.plain.clone()]));
    assert!(!sat(&f, &[a.clone(), f.boolean.clone()]));
    // "1" is a boolean lexical form of true.
    assert!(!sat(&f, &[one_of(r, "1", XSD_BOOLEAN), fl.clone()]));
    assert!(sat(&f, &[one_of(r, "1", XSD_BOOLEAN), t.clone()]));
    // Exclusions from a finite range: boolean without true and without false is empty.
    assert!(sat(&f, &[f.boolean.clone(), not(&t)]));
    assert!(!sat(&f, &[f.boolean.clone(), not(&t), not(&fl)]));
    // A string range stays satisfiable with any number of strings taken out.
    assert!(sat(&f, &[f.string.clone(), not(&a)]));
}

#[test]
fn unions_and_distribution() {
    let f = fixture();
    let t = one_of(&f.r, "true", XSD_BOOLEAN);
    let a = one_of(&f.r, "a", XSD_STRING);
    // (boolean or string) and not boolean
    let either = DataExpr::Or(vec![f.boolean.clone(), f.string.clone()]);
    assert!(sat(&f, &[either.clone(), not(&f.boolean)]));
    assert!(!sat(&f, &[either.clone(), not(&f.boolean), not(&f.string)]));
    // not (a and b) is not a or not b.
    let both = DataExpr::And(vec![f.boolean.clone(), f.string.clone()]);
    assert!(sat(&f, &[not(&both)]));
    assert!(!sat(&f, &[not(&both), f.boolean.clone(), f.string.clone()]));
    assert!(!sat(
        &f,
        &[DataExpr::Or(vec![t.clone(), a.clone()]), not(&t), not(&a)]
    ));
    assert!(sat(
        &f,
        &[DataExpr::Or(vec![t.clone(), a.clone()]), not(&t)]
    ));
}

#[test]
fn value_checks() {
    let f = fixture();
    let t = Value::Bool(true);
    assert!(f
        .r
        .is_satisfiable_with(std::slice::from_ref(&f.boolean), &t)
        .unwrap());
    assert!(!f
        .r
        .is_satisfiable_with(std::slice::from_ref(&f.string), &t)
        .unwrap());
    assert!(f.r.is_satisfiable_with(&[not(&f.string)], &t).unwrap());
    assert!(f
        .r
        .is_satisfiable_with(&[f.string.clone(), f.plain.clone()], &Value::string("x"))
        .unwrap());
    // A language-tagged text is not an xsd:string.
    let tagged = Value::Text {
        lexical: "x".into(),
        lang: "en".into(),
    };
    assert!(!f
        .r
        .is_satisfiable_with(std::slice::from_ref(&f.string), &tagged)
        .unwrap());
    assert!(f
        .r
        .is_satisfiable_with(std::slice::from_ref(&f.plain), &tagged)
        .unwrap());
}

#[test]
fn literals() {
    let f = fixture();
    let r = &f.r;
    assert_eq!(
        r.value(&lit(r, " true ", XSD_BOOLEAN)),
        Ok(Value::Bool(true))
    );
    assert_eq!(r.value(&lit(r, "0", XSD_BOOLEAN)), Ok(Value::Bool(false)));
    assert!(matches!(
        r.value(&lit(r, "maybe", XSD_BOOLEAN)),
        Err(DatatypeError::InvalidLiteral { .. })
    ));
    assert_eq!(r.is_valid_literal(&lit(r, "maybe", XSD_BOOLEAN)), Ok(false));
    assert_eq!(r.is_valid_literal(&lit(r, "x", XSD_STRING)), Ok(true));
    // An xsd:string value equals the plain literal of the same text.
    assert_eq!(
        r.value(&lit(r, "x", XSD_STRING)),
        r.value(&lit(r, "x", RDF_PLAIN_LITERAL))
    );
    // A facet on a boolean is invalid, and a length that is not a number invalid.
    let facet = Facet {
        iri: "http://www.w3.org/2001/XMLSchema#minLength".into(),
        value: lit(r, "1", XSD_STRING),
    };
    let on_bool = DataExpr::Restricted(r.lookup(XSD_BOOLEAN).unwrap(), vec![facet.clone()]);
    assert!(matches!(
        r.is_satisfiable(&[on_bool]),
        Err(DatatypeError::InvalidFacet { .. })
    ));
    let on_text = DataExpr::Restricted(r.lookup(XSD_STRING).unwrap(), vec![facet]);
    assert!(matches!(
        r.is_satisfiable(&[on_text]),
        Err(DatatypeError::InvalidFacet { .. })
    ));
    // A pattern on text is understood (Pellet throws), a bad one is an invalid facet.
    let pattern = |p: &str| Facet {
        iri: "http://www.w3.org/2001/XMLSchema#pattern".into(),
        value: lit(r, p, XSD_STRING),
    };
    let on_text = |p: &str| DataExpr::Restricted(r.lookup(XSD_STRING).unwrap(), vec![pattern(p)]);
    assert_eq!(r.is_satisfiable(&[on_text("a*")]), Ok(true));
    assert!(matches!(
        r.is_satisfiable(&[on_text("(a")]),
        Err(DatatypeError::InvalidFacet { .. })
    ));
}

#[test]
fn undefined_datatypes() {
    let mut r = DatatypeReasoner::new();
    let (d, e) = (r.declare("urn:d"), r.declare("urn:e"));
    assert_eq!(r.declare("urn:d"), d);
    assert!(!r.is_defined(d));
    let lit = |l: &str, dt| {
        DataExpr::Value(Literal {
            lexical: l.into(),
            lang: "".into(),
            datatype: dt,
        })
    };
    let (nd, ne) = (DataExpr::Named(d), DataExpr::Named(e));
    let sat = |r: &DatatypeReasoner, v: &[DataExpr]| r.is_satisfiable(v).unwrap();
    // Infinite sets of their own literals by default.
    assert!(sat(&r, std::slice::from_ref(&nd)));
    assert!(sat(&r, &[nd.clone(), lit("x", d)]));
    assert!(!sat(&r, &[nd.clone(), lit("x", e)]));
    assert!(!sat(&r, &[nd.clone(), ne.clone()]));
    assert!(!sat(&r, &[nd.clone(), not(&nd)]));
    assert!(sat(&r, &[nd.clone(), not(&lit("x", d))]));
    assert!(!sat(&r, &[lit("x", d), not(&lit("x", d))]));
    // As an empty value space.
    let mut r2 = DatatypeReasoner::new().with_undefined_handling(UndefinedDatatypeHandling::Empty);
    let d2 = r2.declare("urn:d");
    assert!(!r2.is_satisfiable(&[DataExpr::Named(d2)]).unwrap());
    // As an error.
    let mut r3 =
        DatatypeReasoner::new().with_undefined_handling(UndefinedDatatypeHandling::Exception);
    let d3 = r3.declare("urn:d");
    assert_eq!(
        r3.is_satisfiable(&[DataExpr::Named(d3)]),
        Err(DatatypeError::UnrecognizedDatatype(d3))
    );
}

#[test]
fn defined_datatypes() {
    let mut r = DatatypeReasoner::new();
    let (string, boolean) = (
        r.lookup(XSD_STRING).unwrap(),
        r.lookup(XSD_BOOLEAN).unwrap(),
    );
    let t = DataExpr::Value(Literal {
        lexical: "true".into(),
        lang: "".into(),
        datatype: boolean,
    });
    let (d, e) = (r.declare("urn:d"), r.declare("urn:e"));
    assert!(r.define(d, DataExpr::Or(vec![t.clone(), DataExpr::Named(string)])));
    assert!(!r.define(d, DataExpr::Top), "already defined");
    assert!(
        !r.define(boolean, DataExpr::Top),
        "core datatypes cannot be redefined"
    );
    assert!(r.is_defined(d));
    assert!(r.define(e, DataExpr::Named(d)));
    let nd = DataExpr::Named(d);
    let ne = DataExpr::Named(e);
    let sat = |v: &[DataExpr]| r.is_satisfiable(v).unwrap();
    assert!(sat(std::slice::from_ref(&nd)));
    assert!(sat(&[ne.clone(), DataExpr::Named(boolean)]));
    assert!(!sat(&[ne.clone(), not(&t), not(&DataExpr::Named(string))]));
    assert!(sat(&[nd.clone(), not(&t)]));
    assert!(!sat(&[nd.clone(), not(&nd)]));
}

#[test]
fn cyclic_definitions_are_errors() {
    let mut r = DatatypeReasoner::new();
    let (a, b) = (r.declare("urn:a"), r.declare("urn:b"));
    r.define(a, DataExpr::Or(vec![DataExpr::Named(b), DataExpr::Top]));
    r.define(b, DataExpr::Named(a));
    assert!(matches!(
        r.is_satisfiable(&[DataExpr::Named(a)]),
        Err(DatatypeError::CyclicDefinition(_))
    ));
}

#[test]
fn constants_and_inequalities() {
    let f = fixture();
    let b = || DataNode {
        value: None,
        types: vec![f.boolean.clone()],
    };
    let s = || DataNode {
        value: None,
        types: vec![f.string.clone()],
    };
    let c = |v| DataNode {
        value: Some(Value::Bool(v)),
        types: vec![f.boolean.clone()],
    };
    let nodes =
        |ns: &[DataNode], neq: &[(usize, usize)]| f.r.is_satisfiable_nodes(ns, neq).unwrap();
    // Two booleans can differ, three cannot.
    assert!(nodes(&[b(), b()], &[(0, 1)]));
    assert!(!nodes(&[b(), b(), b()], &[(0, 1), (1, 2), (0, 2)]));
    assert!(nodes(&[b(), b(), b()], &[(0, 1), (1, 2)]));
    // A variable differing from both boolean constants has nowhere to go.
    assert!(nodes(&[b(), c(true)], &[(0, 1)]));
    assert!(!nodes(&[b(), c(true), c(false)], &[(0, 1), (0, 2)]));
    // Constants.
    assert!(!nodes(&[c(true), c(true)], &[(0, 1)]));
    assert!(nodes(&[c(true), c(false)], &[(0, 1)]));
    assert!(!nodes(&[c(true), c(true)], &[(0, 0)]));
    // A constant outside its range.
    let wrong = DataNode {
        value: Some(Value::Bool(true)),
        types: vec![f.string.clone()],
    };
    assert!(!nodes(&[wrong], &[]));
    // Strings never run out.
    assert!(nodes(
        &[s(), s(), s(), s()],
        &[(0, 1), (1, 2), (2, 3), (0, 3), (0, 2), (1, 3)]
    ));
    // A constant boolean and two variables: one variable takes the other value, the second
    // has none left.
    assert!(!nodes(&[b(), b(), c(true)], &[(0, 1), (0, 2), (1, 2)]));
    assert!(nodes(&[b(), b(), c(true)], &[(0, 1), (0, 2)]));
}

#[test]
fn counting_and_listing_values() {
    let f = fixture();
    let boolean = [f.boolean.clone()];
    assert!(f.r.contains_at_least(2, &boolean).unwrap());
    assert!(!f.r.contains_at_least(3, &boolean).unwrap());
    let one = [f.boolean.clone(), not(&one_of(&f.r, "true", XSD_BOOLEAN))];
    assert!(f.r.contains_at_least(1, &one).unwrap());
    assert!(!f.r.contains_at_least(2, &one).unwrap());
    assert!(f
        .r
        .contains_at_least(1_000_000, std::slice::from_ref(&f.string))
        .unwrap());
    let vals: Vec<_> = f.r.values(&boolean).unwrap().collect();
    assert_eq!(vals.len(), 2);
    let vals: Vec<_> = f.r.values(&one).unwrap().collect();
    assert_eq!(vals, vec![Value::Bool(false)]);
    assert!(f.r.values(std::slice::from_ref(&f.string)).is_err());
    // A union of finite ranges.
    let t = one_of(&f.r, "true", XSD_BOOLEAN);
    let a = one_of(&f.r, "a", XSD_STRING);
    let either = [DataExpr::Or(vec![t, a])];
    assert!(f.r.contains_at_least(2, &either).unwrap());
    assert!(!f.r.contains_at_least(3, &either).unwrap());
    assert_eq!(f.r.values(&either).unwrap().count(), 2);
}

// ---- numbers ----

const XSD: &str = "http://www.w3.org/2001/XMLSchema#";

fn num(f: &Fixture, local: &str) -> DataExpr {
    DataExpr::Named(f.r.lookup(&format!("{XSD}{local}")).unwrap())
}

fn between(f: &Fixture, base: &str, facets: &[(&str, &str)]) -> DataExpr {
    let Some(DataExpr::Named(id)) = Some(num(f, base)) else {
        unreachable!()
    };
    DataExpr::Restricted(
        id,
        facets
            .iter()
            .map(|(name, v)| Facet {
                iri: format!("{XSD}{name}").into(),
                value: lit(&f.r, v, &format!("{XSD}decimal")),
            })
            .collect(),
    )
}

#[test]
fn numeric_datatypes_nest_and_share_a_primitive() {
    let f = fixture();
    let (int, dec) = (num(&f, "integer"), num(&f, "decimal"));
    let real = DataExpr::Named(f.r.lookup(crate::datatypes::real::OWL_REAL).unwrap());
    let rat = DataExpr::Named(f.r.lookup(crate::datatypes::real::OWL_RATIONAL).unwrap());
    assert!(sat(&f, &[int.clone(), dec.clone()]));
    assert!(
        !sat(&f, &[int.clone(), not(&dec)]),
        "every integer is a decimal"
    );
    assert!(sat(&f, &[dec.clone(), not(&int)]));
    assert!(sat(&f, &[real.clone(), dec.clone()]), "Pellet says no");
    assert!(!sat(&f, &[dec.clone(), not(&real)]));
    assert!(sat(&f, &[rat.clone(), not(&dec)]), "1/3");
    assert!(!sat(&f, &[rat.clone(), not(&real)]));
    // Numbers are not strings or booleans.
    assert!(!sat(&f, &[int.clone(), f.string.clone()]));
    assert!(!sat(&f, &[dec.clone(), f.boolean.clone()]));
    // The derived integer types.
    let (byte, short) = (num(&f, "byte"), num(&f, "short"));
    assert!(!sat(&f, &[byte.clone(), not(&short)]));
    assert!(sat(&f, &[short.clone(), not(&byte)]));
    assert!(!sat(
        &f,
        &[num(&f, "positiveInteger"), num(&f, "nonPositiveInteger")]
    ));
    assert!(
        sat(
            &f,
            &[num(&f, "nonNegativeInteger"), num(&f, "nonPositiveInteger")]
        ),
        "0"
    );
    assert!(!sat(
        &f,
        &[num(&f, "negativeInteger"), num(&f, "nonNegativeInteger")]
    ));
}

#[test]
fn numeric_facets_and_the_size_of_ranges() {
    let f = fixture();
    let r = &f.r;
    let int = |facets: &[(&str, &str)]| between(&f, "integer", facets);
    let dec = |facets: &[(&str, &str)]| between(&f, "decimal", facets);
    assert!(sat(
        &f,
        &[int(&[("minInclusive", "1"), ("maxInclusive", "1")])]
    ));
    assert!(!sat(
        &f,
        &[int(&[("minExclusive", "1"), ("maxExclusive", "2")])]
    ));
    assert!(sat(
        &f,
        &[dec(&[("minExclusive", "1"), ("maxExclusive", "2")])]
    ));
    assert!(sat(
        &f,
        &[int(&[("minExclusive", "1"), ("maxExclusive", "3")])]
    ));
    let range = [int(&[("minInclusive", "1"), ("maxInclusive", "3")])];
    assert!(r.contains_at_least(3, &range).unwrap());
    assert!(!r.contains_at_least(4, &range).unwrap());
    let values: Vec<Value> = r.values(&range).unwrap().collect();
    assert_eq!(values.len(), 3);
    // Disjoint ranges.
    assert!(!sat(
        &f,
        &[int(&[("maxInclusive", "3")]), int(&[("minInclusive", "4")]),]
    ));
    assert!(sat(
        &f,
        &[
            int(&[("maxInclusive", "3")]),
            not(&int(&[("minInclusive", "4")])),
        ]
    ));
    // Values: 1.0 is the integer 1.
    let one = one_of(r, "1.0", &format!("{XSD}decimal"));
    assert!(sat(&f, &[one.clone(), num(&f, "integer")]));
    assert!(!sat(&f, &[one, not(&num(&f, "integer"))]));
    let half = one_of(r, "1/2", crate::datatypes::real::OWL_RATIONAL);
    assert!(!sat(&f, &[half.clone(), num(&f, "integer")]));
    assert!(sat(&f, &[half, num(&f, "decimal")]));
}

#[test]
fn numeric_variables_and_inequalities() {
    let f = fixture();
    let var = |facets: &[(&str, &str)]| DataNode {
        value: None,
        types: vec![between(&f, "integer", facets)],
    };
    let nodes =
        |ns: &[DataNode], neq: &[(usize, usize)]| f.r.is_satisfiable_nodes(ns, neq).unwrap();
    let small = || var(&[("minInclusive", "1"), ("maxInclusive", "2")]);
    // Two values for two nodes, not for three.
    assert!(nodes(&[small(), small()], &[(0, 1)]));
    assert!(!nodes(
        &[small(), small(), small()],
        &[(0, 1), (1, 2), (0, 2)]
    ));
    let c = |v: &str| DataNode {
        value: Some(f.r.value(&lit(&f.r, v, &format!("{XSD}integer"))).unwrap()),
        types: vec![num(&f, "integer")],
    };
    assert!(!nodes(&[small(), c("1"), c("2")], &[(0, 1), (0, 2)]));
    assert!(nodes(&[small(), c("1"), c("3")], &[(0, 1), (0, 2)]));
    // A constant is in its types.
    assert!(!nodes(
        &[DataNode {
            value: c("5").value,
            types: small().types
        }],
        &[]
    ));
    // Unbounded ranges never run out.
    let any = || var(&[]);
    assert!(nodes(&[any(), any(), any()], &[(0, 1), (1, 2), (0, 2)]));
}

/// All pairs of `0..n`.
fn clique(n: usize) -> Vec<(usize, usize)> {
    (0..n)
        .flat_map(|a| (a + 1..n).map(move |b| (a, b)))
        .collect()
}

#[test]
fn pigeonhole_is_counted_not_enumerated() {
    // Integers 1..52: 52 variables can differ, 53 cannot (TASK-224). A search that does not
    // end fails the test instead of hanging it.
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let f = fixture();
        let range = between(
            &f,
            "integer",
            &[("minInclusive", "1"), ("maxInclusive", "52")],
        );
        let node = || DataNode {
            value: None,
            types: vec![range.clone()],
        };
        let sat = |n: usize, neqs: &[(usize, usize)]| {
            let nodes: Vec<DataNode> = (0..n).map(|_| node()).collect();
            f.r.is_satisfiable_nodes(&nodes, neqs).unwrap()
        };
        let mut answers = vec![sat(52, &clique(52)), sat(53, &clique(53))];
        // Not a clique: a path of 100 variables needs only two values, but 53 of them also
        // pairwise differ.
        let path: Vec<_> = (0..99).map(|i| (i, i + 1)).collect();
        answers.push(sat(100, &path));
        let mut mixed = clique(53);
        mixed.extend((53..80).map(|i| (i, i - 1)));
        answers.push(sat(80, &mixed));
        let _ = tx.send(answers);
    });
    let answers = rx
        .recv_timeout(std::time::Duration::from_secs(20))
        .expect("pigeonhole search did not end");
    assert_eq!(answers, [true, false, true, false]);
}

#[test]
fn constants_take_values_from_the_group() {
    let f = fixture();
    let range = between(
        &f,
        "integer",
        &[("minInclusive", "1"), ("maxInclusive", "3")],
    );
    let int = |n: i32| {
        let v =
            f.r.value(&lit(&f.r, &n.to_string(), &format!("{XSD}integer")))
                .unwrap();
        DataNode {
            value: Some(v),
            types: vec![range.clone()],
        }
    };
    let var = || DataNode {
        value: None,
        types: vec![range.clone()],
    };
    // Three variables and the constant 1: only two values are left for three.
    let nodes = [var(), var(), var(), int(1)];
    let mut neqs = clique(3);
    neqs.extend([(0, 3), (1, 3), (2, 3)]);
    assert!(!f.r.is_satisfiable_nodes(&nodes, &neqs).unwrap());
    // Two variables fit.
    let nodes = [var(), var(), int(1)];
    assert!(f
        .r
        .is_satisfiable_nodes(&nodes, &[(0, 1), (0, 2), (1, 2)])
        .unwrap());
}

/// The edges of the Mycielskian of a graph on `n` vertices: still no triangle, and one more
/// colour needed.
fn mycielskian(n: usize, edges: &[(usize, usize)]) -> (usize, Vec<(usize, usize)>) {
    let mut next = edges.to_vec();
    for &(a, b) in edges {
        next.extend([(a, n + b), (b, n + a)]);
    }
    next.extend((0..n).map(|v| (n + v, 2 * n)));
    (2 * n + 1, next)
}

#[test]
fn a_stopped_run_gets_no_answer() {
    let f = fixture();
    let range = between(
        &f,
        "integer",
        &[("minInclusive", "1"), ("maxInclusive", "5")],
    );
    let nodes = |n: usize| {
        vec![
            DataNode {
                value: None,
                types: vec![range.clone()],
            };
            n
        ]
    };
    let stopped = |n: usize, neqs: &[(usize, usize)], timeout: u64| {
        let control = Control::new(Options {
            timeout: Some(Duration::from_millis(timeout)),
            ..Options::default()
        });
        let mut watch = Watch::new(Some(&control));
        let ne = Inequalities::from_pairs(n, neqs, &mut watch)?;
        f.r.is_satisfiable_nodes_watched(&nodes(n), ne, &mut watch)
    };
    let timed_out = Err(DatatypeError::Interrupted(Interruption::TimedOut));
    // Neither a satisfiable nor an unsatisfiable set is answered once the time is up.
    assert_eq!(stopped(5, &clique(5), 0), timed_out);
    assert_eq!(stopped(6, &clique(6), 0), timed_out);
    // Five values for a triangle-free graph that needs six: the search runs far longer.
    let (mut n, mut edges) = (2, vec![(0, 1)]);
    for _ in 0..4 {
        (n, edges) = mycielskian(n, &edges);
    }
    assert_eq!(stopped(n, &edges, 100), timed_out);
}

#[test]
fn blocks_of_inequalities_give_the_answers_of_their_pairs() {
    let f = fixture();
    let nodes = |n: usize, values: u32| {
        let range = between(
            &f,
            "integer",
            &[("minInclusive", "1"), ("maxInclusive", &values.to_string())],
        );
        vec![
            DataNode {
                value: None,
                types: vec![range],
            };
            n
        ]
    };
    let blocks = |n: usize| {
        // Two cliques of n/2 and every node of one different from every node of the other.
        let mut ne = Inequalities::new(n);
        ne.add_clique((0..n / 2).collect());
        ne.add_clique((n / 2..n).collect());
        ne.add_bipartite((0..n / 2).collect(), (n / 2..n).collect());
        ne
    };
    let answer = |n: usize, values: u32| {
        f.r.is_satisfiable_nodes_watched(&nodes(n, values), blocks(n), &mut Watch::default())
            .unwrap()
    };
    assert!(answer(2000, 2000));
    assert!(!answer(2000, 1999));
    // Without the bipartite block the two cliques may share their values.
    let mut apart = Inequalities::new(6);
    apart.add_clique(vec![0, 1, 2]);
    apart.add_clique(vec![3, 4, 5]);
    let sat = |ne: Inequalities| {
        f.r.is_satisfiable_nodes_watched(&nodes(6, 3), ne, &mut Watch::default())
            .unwrap()
    };
    assert!(sat(apart));
    assert!(!sat(blocks(6)));
    // A node on both sides of a bipartite block differs from itself.
    let mut itself = Inequalities::new(2);
    itself.add_bipartite(vec![0, 1], vec![1]);
    assert!(!sat(itself));
}

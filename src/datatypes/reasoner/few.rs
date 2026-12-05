//! The values of the small finite ranges that a set of data ranges can combine into, for the
//! rules of a `HasKey` over data properties: `[>= 0] and [<= 0]` or `xsd:boolean` leave an
//! individual so few values that it may share one with another without naming it.

use super::{DatatypeReasoner, XSD_BOOLEAN, XSD_STRING};
use crate::datatypes::length::XSD;
use crate::datatypes::{DataExpr, Value};
use crate::terms::Literal;

/// A conjunction with more values than this is not listed. Kept small: the tableau shares
/// values out by trying, which grows exponentially with their number.
pub const MAX_RANGE_VALUES: usize = 4;
/// The same for a key over one data property and no object property, whose values the tableau
/// also matches to the individuals as a whole (`rules::DataKey`).
pub const MAX_MATCHED_RANGE_VALUES: usize = 8;
/// The most values listed in all.
const MAX_VALUES: usize = 64;
/// The most ranges and complements in one conjunction: a datatype, two bounds and one more.
const MAX_CONJUNCTS: usize = 4;
/// The most conjunctions looked at.
const MAX_CONJUNCTIONS: usize = 2_000;

impl DatatypeReasoner {
    /// A literal for each value of the conjunctions of `atoms` and their complements that have
    /// at most `max` values. Shorter conjunctions are tried first, and one is
    /// only extended while it has too many values to list, as the values of a longer one are
    /// among those of a shorter. The search is bounded, so some may be missed.
    pub fn few_values(&self, atoms: &[DataExpr], max: usize) -> Vec<Literal> {
        let mut values: Vec<Value> = Vec::new();
        let mut budget = MAX_CONJUNCTIONS;
        // The conjunctions to extend, each with the first atom it may be extended by.
        let mut open: Vec<(usize, Vec<DataExpr>)> = vec![(0, Vec::new())];
        'search: for _ in 0..MAX_CONJUNCTS {
            let mut longer = Vec::new();
            for (from, conjunction) in open {
                for (i, atom) in atoms.iter().enumerate().skip(from) {
                    let complement = DataExpr::Not(Box::new(atom.clone()));
                    for conjunct in [atom.clone(), complement] {
                        let Some(left) = budget.checked_sub(1) else {
                            break 'search;
                        };
                        budget = left;
                        let mut next = conjunction.clone();
                        next.push(conjunct);
                        let Ok(range) = self.conjunction_range(&next) else {
                            continue;
                        };
                        if range.contains_at_least(max + 1) {
                            longer.push((i + 1, next));
                        } else if range.is_enumerable() {
                            for value in range.values() {
                                if !values.contains(&value) {
                                    values.push(value);
                                    if values.len() == MAX_VALUES {
                                        break 'search;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            open = longer;
        }
        values
            .iter()
            .filter_map(|v| self.literal_of(v, atoms))
            .collect()
    }

    /// A literal with the value `value`: one written for it, or else a facet value of `atoms`
    /// (a non-integer number or a time is only listed when a facet names it).
    ///
    /// Dates and times with a time zone are not listed: a date at one instant is one value here
    /// even where XSD has one for each way of writing it with an offset, so a key could merge
    /// individuals that can differ.
    fn literal_of(&self, value: &Value, atoms: &[DataExpr]) -> Option<Literal> {
        if matches!(value, Value::Time(m) if m.is_zoned()) {
            return None;
        }
        let has_value = |l: &Literal| self.value(l).is_ok_and(|v| v == *value);
        let written = |datatype: &str, lexical: String| {
            Some(Literal {
                lexical: lexical.into(),
                lang: "".into(),
                datatype: self.lookup(datatype)?,
            })
        };
        let xsd = |local: &str| format!("{XSD}{local}");
        let float = |special: f64, shortest: String| {
            if special.is_nan() {
                "NaN".to_owned()
            } else if special.is_infinite() {
                if special > 0.0 { "INF" } else { "-INF" }.to_owned()
            } else {
                shortest
            }
        };
        let literal = match value {
            Value::Bool(b) => written(XSD_BOOLEAN, b.to_string()),
            Value::Real(n) if n.is_integer() => written(&xsd("integer"), n.to_string()),
            Value::Text { lexical, lang } if lang.is_empty() => {
                written(XSD_STRING, lexical.to_string())
            }
            Value::Float {
                double: false,
                bits,
            } => {
                let x = f32::from_bits(*bits as u32);
                written(&xsd("float"), float(x.into(), format!("{x:e}")))
            }
            Value::Float { double: true, bits } => {
                let x = f64::from_bits(*bits);
                written(&xsd("double"), float(x, format!("{x:e}")))
            }
            Value::Canonical { datatype, form } => Some(Literal {
                lexical: form.clone(),
                lang: "".into(),
                datatype: *datatype,
            }),
            _ => None,
        };
        literal.filter(has_value).or_else(|| {
            atoms
                .iter()
                .filter_map(|a| match a {
                    DataExpr::Restricted(_, facets) => Some(facets),
                    _ => None,
                })
                .flatten()
                .map(|f| &f.value)
                .find(|l| has_value(l))
                .cloned()
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::terms::Facet;

    fn named(r: &DatatypeReasoner, local: &str) -> DataExpr {
        DataExpr::Named(r.lookup(&format!("{XSD}{local}")).expect("a core datatype"))
    }

    fn bound(r: &DatatypeReasoner, base: &str, facet: &str, value: &str) -> DataExpr {
        let datatype = r.lookup(&format!("{XSD}{base}")).expect("a core datatype");
        let value = Literal {
            lexical: value.into(),
            lang: "".into(),
            datatype,
        };
        let facet = Facet {
            iri: format!("{XSD}{facet}").into(),
            value,
        };
        DataExpr::Restricted(datatype, vec![facet])
    }

    fn listed(r: &DatatypeReasoner, atoms: &[DataExpr]) -> Vec<String> {
        let mut found: Vec<String> = r
            .few_values(atoms, MAX_RANGE_VALUES)
            .iter()
            .map(|l| l.lexical.to_string())
            .collect();
        found.sort();
        found
    }

    #[test]
    fn finite_datatypes_and_pairs_of_bounds_are_listed() {
        let r = DatatypeReasoner::new();
        assert_eq!(listed(&r, &[named(&r, "boolean")]), ["false", "true"]);
        assert!(listed(&r, &[named(&r, "integer"), named(&r, "byte")]).is_empty());
        let bounds = [
            bound(&r, "integer", "minInclusive", "3"),
            bound(&r, "integer", "maxInclusive", "4"),
        ];
        assert_eq!(listed(&r, &bounds), ["3", "4"]);
        let derived = [
            named(&r, "nonNegativeInteger"),
            named(&r, "nonPositiveInteger"),
        ];
        assert_eq!(listed(&r, &derived), ["0"]);
    }

    #[test]
    fn points_of_continuous_and_float_ranges_are_listed() {
        let r = DatatypeReasoner::new();
        let decimal = [
            bound(&r, "decimal", "minInclusive", "0.5"),
            bound(&r, "decimal", "maxInclusive", "0.5"),
        ];
        assert_eq!(listed(&r, &decimal), ["0.5"]);
        let one = [
            bound(&r, "float", "minInclusive", "1"),
            bound(&r, "float", "maxInclusive", "1"),
        ];
        assert_eq!(listed(&r, &one), ["1e0"]);
    }

    #[test]
    fn both_float_zeros_are_listed() {
        let r = DatatypeReasoner::new();
        for datatype in ["float", "double"] {
            let zeros = [
                bound(&r, datatype, "minInclusive", "0"),
                bound(&r, datatype, "maxInclusive", "0"),
            ];
            assert_eq!(listed(&r, &zeros), ["-0e0", "0e0"], "{datatype}");
        }
    }

    #[test]
    fn a_time_is_listed_only_without_a_zone() {
        let r = DatatypeReasoner::new();
        let instant = |time| {
            [
                bound(&r, "dateTime", "minInclusive", time),
                bound(&r, "dateTime", "maxInclusive", time),
            ]
        };
        // A value for every offset.
        assert!(listed(&r, &instant("2000-01-01T00:00:00Z")).is_empty());
        let local = "2000-01-01T00:00:00";
        assert_eq!(listed(&r, &instant(local)), [local]);
    }

    #[test]
    fn large_ranges_are_not_listed() {
        let r = DatatypeReasoner::new();
        let wide = [
            bound(&r, "integer", "minInclusive", "0"),
            bound(&r, "integer", "maxInclusive", "1000000000000"),
        ];
        assert!(listed(&r, &wide).is_empty());
    }
}

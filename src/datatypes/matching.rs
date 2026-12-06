//! Giving each of some things a value of its own, from a finite set for each (pigeonholes).

use std::borrow::Borrow;
use std::collections::hash_map::Entry;
use std::collections::{BTreeSet, HashMap};

use crate::options::{Interruption, Watch};

/// A set of pairwise adjacent vertices of `0..n`, grown from the vertex of highest `degree`.
pub(crate) fn greedy_clique(
    n: usize,
    degree: impl Fn(usize) -> usize,
    adjacent: impl Fn(usize, usize) -> bool,
    watch: &mut Watch,
) -> Result<Vec<usize>, Interruption> {
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by_key(|&v| std::cmp::Reverse(degree(v)));
    let mut clique: Vec<usize> = Vec::new();
    'vertices: for v in order {
        for &c in &clique {
            watch.step()?;
            if !adjacent(v, c) {
                continue 'vertices;
            }
        }
        clique.push(v);
    }
    Ok(clique)
}

/// Whether each of `vertices` can be given its own value from its domain (Hall's condition,
/// by Kuhn's augmenting paths): `None` if so, else some of them with fewer values between them
/// than there are of them.
pub(crate) fn hall_violator<D: Borrow<BTreeSet<usize>>>(
    vertices: &[usize],
    domains: &[D],
    watch: &mut Watch,
) -> Result<Option<Vec<usize>>, Interruption> {
    fn augment<D: Borrow<BTreeSet<usize>>>(
        v: usize,
        domains: &[D],
        owner: &mut HashMap<usize, usize>,
        seen: &mut BTreeSet<usize>,
        watch: &mut Watch,
    ) -> Result<bool, Interruption> {
        // A free value first, which saves the walk down the owners of the others.
        for &value in domains[v].borrow() {
            watch.step()?;
            if let Entry::Vacant(free) = owner.entry(value) {
                free.insert(v);
                return Ok(true);
            }
        }
        for &value in domains[v].borrow() {
            watch.step()?;
            if !seen.insert(value) {
                continue;
            }
            let free = match owner.get(&value) {
                None => true,
                Some(&other) => augment(other, domains, owner, seen, watch)?,
            };
            if free {
                owner.insert(value, v);
                return Ok(true);
            }
        }
        Ok(false)
    }
    let mut owner = HashMap::new();
    for &v in vertices {
        let mut seen = BTreeSet::new();
        if !augment(v, domains, &mut owner, &mut seen, watch)? {
            // Every value seen is taken, by a vertex with no value but those seen.
            let owners = seen.iter().map(|value| owner[value]);
            return Ok(Some(std::iter::once(v).chain(owners).collect()));
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn domains(of: &[&[usize]]) -> Vec<BTreeSet<usize>> {
        of.iter().map(|d| d.iter().copied().collect()).collect()
    }

    #[test]
    fn a_violator_has_fewer_values_than_vertices() {
        let d = domains(&[&[5, 6, 7], &[0, 1], &[0, 1], &[1, 0]]);
        let violator = |of: &[usize]| hall_violator(of, &d, &mut Watch::default()).unwrap();
        assert_eq!(violator(&[0, 1, 2]), None);
        let mut violator = violator(&[0, 1, 2, 3]).expect("three for two values");
        violator.sort_unstable();
        assert_eq!(violator, [1, 2, 3]);
    }
}

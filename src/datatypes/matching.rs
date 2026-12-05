//! Giving each of some things a value of its own, from a finite set for each (pigeonholes).

use std::collections::{BTreeSet, HashMap};

use crate::options::{Interruption, Watch};

/// A set of pairwise adjacent vertices, grown from the vertex of highest degree. Each list of
/// `adjacent` is in ascending order.
pub(crate) fn greedy_clique(
    adjacent: &[Vec<usize>],
    watch: &mut Watch,
) -> Result<Vec<usize>, Interruption> {
    let mut order: Vec<usize> = (0..adjacent.len()).collect();
    order.sort_by_key(|&v| std::cmp::Reverse(adjacent[v].len()));
    let mut clique: Vec<usize> = Vec::new();
    for v in order {
        watch.now()?;
        if clique.iter().all(|c| adjacent[v].binary_search(c).is_ok()) {
            clique.push(v);
        }
    }
    Ok(clique)
}

/// Whether each of `vertices` can be given its own value from its domain (Hall's condition,
/// by Kuhn's augmenting paths): `None` if so, else some of them with fewer values between them
/// than there are of them.
pub(crate) fn hall_violator(
    vertices: &[usize],
    domains: &[BTreeSet<usize>],
    watch: &mut Watch,
) -> Result<Option<Vec<usize>>, Interruption> {
    fn augment(
        v: usize,
        domains: &[BTreeSet<usize>],
        owner: &mut HashMap<usize, usize>,
        seen: &mut BTreeSet<usize>,
        watch: &mut Watch,
    ) -> Result<bool, Interruption> {
        for &value in &domains[v] {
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

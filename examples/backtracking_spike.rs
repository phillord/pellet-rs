//! TASK-8 spike: how should the completion graph be restored at a branch point?
//!
//! A small ALC tableau (no TBox, no blocking, one role, NNF input) with
//! dependency-set backjumping, written once and run with three restore
//! strategies:
//!
//! - `Stamp`: Pellet's way. No undo information. Facts carry a dependency set
//!   (a bitmask of branch numbers); `restore(b)` scans every node, deletes facts
//!   whose dependency set has `max >= b` (smart restore), deletes nodes created
//!   while branch `b` or later was open, and resets all rule cursors to 0.
//! - `Trail`: every mutation pushes an undo record; each branch stores the trail
//!   length; `restore(b)` pops back to it. Everything after the mark is undone,
//!   including independent facts (no smart restore), but cursors are restored
//!   too so nothing is lost.
//! - `Clone`: each branch keeps a full snapshot of the graph.
//!
//! This is a measuring tool, not production code: it is deliberately outside
//! the `pellet` crate. Dependency sets are a `u64` bitmask here (so at most 63
//! open branches); that is orthogonal to the restore choice (docs/architecture.md
//! section 13 gives the real `DepSet`).
//!
//! Run the benchmark with `cargo run --release --example backtracking_spike`.
//! The tests (`cargo test --example backtracking_spike`) check all three
//! strategies against a brute force propositional solver and each other.

use std::collections::HashMap;
use std::time::Instant;

// ---------------------------------------------------------------- concepts

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Kind {
    Lit { var: u32, pos: bool },
    And(Vec<u32>),
    Or(Vec<u32>),
    Some(u32),
    All(u32),
}

#[derive(Default)]
struct Arena {
    kinds: Vec<Kind>,
    neg: Vec<Option<u32>>,
    index: HashMap<Kind, u32>,
}

impl Arena {
    fn intern(&mut self, k: Kind) -> u32 {
        if let Some(&id) = self.index.get(&k) {
            return id;
        }
        let id = self.kinds.len() as u32;
        self.kinds.push(k.clone());
        self.neg.push(None);
        self.index.insert(k, id);
        id
    }
    /// A literal; its complement is interned with it so clashes are an array lookup.
    fn lit(&mut self, var: u32, pos: bool) -> u32 {
        let a = self.intern(Kind::Lit { var, pos });
        let b = self.intern(Kind::Lit { var, pos: !pos });
        self.neg[a as usize] = Some(b);
        self.neg[b as usize] = Some(a);
        a
    }
}

// ---------------------------------------------------------------- dep sets

type Ds = u64;

/// Branch numbers are 1-based, bit `b - 1`.
fn bit(b: usize) -> Ds {
    1 << (b - 1)
}
/// Largest branch number in the set, 0 for the empty set.
fn max(ds: Ds) -> usize {
    64 - ds.leading_zeros() as usize
}

// ------------------------------------------------------------------- graph

#[derive(Clone, Copy)]
struct Fact {
    c: u32,
    ds: Ds,
}

#[derive(Clone)]
struct Node {
    types: Vec<Fact>,
    bits: Vec<u64>,
    cursor: usize,
    or_cursor: usize,
    edge_ds: Ds,
    succs: Vec<usize>,
    parent: usize,
    /// Number of open branches when the node was created.
    stamp: usize,
}

#[derive(Clone)]
enum Undo {
    PopFact(usize),
    PopNode,
    Cursor(usize, usize),
    OrCursor(usize, usize),
    Low(usize),
    OrLow(usize),
}

#[derive(Clone)]
struct Graph {
    nodes: Vec<Node>,
    /// No node before `low` has an unprocessed fact (deterministic rules).
    low: usize,
    /// Likewise for the disjunction rule.
    or_low: usize,
    trail: Vec<Undo>,
    trailing: bool,
    depth: usize,
    words: usize,
}

impl Graph {
    fn new(arena: &Arena, trailing: bool) -> Graph {
        Graph {
            nodes: Vec::new(),
            low: 0,
            or_low: 0,
            trail: Vec::new(),
            trailing,
            depth: 0,
            words: arena.kinds.len().div_ceil(64),
        }
    }

    fn has(&self, n: usize, c: u32) -> bool {
        self.nodes[n].bits[c as usize / 64] >> (c % 64) & 1 == 1
    }

    fn fact_ds(&self, n: usize, c: u32) -> Ds {
        self.nodes[n]
            .types
            .iter()
            .find(|f| f.c == c)
            .map_or(0, |f| f.ds)
    }

    fn add_type(&mut self, arena: &Arena, n: usize, c: u32, ds: Ds) -> Result<(), Ds> {
        if self.has(n, c) {
            return Ok(());
        }
        if let Some(nc) = arena.neg[c as usize] {
            if self.has(n, nc) {
                return Err(ds | self.fact_ds(n, nc));
            }
        }
        let node = &mut self.nodes[n];
        node.types.push(Fact { c, ds });
        node.bits[c as usize / 64] |= 1 << (c % 64);
        if self.trailing {
            self.trail.push(Undo::PopFact(n));
        }
        if n < self.low {
            self.set_low(n);
        }
        if n < self.or_low {
            self.set_or_low(n);
        }
        Ok(())
    }

    fn new_node(&mut self, parent: usize, edge_ds: Ds) -> usize {
        let id = self.nodes.len();
        self.nodes.push(Node {
            types: Vec::new(),
            bits: vec![0; self.words],
            cursor: 0,
            or_cursor: 0,
            edge_ds,
            succs: Vec::new(),
            parent,
            stamp: self.depth,
        });
        if parent != usize::MAX {
            self.nodes[parent].succs.push(id);
        }
        if self.trailing {
            self.trail.push(Undo::PopNode);
        }
        id
    }

    fn set_low(&mut self, v: usize) {
        if self.trailing {
            self.trail.push(Undo::Low(self.low));
        }
        self.low = v;
    }
    fn set_or_low(&mut self, v: usize) {
        if self.trailing {
            self.trail.push(Undo::OrLow(self.or_low));
        }
        self.or_low = v;
    }
    fn set_cursor(&mut self, n: usize, v: usize) {
        if self.trailing {
            self.trail.push(Undo::Cursor(n, self.nodes[n].cursor));
        }
        self.nodes[n].cursor = v;
    }
    fn set_or_cursor(&mut self, n: usize, v: usize) {
        if self.trailing {
            self.trail.push(Undo::OrCursor(n, self.nodes[n].or_cursor));
        }
        self.nodes[n].or_cursor = v;
    }

    /// One application of a deterministic rule (and, all, some). `Ok(false)`
    /// when nothing is left to do; `Err` carries the clash's dependency set.
    fn step_det(&mut self, arena: &Arena) -> Result<bool, Ds> {
        while self.low < self.nodes.len() && {
            let n = &self.nodes[self.low];
            n.cursor == n.types.len()
        } {
            self.set_low(self.low + 1);
        }
        if self.low == self.nodes.len() {
            return Ok(false);
        }
        let n = self.low;
        let f = self.nodes[n].types[self.nodes[n].cursor];
        self.set_cursor(n, self.nodes[n].cursor + 1);
        match &arena.kinds[f.c as usize] {
            Kind::And(cs) => {
                for &c in cs {
                    self.add_type(arena, n, c, f.ds)?;
                }
            }
            Kind::All(c) => {
                for i in 0..self.nodes[n].succs.len() {
                    let ch = self.nodes[n].succs[i];
                    self.add_type(arena, ch, *c, f.ds | self.nodes[ch].edge_ds)?;
                }
            }
            Kind::Some(c) => {
                if !self.nodes[n].succs.iter().any(|&ch| self.has(ch, *c)) {
                    let ch = self.new_node(n, f.ds);
                    self.add_type(arena, ch, *c, f.ds)?;
                    for i in 0..self.nodes[n].types.len() {
                        let g = self.nodes[n].types[i];
                        if let Kind::All(d) = &arena.kinds[g.c as usize] {
                            self.add_type(arena, ch, *d, g.ds | f.ds)?;
                        }
                    }
                }
            }
            Kind::Lit { .. } | Kind::Or(_) => {}
        }
        Ok(true)
    }

    /// The first unsatisfied disjunction, in node then insertion order.
    fn find_or(&mut self, arena: &Arena) -> Option<(usize, Fact)> {
        while self.or_low < self.nodes.len() {
            let n = self.or_low;
            while self.nodes[n].or_cursor < self.nodes[n].types.len() {
                let f = self.nodes[n].types[self.nodes[n].or_cursor];
                if let Kind::Or(cs) = &arena.kinds[f.c as usize] {
                    if !cs.iter().any(|&c| self.has(n, c)) {
                        return Some((n, f));
                    }
                }
                self.set_or_cursor(n, self.nodes[n].or_cursor + 1);
            }
            self.set_or_low(n + 1);
        }
        None
    }

    /// Pellet's restore: scan everything, drop facts that depend on branch `b`
    /// or later, drop nodes born under it, reset every cursor.
    fn restore_scan(&mut self, b: usize) {
        let cut = self
            .nodes
            .iter()
            .position(|n| n.stamp >= b)
            .unwrap_or(self.nodes.len());
        self.nodes.truncate(cut);
        for node in &mut self.nodes {
            node.succs.retain(|&c| c < cut);
            let Node { types, bits, .. } = node;
            types.retain(|f| {
                let keep = max(f.ds) < b;
                if !keep {
                    bits[f.c as usize / 64] &= !(1 << (f.c % 64));
                }
                keep
            });
            node.cursor = 0;
            node.or_cursor = 0;
        }
        self.low = 0;
        self.or_low = 0;
    }

    fn restore_trail(&mut self, mark: usize) {
        while self.trail.len() > mark {
            match self.trail.pop().unwrap() {
                Undo::PopFact(n) => {
                    let f = self.nodes[n].types.pop().unwrap();
                    self.nodes[n].bits[f.c as usize / 64] &= !(1 << (f.c % 64));
                }
                Undo::PopNode => {
                    let node = self.nodes.pop().unwrap();
                    if node.parent != usize::MAX {
                        self.nodes[node.parent].succs.pop();
                    }
                }
                Undo::Cursor(n, v) => self.nodes[n].cursor = v,
                Undo::OrCursor(n, v) => self.nodes[n].or_cursor = v,
                Undo::Low(v) => self.low = v,
                Undo::OrLow(v) => self.or_low = v,
            }
        }
    }
}

// ------------------------------------------------------------------ search

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mode {
    Stamp,
    Trail,
    Clone,
}

struct Branch {
    node: usize,
    fact: Fact,
    alt: usize,
    /// Union of the dependency sets of the clashes of failed alternatives, minus this branch.
    acc: Ds,
    mark: usize,
    snapshot: Option<Graph>,
}

#[derive(Default, Debug, Clone, Copy)]
struct Stats {
    decisions: u64,
    restores: u64,
    nodes_peak: usize,
    trail_peak: usize,
}

/// Add the next alternative of the branch `b` (1-based). Pellet's rule: all but the
/// last alternative depend on the branch itself; the last depends on the clashes of
/// the failed ones instead, so a clash in it can backjump past this branch.
fn apply_alt(g: &mut Graph, arena: &Arena, br: &Branch, b: usize) -> Result<(), Ds> {
    let Kind::Or(cs) = &arena.kinds[br.fact.c as usize] else {
        unreachable!()
    };
    let ds = if br.alt + 1 == cs.len() {
        br.fact.ds | br.acc
    } else {
        br.fact.ds | bit(b)
    };
    g.add_type(arena, br.node, cs[br.alt], ds)
}

/// Backjump on a clash. Returns false when the root is unsatisfiable.
fn backtrack(
    g: &mut Graph,
    arena: &Arena,
    branches: &mut Vec<Branch>,
    mode: Mode,
    mut clash: Ds,
    stats: &mut Stats,
) -> bool {
    loop {
        let t = max(clash);
        if t == 0 {
            return false;
        }
        branches.truncate(t);
        let br = branches.last_mut().unwrap();
        br.acc |= clash & !bit(t);
        br.alt += 1;
        let Kind::Or(cs) = &arena.kinds[br.fact.c as usize] else {
            unreachable!()
        };
        if br.alt == cs.len() {
            clash = br.acc;
            branches.pop();
            continue;
        }
        stats.restores += 1;
        g.depth = t;
        match mode {
            Mode::Stamp => g.restore_scan(t),
            Mode::Trail => g.restore_trail(br.mark),
            Mode::Clone => *g = br.snapshot.clone().unwrap(),
        }
        match apply_alt(g, arena, br, t) {
            Ok(()) => return true,
            Err(c) => clash = c,
        }
    }
}

fn solve(arena: &Arena, root: u32, mode: Mode) -> (bool, Stats) {
    let mut g = Graph::new(arena, mode == Mode::Trail);
    let r = g.new_node(usize::MAX, 0);
    g.add_type(arena, r, root, 0).unwrap();
    let mut branches: Vec<Branch> = Vec::new();
    let mut stats = Stats::default();
    loop {
        let mut clash = None;
        loop {
            match g.step_det(arena) {
                Ok(true) => {}
                Ok(false) => break,
                Err(c) => {
                    clash = Some(c);
                    break;
                }
            }
        }
        match clash {
            Some(c) => {
                if !backtrack(&mut g, arena, &mut branches, mode, c, &mut stats) {
                    return (false, stats);
                }
            }
            None => match g.find_or(arena) {
                None => return (true, stats),
                Some((node, fact)) => {
                    stats.decisions += 1;
                    stats.nodes_peak = stats.nodes_peak.max(g.nodes.len());
                    stats.trail_peak = stats.trail_peak.max(g.trail.len());
                    let br = Branch {
                        node,
                        fact,
                        alt: 0,
                        acc: 0,
                        mark: g.trail.len(),
                        snapshot: (mode == Mode::Clone).then(|| g.clone()),
                    };
                    branches.push(br);
                    let b = branches.len();
                    g.depth = b;
                    assert!(b < 64, "spike limit: 63 open branches");
                    if let Err(c) = apply_alt(&mut g, arena, branches.last().unwrap(), b) {
                        if !backtrack(&mut g, arena, &mut branches, mode, c, &mut stats) {
                            return (false, stats);
                        }
                    }
                }
            },
        }
    }
}

// -------------------------------------------------------------- workloads

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// Random 3-SAT as a concept: a conjunction of disjunctions of literals at the
/// root, plus `satellites` existential successors (each with two types, and a
/// universal that adds a third) that exist at every restore, so a restore has
/// graph to scan. Returns the arena and the root concept.
fn sat_concept(vars: u32, clauses: usize, satellites: u32, seed: u64) -> (Arena, u32) {
    let mut a = Arena::default();
    let mut rng = Rng(seed | 1);
    let mut conj = Vec::new();
    // Satellites first: the deterministic rules create them before the first decision.
    let q = a.lit(vars + 2 * satellites, true);
    conj.push(a.intern(Kind::All(q)));
    for i in 0..satellites {
        let x = a.lit(vars + 2 * i, true);
        let y = a.lit(vars + 2 * i + 1, true);
        let both = a.intern(Kind::And(vec![x, y]));
        conj.push(a.intern(Kind::Some(both)));
    }
    for _ in 0..clauses {
        let mut vs = Vec::new();
        while vs.len() < 3 {
            let v = rng.below(vars as u64) as u32;
            if !vs.contains(&v) {
                vs.push(v);
            }
        }
        let lits = vs
            .into_iter()
            .map(|v| a.lit(v, rng.below(2) == 0))
            .collect();
        conj.push(a.intern(Kind::Or(lits)));
    }
    let root = a.intern(Kind::And(conj));
    (a, root)
}

/// `pairs` independent disjunctions followed by one that is unsatisfiable on its
/// own: with backjumping the pairs are never revisited.
fn late_clash_concept(pairs: u32) -> (Arena, u32) {
    let mut a = Arena::default();
    let mut conj = Vec::new();
    for i in 0..pairs {
        let (p, q) = (a.lit(2 * i, true), a.lit(2 * i + 1, true));
        conj.push(a.intern(Kind::Or(vec![p, q])));
    }
    let x = a.lit(1000, true);
    let y = a.lit(1001, true);
    let (nx, ny) = (a.neg[x as usize].unwrap(), a.neg[y as usize].unwrap());
    conj.push(a.intern(Kind::Or(vec![x, y])));
    conj.push(nx);
    conj.push(ny);
    let root = a.intern(Kind::And(conj));
    (a, root)
}

// ------------------------------------------------------------------- main

fn bench(label: &str, instances: &[(Arena, u32)], with_clone: bool) {
    let mut sat = None;
    for mode in [Mode::Stamp, Mode::Trail, Mode::Clone] {
        if mode == Mode::Clone && !with_clone {
            continue;
        }
        let start = Instant::now();
        let mut total = Stats::default();
        let mut results = Vec::new();
        for (arena, root) in instances {
            let (r, s) = solve(arena, *root, mode);
            results.push(r);
            total.decisions += s.decisions;
            total.restores += s.restores;
            total.nodes_peak = total.nodes_peak.max(s.nodes_peak);
            total.trail_peak = total.trail_peak.max(s.trail_peak);
        }
        let ms = start.elapsed().as_secs_f64() * 1000.0;
        match &sat {
            None => sat = Some(results),
            Some(prev) => assert_eq!(prev, &results, "strategies disagree on {label}"),
        }
        let per = if total.restores > 0 {
            ms * 1000.0 / total.restores as f64
        } else {
            0.0
        };
        println!(
            "{label:<28} {mode:<6?} {ms:>10.1} ms  decisions {:>8}  restores {:>8}  {per:>8.2} us/restore  peak nodes {:>5}  peak trail {:>6}",
            total.decisions, total.restores, total.nodes_peak, total.trail_peak
        );
    }
}

fn main() {
    println!("late clash (backjumping)");
    for pairs in [20, 40, 60] {
        bench(
            &format!("late-clash pairs={pairs}"),
            &[late_clash_concept(pairs)],
            true,
        );
    }
    println!("random 3-SAT at ratio 4.3, 10 instances each");
    for vars in [25u32] {
        for sats in [0u32, 10, 100, 300] {
            let clauses = (vars as f64 * 4.3) as usize;
            let inst: Vec<_> = (0..10)
                .map(|i| sat_concept(vars, clauses, sats, 7919 * (i + 1)))
                .collect();
            // Clone is minutes long once the graph has hundreds of nodes.
            bench(
                &format!("sat vars={vars} satellites={sats}"),
                &inst,
                sats <= 10,
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn brute(arena: &Arena, vars: u32) -> bool {
        // The root is And([All, Some.., Or clauses..]); only Or clauses constrain.
        let Kind::And(top) = &arena.kinds[arena.kinds.len() - 1] else {
            panic!()
        };
        let clauses: Vec<&Vec<u32>> = top
            .iter()
            .filter_map(|&c| {
                if let Kind::Or(l) = &arena.kinds[c as usize] {
                    Some(l)
                } else {
                    None
                }
            })
            .collect();
        (0..1u64 << vars).any(|m| {
            clauses.iter().all(|cl| {
                cl.iter().any(|&l| match arena.kinds[l as usize] {
                    Kind::Lit { var, pos } => (m >> var & 1 == 1) == pos,
                    _ => unreachable!(),
                })
            })
        })
    }

    #[test]
    fn strategies_agree_with_brute_force() {
        for seed in 1..200u64 {
            let vars = 10;
            let (a, root) = sat_concept(
                vars,
                43 + (seed % 10) as usize,
                (seed % 4) as u32,
                seed * 31,
            );
            let expected = brute(&a, vars);
            for mode in [Mode::Stamp, Mode::Trail, Mode::Clone] {
                assert_eq!(solve(&a, root, mode).0, expected, "seed {seed} {mode:?}");
            }
        }
    }

    #[test]
    fn late_clash_is_unsat_without_thrashing() {
        let (a, root) = late_clash_concept(50);
        for mode in [Mode::Stamp, Mode::Trail, Mode::Clone] {
            let (r, s) = solve(&a, root, mode);
            assert!(!r);
            assert!(s.restores <= 2, "{mode:?} restored {} times", s.restores);
        }
    }

    #[test]
    fn some_all_clash() {
        // (some r. A) and (all r. not A) is unsatisfiable; with an extra disjunction it still is.
        let mut a = Arena::default();
        let p = a.lit(0, true);
        let np = a.neg[p as usize].unwrap();
        let s = a.intern(Kind::Some(p));
        let u = a.intern(Kind::All(np));
        let (x, y) = (a.lit(1, true), a.lit(2, true));
        let o = a.intern(Kind::Or(vec![x, y]));
        let root = a.intern(Kind::And(vec![o, s, u]));
        for mode in [Mode::Stamp, Mode::Trail, Mode::Clone] {
            assert!(!solve(&a, root, mode).0);
        }
    }
}

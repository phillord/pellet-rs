# Deviations from Pellet

Pellet (Java) is the ground truth for pellet-rs, and success is defined as agreeing with the
Pellet gold standard (W3C conformance, then the BioPortal cross-check). This file records every
place where pellet-rs deliberately answers differently, and why.

## Policy (Phil, 2026-11-27)

pellet-rs may be **more complete than Pellet**. Where Pellet misses an entailment, or gets a
datatype or rule case wrong, and we have a hand proof or a second reasoner (HermiT, hermit-rs)
that agrees with us, we keep the correct answer. Rules:

1. A deviation is a decision, not an accident. It gets an entry here, a reproducer in
   `gold-standard/*-repros/` and a test that pins our answer.
2. Never loosen a cross-check to hide a difference. Where the generators cannot avoid a Pellet
   defect they leave the construct out, and say so in their docstring.
3. A difference where pellet-rs is *less* complete than Pellet, or where we have no argument that
   Pellet is wrong, is a bug, not a deviation.
4. The cross-check numbers are therefore not expected to reach zero; every remaining difference
   should trace to an entry below.
5. Pellet defects are recorded here and as repros only. No upstream report is drafted or posted
   (Phil, 2026-11-27).

Detail for each entry is in `architecture.md`; this file is the index.

## Entries

| Area | Deviation | Kind | Repros | Detail |
|---|---|---|---|---|
| EL, reflexive roles | Reflexive role gives every concept a self edge (domain, chains, existentials apply); closed over super-roles and chains. Pellet only puts the range on Top. | more complete | `sat-repros/el-reflexive-*`, `el-pellet-differs-087/-329`, `pellet-reflexive-chain-*` | arch. 2.1 (TASK-156, 162) |
| EL, inherited domain/range | Domain and range of super-roles are used. Pellet uses only the asserted ones. | more complete | `pellet-el-super-role-*`, `el-pellet-differs-051` | arch. 2.1 |
| Tableau, chain-implied edges | A domain or range of a role `s` holds at the ends of an edge a chain `a o b <= s` implies, though the edge is never built (`kb/chain_implied.rs`). Pellet applies it only to built edges and misses the entailment (its EL classifier too when a reflexive role is involved). HermiT agrees with us. | more complete | `sat-repros/tableau-chain-domain*.ofn`, `tableau-chain-range.ofn` | arch. 2.1 (TASK-169) |
| EL, cyclic sub-roles with a chain | `r1 <= r0`, `r0 <= r1`, `r0 o r0 <= r1`, `A3 = some(r1, A1)`, `A3 <= A4`, `X = some(r1, A3)` entail `X <= A3`; the EL saturation misses it, and so does Pellet's EL classifier (docker Pellet checked), so `classify` agrees with Pellet and the tableau knows more. The explainer leaves ontologies with chains or transitive roles to the tableau because of this. Not found by 1250 random files (random_el.py el and inv, 5 seeds, and 400 cyclic-role files): `classify` equals the tableau on all of them. | Pellet defect (kept, incomplete like Pellet) | `sat-repros/el-cyclic-subroles-chain-missed.ofn` | TASK-240 |
| EL, crashes | Pellet's EL classifier throws on about 8% of random EL ontologies (stack overflow, `ConcurrentModificationException`). We do not. | Pellet defect | `pellet-el-range-stack-overflow.ofn` | arch. 2.1 |
| EL, self-disjoint | `DisjointClasses(C0, and(C0, C0))` makes `C0` unsatisfiable; Pellet's EL ignores it. | more complete | `pellet-disjoint-and-of-self.ofn` | arch. 2.1 |
| Asymmetric roles | Clash also fires for an edge over a role below both `s` and `inverse(s)`, and for two different sub-roles of one asymmetric role. | more complete | `sat-repros/asymmetric-subrole-both-ways.ofn` | TASK-139 |
| String, URI and binary facets | `xsd:length`, `minLength`, `maxLength` on strings, `anyURI` and the binary types and `rdf:langRange` on `rdf:PlainLiteral` are answered (exact counts for cardinalities). Pellet throws `UnsupportedOperationException` for every facet of text and `anyURI` and has no binary types, so the whole ontology is lost. `xsd:pattern` stays declined (needs a regular-language algebra). HermiT (hermit-rs) agrees on the repros. | more complete | `datatype-repros/string-length-facets-throw`, `binary-and-uri-length-facets-throw`, `lang-range-facets-throw` | arch. 15.4 (TASK-164) |
| Numeric datatypes | All numeric datatypes share one primitive (`owl:real`); Pellet splits them into `owl:real` and `xsd:decimal`. | Pellet wrong | `datatype-repros/` | arch. 15.4 (TASK-70) |
| Boolean/string ranges | A range and its complement are unsatisfiable on one literal node. Pellet's `intersect` ignores negation. | Pellet wrong | `datatype-repros/` | arch. 15.4 |
| float/double | Exclusive bounds at infinity, `NaN` in `values`/`exclude`, `+INF` lexical form; signed zeros are two values (Pellet is inconsistent between float and double). | Pellet wrong / open question | `datatype-repros/floating-*`, `signed-zeros-*` | arch. 15.4 (TASK-158) |
| `owl:topDataProperty` | Has OWL 2 semantics (relates every individual to every literal). Pellet treats it as an ordinary data property. | Pellet wrong | `tests/datatypes.rs` | arch. 15.4 |
| Date kinds | `date`, `gYear`, `gYearMonth`, `gMonthDay`, `gDay`, `gMonth` are discrete (lattice of periods and zone windows), so nothing is strictly between adjacent days or years and counts are exact; years are big integers (any length up to 1000 digits). Pellet takes them dense and throws on a `date` range. HermiT cannot check (not in the OWL 2 datatype map); the argument is the XSD value space. | more complete | `datatype-repros/discrete-dates-and-years-are-dense-in-pellet`, `gmonth-has-nothing-below-january`, `date-range-between-adjacent-days-throws`; test `where_pellet_is_wrong` | arch. 15.4 (TASK-165) |
| gMonth with a bare `Z` | `"--01Z"^^xsd:gMonth` is a gMonth (month, optional zone). Pellet finds the literal ill typed (the ontology inconsistent; as a facet bound it throws `Invalid constraining facet`). Found by `random_alc.py datak`; `random_alc.py` leaves the literal out. | more complete | `datatype-repros/gmonth-with-bare-z-is-ill-typed` | arch. 15.4 (TASK-234) |
| `anyURI` values | Not normalised: `http://x/a/./b` and `http://x/a/b` are two values (XSD: the value is the string). Pellet normalises with `java.net.URI.normalize()`. | Pellet differs from XSD | `datatype-repros/anyuri-dot-segments-are-removed` | arch. 15.4 (TASK-165) |
| `DatatypeDefinition` | Nesting is expanded fully; Pellet expands one level. | more complete | | arch. 15.4 |
| Single-value variable literals | `Literal.checkClash` merge not ported. Pellet finds `some(d, [5..5]) and some(d, {6}) and max(1, d)` satisfiable; we say unsatisfiable (HermiT too). | Pellet wrong | `datatype-repros/max-one-over-*` | arch. 15.4 (TASK-168) |
| Data cardinality, missed unsatisfiability | `C2` with `max(0, d0)`, an equivalent class with `exact(2, r1, C2 and C0)` and `min(2, r1, C0) subClassOf some(d0, byte)` is unsatisfiable; Pellet misses it in the 13-axiom ontology (data-060, seed 15) though it finds it with four. | Pellet wrong | `datatype-repros/unsat-missed-with-data-max-zero-and-qualified-minimum` | arch. 15.4 (TASK-168) |
| Data property values | `data_property_values` lists entailed values (also those forced by a cardinality); Pellet lists only valued literal nodes. | more complete | `gold-standard/AboxTsv.java` `dvalue` | arch. 15.4 (TASK-168) |
| SWRL multi-head | A rule with several head atoms becomes one rule per atom. Pellet reads the conjunction as a disjunction. | Pellet wrong | `swrl-repros/pellet-multi-head-inconsistent.ofn` | arch. 22 (TASK-33) |
| SWRL inverse atoms | `ObjectInverseOf` in an atom is used; Pellet drops the atom. | more complete | | arch. 22 |
| SWRL, `differentFrom` in a body | Pellet ignores an individual argument (any asserted difference matches) and fires for every difference when a variable repeats. We match the argument. | Pellet wrong | `swrl-repros/pellet-differentfrom-constant` | arch. 22 |
| SWRL, repeated atoms | Two `r(x, x)` atoms match one reflexive edge in Pellet. | Pellet wrong | `swrl-repros/pellet-two-reflexive-atoms` | arch. 22 |
| SWRL, `differentFrom(x, z)` with `x` unbound | Pellet does not force every individual equal to `z`; we do (the right reading of the rule). | Pellet wrong | `swrl-repros/pellet-different-body-merges` | arch. 22 |
| SWRL, EquivalentClasses with SameIndividual | Pellet calls the ontology inconsistent; we do not. | Pellet wrong | `swrl-repros/pellet-equivalent-same` | arch. 22 |
| `not(self(r))` clash | Pellet's clash depends on the edge only, so backjumping is wrong and some consistent ontologies come out inconsistent. Also an unsound chain-in-chain filler. We follow the correct dependencies (HermiT sides with us). | Pellet wrong | `sat-repros/pellet-self-clash-ds.ofn`, `pellet-top-universal-*.ofn` | arch. 11 (TASK-20, 136) |
| Reflexive roles with `self(r)` (TASK-239) | Pellet calls consistent ontologies inconsistent when a reflexive role meets a `self(r)` axiom (three more repros of the `not(self(r))` clash above, likely the same cause), and misses that the inverse of a reflexive role is reflexive (`C0`, `C3` disjoint with `self(r1)` stay satisfiable). HermiT agrees with us on all four. Also a StackOverflowError on `all(inv(r1), some(r0, C1))` with `some(r1, C1) <= max(0, r1, some(r2, C4))`. | Pellet wrong | `sat-repros/pellet-reflexive-self-and-concept.ofn`, `-self-equivalent-min.ofn`, `-self-inverse-max.ofn`, `-inverse-is-reflexive.ofn`, `pellet-stack-overflow-all-inverse-max0.ofn` | TASK-239 |
| Top role, inverse of top (TASK-235) | `some(inv(owl:topObjectProperty), C)` is read as `some(top, C)` by us (top is its own inverse and relates every pair); Pellet does not reach every node through it, so it misses `C subClassOf D` for `D = some(inv(top), C)` and `Thing subClassOf C` for `some(inv(top), not(C)) subClassOf C`. Found as top-055, 176 and 244 of random `top` seed 1 (7 axioms); HermiT agrees with us. | Pellet wrong | `sat-repros/pellet-top-inverse-existential-misses-*` | arch. 14 |
| Classification, completely defined classes (TASK-235) | Pellet's `useCD` phases place a completely defined class with no top search and a primitive one with no bottom search, so a subsumption that only a test finds (here from a role domain over a class with no told super) is missed or found by the placing order, which in Pellet is hash order. top-019 and top-187 of the same set: Pellet misses `C1 < C4` and `C2 < C3` with `useCD` on and finds them with it off; pellet-rs finds those two but, being a port of the algorithm, misses the minimal repro. Compare with `NO_CD=1`. | Pellet wrong (ported) | `sat-repros/cd-classification-misses-subsumption-of-completely-defined.ofn` | arch. 15 (TASK-71) |
| SWRL builtins | Rules we cannot handle are declined with a warning; Pellet ignores them silently. | different | | arch. 22 |
| Realisation | Individuals of UO: Pellet omits one type that is a correct entailment. UO is a known failure. | more complete | `corpus/known_failures.txt` | arch. 24 (TASK-72) |
| Merge flag | `mergeTo` keeps `merging` set until the outermost merge ends; Pellet clears it when the nodes are already the same. | implementation | | arch. 11 |
| Blocking by chain | Differs from `isBlockedByChain`, which loops. | undecided (TASK-18) | | arch. 14 |
| Operand order | `and`/`or`/`EquivalentClasses`/`DisjointClasses` operands are ordered by descending term id, not by aterm-java hash code, so disjuncts are tried in a different order and which of two equal names is defined by the other can differ. Answers are the same; search effort and timeouts can differ. `--operand-order asc` (TASK-201) is the other fixed order. | implementation (licence, TASK-127) | `sat-repros/slow-card-454.ofn` | arch. 11, 15 (TASK-175) |
| Blocking, self edges | Block3 and Block4 of double blocking count a node's own self edge (a reflexive role) as a neighbour in the other direction, so an existential over `inv(r)` met through `r`'s self edge lets the node be blocked. Pellet counts out-edges only, never blocks, and runs out of stack (or time). HermiT terminates and agrees. | Pellet defect (does not terminate) | `sat-repros/sroiq-slow-reflexive-invfunc*.ofn` | arch. 14 (TASK-171) |
| Choose rule, pruned neighbours | The choose rule skips an `r`-neighbour pruned by a merge made by an earlier choice in the same pass (Java adds the type to the pruned node unnoticed). Pellet times out (30 s) on the repro; HermiT agrees with us. | implementation | `sat-repros/choose-on-pruned-neighbour.ofn` | TASK-173 |
| Rules and pruned nodes | A rule that goes on with a node or neighbour an earlier merge in the same pass pruned skips it (min, max, unfolding, disjunction, guess, choose, all-values, domain and range, the guess and disjunction branches). Java adds to the pruned node unnoticed; here that is a panic or, in the max rule, a loop that never ends. The merged-into node has the edges and types already. | implementation | `sat-repros/min-on-merged-node.ofn`, `domain-range-on-pruned-node.ofn`, `merged-node-loop.ofn` | TASK-199 |
| Expressivity name, `Thing = {s}` | We print `ALO`, Pellet `ALCO`: the trivial `{s} subClassOf Thing` of the equivalence is absorbed onto `s` as `not(not(Thing))` and Pellet's checker counts the unsimplified negation. Name only; answers agree. | implementation (name only) | `profile-repros/thing-equivalent-nominal.ofn`, WebOnt-Thing-004/-005 | arch. 15.2 (TASK-163) |
| Minimum over fewer nominals | `min(n, r, {i1, .., ik})` with `k < n` (also `exact(n, ..)`) is unsatisfiable; Pellet answers satisfiable (it misses the clash). HermiT agrees with us. Found when looking at merge-719 of TASK-199, which was reported as a symmetric-plus-asymmetric difference but was not: no symmetric and asymmetric role on one role differs in 270 random files (TASK-208). | more complete | `sat-repros/min-over-fewer-nominals.ofn` | TASK-208 |
| Blocking, blocker search | The search for a blocker among non-ancestors visits each node once. Pellet recurses along out-edges without a visited set and overflows the stack on a cycle. | Pellet defect (does not terminate) | `sat-repros/sroiq-stack-overflow-blocker-search.ofn` | arch. 14 (TASK-171) |
| Blocking, edges to nominals | A node is not blocked by one that has an edge to a root (nominal or named individual) it has not made itself: the blocked node stands for a copy of the blocker, edges to roots included, and the root counts them (`max(n, r-)`). Pellet blocks, undercounts at the nominal and answers consistent where HermiT says inconsistent. The W3C counting cases 909 and 910 are still not solved (the search is heavy: Pellet and HermiT run out of memory or time too), see `docs/reports/w3c-extra-triage.md`. | more complete | `sat-repros/blocked-node-misses-nominal-edge.ofn` | TASK-226 |
| Guess rule, unqualified restrictions | The guess rule (a nominal with `max(n, r, C)` and a blockable `inv(r)`-predecessor) also runs when every number restriction is unqualified, for `2 <= n <= 32`; Pellet has it only with a qualified restriction. Without it a blockable neighbour of a nominal that is pruned by a merge higher up is not counted, and the nominal allows too many. HermiT agrees with us on the small forms of WebOnt-description-logic-910 (counts 1/2/3, 2/2/3, 2/2/4); Pellet says consistent on all seven small forms we ran (also on those we already answered, and "Adding edge to a pruned node" on 2/2/4). The max rule merges among `k + 1` neighbours, not every pair (complete, a search shape only). The real 909 and 910 and the 2/2/5 form are still beyond all three reasoners. | more complete | `sat-repros/count-multiplication-*.ofn` | TASK-228 |
| Individual queries, inconsistent ontology | The library answers every class and individual query of an inconsistent ontology as entailed (everything is, ex falso: all classes unsatisfiable, every individual an instance and same as every other); Pellet's OWL API throws `InconsistentOntologyException` for each of them (property hierarchy queries still answer). The command line matches Pellet: `classify`, `realize` and `individuals` exit 3 (`consistency` says No; the class and individual TSV forms print `consistent false`). `properties` matches Pellet's OWL API: super, sub, equivalent and inverse properties are answered, domain and range queries throw, printed as `exception` lines (the library's `domains`/`ranges` still return every class). | different | `inconsistent-repros/*.ofn` (Pellet results in `inconsistent_crosscheck.sh`) | `tests/inconsistent.rs` (TASK-194, 214) |
| `realize` output | Same tree as Pellet's `realize` (` - (a, b)` after a class with direct instances) but with full IRIs as `classify` does, instances sorted (Pellet: hash order), and no `N Anonymous Individual(s)` count (anonymous individuals are not realised). | different | `inconsistent-repros/control-consistent-unsat.cli` | `tests/inconsistent.rs` (TASK-214) |

"Kind" says who is wrong: *more complete* (Pellet misses an entailment), *Pellet wrong* (Pellet
gives an unsound or inconsistent answer), *Pellet defect* (crash), *different* (a choice, not a
correctness gap), *implementation* (same answers, different mechanism).

## Still waiting on Phil

- Blocking by chain (TASK-18): keep our departure?
- Signed zeros: two values or one (arch. 15.4)?
- Eager realisation inside classify (TASK-72): acceptable?
- Double-negation told-information quirk (TASK-154): copy Pellet or record as a defect?
- Top-role and sub-role domain quirks in EL (TASK-113): copy or keep declining?

## Adding an entry

When a task finds a case where pellet-rs and Pellet disagree and we keep our answer: add the repro
under `gold-standard/`, pin it in a test, write the argument in `architecture.md`, and add a row to
the table above. If you cannot argue that Pellet is wrong, treat it as a bug.
| Concept cache, unsatisfiable at restore | We do not cache a clash node's concept as unsatisfiable when the node's parent has a universal or maximum restriction (the clash may be the parent's); Pellet caches it, and can call a satisfiable class unsatisfiable. | Pellet defect (order-dependent) | `sat-repros/cache-unsat-parent-universal.ofn` | arch. 14 (TASK-215) |

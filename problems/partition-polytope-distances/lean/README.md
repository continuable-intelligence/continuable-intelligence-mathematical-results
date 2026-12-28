# Distances between partitions whose difference graph has no opposite arcs

This Lean project accompanies the note "Distances between partitions whose difference graph has no
opposite arcs" by SOTA PROJECT. The question is Conjecture 1.3 of S. Borgwardt,
Z. Dvorak, B. Frederickson, A. Nix and Y. Yoo, [arXiv:2507.12748v2](https://arxiv.org/abs/2507.12748v2).

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`. The entry
point is `PartitionPolytope.lean`. The main theorems are `PartitionPolytope.main`, of type
`PartitionPolytope.Statement`, and `PartitionPolytope.main_outDegree`, of type
`PartitionPolytope.StatementOutDegree`.

## Modules

* `PartitionPolytope.Statement`: definitions and statements
* `PartitionPolytope.Polytope`: the partition polytope is the convex hull of the incidence matrices,
  they are its vertices, and its edges are the cyclic exchanges
* `PartitionPolytope.Cycles`: merging the cycles of a permutation through representatives
* `PartitionPolytope.Reach`: products of `p`-cycles and walks; one layer in two exchanges
* `PartitionPolytope.Merge`: the algebra of linked layers
* `PartitionPolytope.Representatives`: distinct representatives, links, the dichotomy
* `PartitionPolytope.Layers`: two layers in three exchanges, three layers in four
* `PartitionPolytope.Peel`: one layer of a clustering difference graph (Hall)
* `PartitionPolytope.Main`: the bound
* `PartitionPolytope.Extras`: all pairs, with the number of 2-cycles at a cluster; `⌈3κ₁/2⌉`
* `PartitionPolytope.Further`: many layers, pairings of opposite arcs, arithmetic of the bounds
* `PartitionPolytope.Sanity`: form of one exchange, witnesses, pairs outside the class, `κ₁ = 1` attained

## Formal scope

The partitions are functions `p : Fin m → Fin n`, with equal `shape`s; empty clusters are allowed.
`exchangeGraph` is the graph of cyclic exchanges; a walk stays in one shape
(`PartitionPolytope.shape_eq_of_walk`), and on the partitions of one shape the graph is the graph of the
partition polytope (`PartitionPolytope.edge_iff`: a segment between two vertices is an extreme set). A walk
of length at most `t` exists if and only if the distance is at most `t`.

1. `Statement`: for `p`, `p'` of one shape with `NoOppositeArcs p p'` there is a walk of length `t`
   with `3 t ≤ 4 κ₁ + 2`, that is `t ≤ ⌈4κ₁/3⌉` (`PartitionPolytope.length_le_iff`), `κ₁ = maxSize p`.
2. `StatementOutDegree`: the same with the largest out-degree, loops suppressed, in the place of `κ₁`.
   It is stronger pair by pair.
3. `PartitionPolytope.main_rest`, `PartitionPolytope.main_twoCycles`: all pairs of one shape.
   `(4 * R + 2) / 3 + (3 * h + 1) / 2` with divisions of natural numbers is `⌈4R/3⌉ + ⌈3h/2⌉`
   (`PartitionPolytope.ceil_three_halves` for the second summand). The subtraction in `maxRest` is
   not truncated (`PartitionPolytope.twoCycles_le_outDegree`). `PartitionPolytope.main_threeHalves`,
   `⌈3κ₁/2⌉` for all pairs, is a consequence of Theorem 1.1 of the source.

The first two are bounds for pairs of a class, not for the diameter of a polytope
(`PartitionPolytope.exists_opposite`). `PartitionPolytope.statement_witness` and
`PartitionPolytope.swap_twoCycles` are models of the hypotheses. The intended axiom bound for all declarations allows only
`propext`, `Classical.choice` and `Quot.sound`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `PartitionPolytope.main`, `PartitionPolytope.main_outDegree` |
| `thm:rest` | `PartitionPolytope.main_rest`, `PartitionPolytope.main_twoCycles`, `PartitionPolytope.maxRest_le_maxSize` |
| `thm:three` | `PartitionPolytope.reach_of_representatives` |
| `prop:scope` | (a) `PartitionPolytope.exists_opposite`; (b) `PartitionPolytope.twoShifts_class`, `PartitionPolytope.two_le_length` |
| `lem:poly` | `PartitionPolytope.partitionPolytope_eq_convexHull`, `PartitionPolytope.extremePoints_partitionPolytope`, `PartitionPolytope.edge_iff` |
| `lem:words` | `PartitionPolytope.Reach.one`, `PartitionPolytope.Reach.mul`, `PartitionPolytope.Balanced.conj`, `PartitionPolytope.reach_list` |
| `lem:peel` | `PartitionPolytope.exists_cluster_perm`, `PartitionPolytope.exists_layer`, with the second part `PartitionPolytope.exists_layer'` |
| `lem:merge` | (a) `PartitionPolytope.isCyclic_inv_mul`, `PartitionPolytope.isCycleOn_inv_mul`, `PartitionPolytope.IsTransversal.exists_cycle`; (b) `PartitionPolytope.isCycleOn_mul_swap` |
| `lem:linked` | (a) `PartitionPolytope.reach_one_layer`; (b) `PartitionPolytope.reach_two_linked`; (c) `PartitionPolytope.reach_three_linked` |
| `lem:hall` | `PartitionPolytope.exists_isSDR` |
| `lem:link` | (a) `PartitionPolytope.IsSDR.exists_link_of_occupied`; (b) `PartitionPolytope.IsSDR.exists_link_of_free`; both `PartitionPolytope.IsSDR.exists_link` |
| `lem:triple` | `PartitionPolytope.exists_triple` |
| `cor:layers` | (a) `PartitionPolytope.reach_two_layers`; (b) `PartitionPolytope.reach_three_layers` |
| `lem:split` | `PartitionPolytope.exists_split`, `PartitionPolytope.twoCycles_le_outDegree` |
| `lem:half` | `PartitionPolytope.exists_walk_threeHalves`, `PartitionPolytope.ceil_three_halves` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, shape, polytope, incidence matrix, largest cluster | `PartitionPolytope.shape`, `PartitionPolytope.partitionPolytope`, `PartitionPolytope.incidence`, `PartitionPolytope.maxSize` |
| Section 1, difference graph, out-degrees, `Δ ≤ κ₁` | `PartitionPolytope.NoOppositeArcs`, `PartitionPolytope.outDegree`, `PartitionPolytope.maxOutDegree`, `PartitionPolytope.maxOutDegree_le_maxSize` |
| Section 1, `N`, `h(v)`, `h`, `R`; `h = 0` is the class | `PartitionPolytope.arcCount`, `PartitionPolytope.twoCycles`, `PartitionPolytope.maxTwoCycles`, `PartitionPolytope.maxRest`, `PartitionPolytope.noOppositeArcs_iff` |
| Section 1, `h(v) ≤ d(v)`; pairings; largest pairings have `h(v)` pairs at `v` | `PartitionPolytope.twoCycles_le_outDegree`, `PartitionPolytope.IsPairing`, `PartitionPolytope.pairsAt`, `PartitionPolytope.IsPairing.pairsAt_le`, `PartitionPolytope.exists_pairing`, `PartitionPolytope.pairsAt_eq_of_largest` |
| Section 1, the remark: arithmetic of the comparisons with the bounds of the literature | `PartitionPolytope.source_bound_iff`, `PartitionPolytope.source_bound`, `PartitionPolytope.copies_bound` |
| Section 1, balanced, cycles of layers, distinct representatives | `PartitionPolytope.Balanced`, `PartitionPolytope.Cyc`, `PartitionPolytope.IsSDR` |
| Section 2, exchange, its difference graph, the shape | `PartitionPolytope.Move`, `PartitionPolytope.move_iff`, `PartitionPolytope.Move.shape_eq`, `PartitionPolytope.exchangeGraph` |
| Section 2, the paragraph after `lem:peel`: `s` rounds | `PartitionPolytope.exists_layers`, `PartitionPolytope.shape_comp_perm` |
| Section 2, reached in `t` steps | `PartitionPolytope.Reach` |
| Section 3, cyclic on a set; representatives of one layer | `PartitionPolytope.eq_one_or_isCycle`, `PartitionPolytope.IsTransversal`, `PartitionPolytope.isTransversal_repSet` |
| Section 3, link; its layers differ | `PartitionPolytope.Link`, `PartitionPolytope.Link.layer_ne` |
| Section 4, cycles of one layer do not meet | `PartitionPolytope.Cyc.eq_of_meet` |
| Section 4, cycles that meet; the two links; the claim in `lem:triple` | `PartitionPolytope.Meets`, `PartitionPolytope.Tree`, `PartitionPolytope.free_of_not_tree`, `PartitionPolytope.meets_of_not_tree` |
| Proof of `thm:three`: order of the layers, products of layers | `PartitionPolytope.prod_eq`, `PartitionPolytope.balanced_mul`, `PartitionPolytope.IsTransversal.mul` |
| Section 5, the induction | `PartitionPolytope.exists_walk` |
| Section 6, the example for `thm:rest` | `PartitionPolytope.rest_weaker` |

## Outside the Lean project

The arithmetic of the comparisons in the remark on known results is in Lean (table above); the rest of the remark
is listed here.

### Cited from the literature
* The published results in the remark on known results (Section 1): the bound `κ₁ + κ₂` of Borgwardt (cited, not read;
  after its abstract and the source), the sum of the two largest out-degrees (Borgwardt and Viss, Lemma 4),
  `κ₁ + ⌈κ₂/2⌉ ≤ ⌈3κ₁/2⌉` (Theorem 1.1 of Borgwardt, Dvořák, Frederickson, Nix and Yoo); the diameter `2` of Birkhoff
  polytopes (Balinski and Russakoff; cited, not read; as reported in the source); the diameter `5` of `PP(3,3,3,3,3,3)`
  (Lemma 3.4 of the source); Proposition 2.1, Lemma 2.2, Corollary 2.3, Lemmas 2.5 and 3.1 of the source; the result of
  Klee and Witzgall on the edges of the polytope (cited, not read; as reported in the source).
* The statements of the two unreviewed texts of the collection Graph-Theory-LLM-Proofs quoted in the remark.

### Reading of the source
* That the pair used for Lemma 3.4 of the source consists of 2-cycles, and that the pairs of its Lemma 3.3 are
  built from disjoint 2-cycles, with one 3-cycle for odd `n`.
* That the first unreviewed text, read as stated, contains `thm:main` for at most four active clusters, and that
  the class of copies of the second overlaps with ours without 2-cycles; the transposition in `lem:linked`(b) is
  taken from the proof of Lemma 3.1 of the source.
* The attributions of the steps of the proof (remark on known results): `lem:poly` to Klee and Witzgall, the first sentence
  of `lem:words` to Proposition 2.1 of the source, the first part of `lem:peel` to its Lemma 2.2 and Corollary 2.3 (which it
  traces to Borgwardt and to Borgwardt et al., Path odd-covers of graphs; neither read), `lem:linked`(a) to its Lemma 2.5,
  `cor:layers`(a) to its Lemma 3.1, and `lem:half` to its Theorem 1.1 for `κ₂ = κ₁`.

### Argued in the note
* That `c = 0` is impossible in Conjecture 1.3, since `PP(3,3,3,3,3,3)` has diameter `5` by Lemma 3.4 of the source (remark on
  known results).

### Scope
* Conjecture 1.3, or a bound `⌈4κ₁/3⌉ + c` for all pairs, is the next question.
* A bound of the conjectured form from `thm:rest` for unbounded `h`, which difference graphs decompose into layers
  with distinct representatives as in `thm:three`, and the sharpness of `thm:main` for `κ₁ ≥ 2` are further
  questions.

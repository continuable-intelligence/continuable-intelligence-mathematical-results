# The diameter of partition polytopes: coefficient 4/3 up to an arbitrarily small excess

This Lean project accompanies the note "The diameter of partition polytopes: coefficient 4/3 up to an
arbitrarily small excess" by SOTA PROJECT. The question is Conjecture 1.3 of S. Borgwardt,
Z. Dvorak, B. Frederickson, A. Nix and Y. Yoo, [arXiv:2507.12748v2](https://arxiv.org/abs/2507.12748v2).

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`. The entry
point is `PartitionDiameter.lean`. The main theorems are `PartitionPolytope.main_diameter`, of type
`PartitionPolytope.StatementDiameter`, and `PartitionPolytope.main_asymptotic`, of type
`PartitionPolytope.StatementAsymptotic`.

## Modules

* `Definitions`, `Polytope`, `Statement`: exchanges, the polytope, its vertices and edges, the statements
* `Cycles`, `Reach`, `Merge`, `Representatives`, `Layers`: merging of cycles, two and three layers
* `Peel`, `Main`, `Extras`: one layer by Hall's theorem, pairs without opposite arcs, `⌈3κ/2⌉` for all pairs
* `Load`: the load lemma, Hall's theorem with capacities, long cycles
* `Girth`, `Stage`, `Labels`, `Block`, `Heavy`: one block of layers in the case of many large clusters
* `Steps`, `Group`, `Bounded`: identical layers, a bounded number of clusters
* `Bins`, `Full`, `Diameter`: merging of small clusters, the bound for all pairs, the real polytopes
* `Bridge`: the lemma on identical layers and the girth hypothesis in their printed forms
* `Relations`, `Sanity`: relations between the statements, instances

## Formal scope

The partitions are functions `p : Fin m → Fin n` with equal `shape`s; empty clusters and any order of the
sizes are allowed. `exchangeGraph` is the graph of cyclic exchanges; on the partitions of one shape it is the
graph of the partition polytope (`PartitionPolytope.edge_iff`), and walks of both are the same length by
length (`PartitionPolytope.edgeWalk_iff`). "Distance at most `t`" is a walk of length at most `t`, so
connectivity is a part of the conclusions.

1. `StatementDiameter`: for every `ε > 0` there is `c : ℕ` such that any two extreme points of any
   `partitionPolytope (Fin m) κ` are joined by an `EdgeWalk` of at most `(4/3 + ε) κ₁ + c` edges, with
   `κ₁ = univ.sup κ`; `c` precedes `m`, `n`, `κ`. An edge is a nondegenerate segment between two extreme
   points that is an extreme set. The polytope is empty unless the sizes sum to `m`
   (`PartitionPolytope.nonempty_iff`).
2. `StatementAsymptotic`: the same for walks of exchanges between two partitions of one shape, with
   `maxOutDegree`, the largest out-degree of the clustering difference graph, loops suppressed, in the
   place of `κ₁`. It is stronger pair by pair and equivalent as a sentence
   (`PartitionPolytope.asymptotic_iff_diameter`): one theorem in two forms.

`Statement` and `StatementOutDegree` in the module `Definitions`, and `main`, `main_outDegree` in the module
`Main`, concern pairs without opposite arcs. They are not statements of this note; the modules are shared
with the project of the note on those pairs. The intended axiom bound for all declarations allows only
`propext`, `Classical.choice` and `Quot.sound`. `PartitionPolytope.Sanity.two_vertices` and
`PartitionPolytope.Sanity.two_partitions` are models of the hypotheses.

| Note | Lean declarations |
| --- | --- |
| `thm:diam` | `PartitionPolytope.main_diameter` |
| `thm:out` | `PartitionPolytope.main_asymptotic` (large clusters: `PartitionPolytope.exists_within_large`) |
| `cor:main` | (a) `PartitionPolytope.main_seventeen_twelfths`; (b) `PartitionPolytope.main_eventually` |
| `thm:bounded` | `PartitionPolytope.exists_within_bounded` |
| `thm:heavy` | `PartitionPolytope.main_heavy_explicit` |
| `thm:girth` | `PartitionPolytope.exists_walk_girth`, `PartitionPolytope.noShort_of_cycles` |
| `prop:forms` | (a) `PartitionPolytope.asymptotic_iff_diameter`; (b) `PartitionPolytope.statementDiameter_of_conjecture`; (c) `PartitionPolytope.bound_of_sixth_le` |
| `lem:poly` | `PartitionPolytope.partitionPolytope_eq_convexHull`, `PartitionPolytope.extremePoints_partitionPolytope`, `PartitionPolytope.edge_iff`, `PartitionPolytope.edgeWalk_iff` |
| `lem:words` | `PartitionPolytope.Reach.one`, `PartitionPolytope.Reach.mul` |
| `lem:transfer` | (a) `PartitionPolytope.Within.extend`; (b) `PartitionPolytope.Within.step`; (c) `PartitionPolytope.Within.lift` |
| `lem:layers` | `PartitionPolytope.exists_layerPerms`; one layer `PartitionPolytope.exists_cluster_perm`, `PartitionPolytope.exists_layer` |
| `lem:merge` | `PartitionPolytope.isCycleOn_inv_mul`, `PartitionPolytope.IsTransversal.exists_cycle` |
| `cor:one` | `PartitionPolytope.reach_one_layer` |
| `lem:two` | `PartitionPolytope.reach_two_layers`; the algebra `PartitionPolytope.reach_two_linked`; the links `PartitionPolytope.IsSDR.exists_link` |
| `lem:half` | `PartitionPolytope.exists_walk_threeHalves` |
| `lem:load` | `PartitionPolytope.exists_walk_load`; the factorization `PartitionPolytope.reach_load` |
| `lem:hall` | `PartitionPolytope.exists_representatives` |
| `lem:labels` | `PartitionPolytope.exists_labels`; the intermediate value `PartitionPolytope.exists_small` |
| `lem:hosts` | `PartitionPolytope.exists_hosts`; one exchange of hosts `PartitionPolytope.NoShort.exchange` |
| `prop:block` | `PartitionPolytope.exists_block`; two phases `PartitionPolytope.exists_walk_stage` |
| `lem:group` | `PartitionPolytope.Frame.group`, `PartitionPolytope.Frame.layers`, `PartitionPolytope.group_layers` |
| `lem:size` | `PartitionPolytope.exists_groupSize` |
| `lem:bins` | `PartitionPolytope.exists_bins`, `PartitionPolytope.exists_packing` |
| `lem:inside` | `PartitionPolytope.outDegree_bins` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, shape, polytope, incidence matrix, largest cluster | `PartitionPolytope.shape`, `PartitionPolytope.partitionPolytope`, `PartitionPolytope.incidence`, `PartitionPolytope.maxSize` |
| Section 1, out-degrees, `Δ ≤ κ₁` | `PartitionPolytope.outDegree`, `PartitionPolytope.maxOutDegree`, `PartitionPolytope.maxOutDegree_le_maxSize` |
| Section 1, distance, diameter | `PartitionPolytope.EdgeWalk`, `PartitionPolytope.Within` |
| Section 1, all sizes in the conjecture | `PartitionPolytope.ConjectureAllShapes` |
| Section 2, balanced, exchange; a cycle on a set | `PartitionPolytope.Balanced`, `PartitionPolytope.Move`, `PartitionPolytope.eq_one_or_isCycle` |
| Section 2, the layers as permutations of the items | `PartitionPolytope.exists_layers` |
| Section 3, arcs, no short closed walks | `PartitionPolytope.Arc`, `PartitionPolytope.NoShort` |
| Section 4, layers with four identities, the labels, the graphs of the phases | `PartitionPolytope.hat`, `PartitionPolytope.labY`, `PartitionPolytope.FirstArc`, `PartitionPolytope.SecondArc` |
| Section 5, the two halves | `PartitionPolytope.Frame.step₁`, `PartitionPolytope.Frame.step₂` |
| Section 6, sizes of bins; deletion of unmoved items | `PartitionPolytope.shape_comp`, `PartitionPolytope.within_of_moved`, `PartitionPolytope.shape_moved` |

In `Labels` and `Block` the label values are `Bool`, `true` for `1`. In `exists_groupSize` the case of at
most one cycle is included; `exists_hosts` is stated for arbitrary tokens, hosts and degrees, and
`exists_block` applies it with `D = B = b + 4`.

## Outside the Lean project

### Cited from the literature
* The published results in the remark on known results (Section 1): the bound `κ₁ + κ₂` of Borgwardt (cited, not read;
  after its abstract and Borgwardt, Dvořák, Frederickson, Nix and Yoo) and `κ₁ + ⌈κ₂/2⌉` (Theorem 1.1 of Borgwardt,
  Dvořák, Frederickson, Nix and Yoo); the lower bound `⌈4κ₁/3⌉` for equal sizes and even `n ≥ 4` and `⌈4nκ₁/(3n+1)⌉`
  for odd `n` (their Lemma 3.3); the diameter `5` of `PP(3,3,3,3,3,3)` (their Lemma 3.4); the diameter `2` of Birkhoff
  polytopes (Balinski and Russakoff; cited, not read; as reported by the same authors); Proposition 2.1 and Lemmas 2.2,
  2.5 and 3.1 of the same authors; the result of Klee and Witzgall on the edges of the polytope (cited, not read; as
  reported by the same authors).
* The statements of the two unreviewed texts of the collection Graph-Theory-LLM-Proofs quoted in the remark.
* The bound `⌈4Δ/3⌉` for pairs whose difference graph has no two opposite arcs: our earlier work [SO], proved in
  its own Lean project.

### Reading of the source
* That the idea of `lem:group` (identical layers routed in two halves) is taken from the unreviewed text (remark on known
  results).
* The attributions of the steps (remark on known results): `lem:poly` to Klee and Witzgall, `lem:words` to Proposition 2.1
  of Borgwardt, Dvořák, Frederickson, Nix and Yoo, `lem:layers` to their Lemma 2.2 (which they trace to Borgwardt and to
  Borgwardt et al., Path odd-covers of graphs; neither read), `lem:merge` in the form of `cor:one` to their Lemma 2.5, `lem:two`
  to their Lemma 3.1, and `lem:half` to their Theorem 1.1 for `κ₂ = κ₁`.

### Argued in the note
* The comparisons in the remark on known results: that the published bound `κ₁ + ⌈κ₂/2⌉` is the better one when `κ₂` is a
  smaller proportion of `κ₁` than `2/3`; that the bound of the unreviewed text is stronger than `thm:bounded` for fixed `n`
  and that `thm:diam` adds the uniformity in `n`; that neither the statement of [SO] nor `thm:out` contains the other.
* The consequences drawn there from the cited results: by Lemma 3.3 of the same authors no coefficient smaller than `4/3` is
  possible for all `n` and sizes, by their Lemma 3.4 `c ≥ 1` is necessary in the conjecture, and the bound of the unreviewed
  text is `(4/3 + o(1)) κ₁` for `n² = o(κ₁)`.

### Scope
* Conjecture 1.3, that is, the coefficient exactly `4/3` with an absolute constant, is the next question.
* An explicit value of `c(ε)` and bounds in terms of `κ₂` are further questions.

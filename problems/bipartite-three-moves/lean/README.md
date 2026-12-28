# Routes of at most three moves on bipartite independent-set polytopes

This Lean project accompanies the note "Routes of at most three moves on bipartite independent-set polytopes" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The toolchain is pinned in
`lean-toolchain` and the dependencies in `lake-manifest.json`.

## Modules

* `BipartiteThreeMoves.Statement`: definitions, the tests, the executable decision, the three statements
* `BipartiteThreeMoves.Basic`: reachability, upper sets, lazy steps, complements
* `BipartiteThreeMoves.Routes`: feasible sets from routes and routes from feasible sets
* `BipartiteThreeMoves.Greatest`: union closure and the greatest feasible sets
* `BipartiteThreeMoves.Main`: the eight patterns of steps and the criterion
* `BipartiteThreeMoves.Decision`: correctness and declared round count of `decideThree`
* `BipartiteThreeMoves.Sanity`: pairs at distance exactly three on the path with five vertices, models of the hypotheses
* `BipartiteThreeMoves.Anchors`: the last clause of the feasibility conditions: it holds if `P \ Q` is not empty and cannot be dropped in general
* `BipartiteThreeMoves.Polytope`: the edge graph of the real polytope

## Formal scope

`G` is a simple graph on a finite type `V` (the empty type included) and `R` is a `Finset V`. The hypothesis
`G.IsBipartiteWith Rᶜ R` says that every edge has exactly one end in `R`; every choice of the classes is admitted and
`R` is an input of the procedure. Independent sets are mathlib's `IsIndepSet`, the empty set included. `skeleton G` joins
`I` and `J` when the graph induced by the symmetric difference is connected, hence nonempty; `RouteWithin G 3 I J` is a
walk of length at most three.

1. `Statement`: `RouteWithin G 3 I J` if and only if `Criterion G R (I ∆ R) (J ∆ R)`. The criterion contains no
   quantifier over sets; it quantifies over two anchors.
2. `StatementGreatest`: for upper `P`, `Q` and anchors `u`, `w` the families `Roof` and `Zigzag` are closed under the union
   of two members; if a family is not empty, the result of `|V|` deletion rounds is its greatest element; the result is
   unchanged by one more round. Bipartiteness is not used.
3. `StatementDecision`: the Boolean of `decideThree` is `true` if and only if `RouteWithin G 3 I J`, and its second component
   is at most `46 * |V| ^ 4`. The second component is the declared number of rounds, each growth charged once. It is a separate
   expression: no type ties it to an evaluation of the Boolean.

Hypotheses other than the subjects of the statements do not occur; `Sanity.main_witness`, `Sanity.greatest_witness`,
`Sanity.decision_witness` are models. The intended axiom bound for all declarations allows only
`propext`, `Classical.choice` and `Quot.sound`.

| Note | Lean declarations |
| --- | --- |
| `thm:criterion` | `BipartiteThreeMoves.main`, `BipartiteThreeMoves.three_iff` |
| `thm:greatest` | `BipartiteThreeMoves.greatest` |
| `thm:decision` | `BipartiteThreeMoves.decision` |
| `cor:polytope` | `BipartiteThreeMoves.Polytope.skeletonIso`, `BipartiteThreeMoves.Polytope.vertexOf`, `BipartiteThreeMoves.Polytope.criterion_polytope` |
| `prop:path` (a), (b) | `BipartiteThreeMoves.Sanity.distance_incomparable`, `BipartiteThreeMoves.Sanity.distance_comparable` |
| `prop:path` (c) | `BipartiteThreeMoves.Sanity.roof_model_path`, `BipartiteThreeMoves.Sanity.zigzag_model_path`, `BipartiteThreeMoves.Sanity.largest_nonempty` |
| `lem:flip` (a) | `BipartiteThreeMoves.flip_isUp`, `BipartiteThreeMoves.flip_diff` |
| `lem:flip` (b), (c), (d) | `BipartiteThreeMoves.no_cross`, `BipartiteThreeMoves.step_iff`, `BipartiteThreeMoves.route_iff` |
| `lem:compl` | `BipartiteThreeMoves.isUp_compl`, `BipartiteThreeMoves.up_compl`, `BipartiteThreeMoves.intervalTest_compl` |
| `lem:add` | `BipartiteThreeMoves.IsUp.add` |
| `lem:exit` | `BipartiteThreeMoves.exit_up`, `BipartiteThreeMoves.exit_down` |
| `lem:interval` | `BipartiteThreeMoves.interval_of_up` (a), `BipartiteThreeMoves.three_of_interval` (b) |
| `lem:roof` | `BipartiteThreeMoves.roof_of_up` (a), `BipartiteThreeMoves.three_of_roof` (b) |
| `lem:zigzag` | `BipartiteThreeMoves.zigzag_of_up` (a), `BipartiteThreeMoves.three_of_zigzag` (b) |
| `lem:fixed` | `BipartiteThreeMoves.iterate_fixed`, `BipartiteThreeMoves.fixed_subset_iterate` |
| `lem:grow` | `BipartiteThreeMoves.Roof.fixed`, `BipartiteThreeMoves.Roof.grow`, `BipartiteThreeMoves.Zigzag.fixed`, `BipartiteThreeMoves.Zigzag.grow` |
| `prop:base` | `BipartiteThreeMoves.Anchors.graph`, `BipartiteThreeMoves.Anchors.empty_up`, `BipartiteThreeMoves.Anchors.full_up`, `BipartiteThreeMoves.Anchors.singletons`, `BipartiteThreeMoves.Anchors.union_fails` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, adjacency, distance | `BipartiteThreeMoves.skeleton`, `BipartiteThreeMoves.RouteWithin`, `BipartiteThreeMoves.Sanity.Distance` |
| Section 1, upper sets, `C_X(S)`, `b` | `BipartiteThreeMoves.IsUp`, `BipartiteThreeMoves.reach`, `BipartiteThreeMoves.base` |
| Section 1, interval test | `BipartiteThreeMoves.IntervalTest` |
| Section 1, roof | `BipartiteThreeMoves.Roof`, `BipartiteThreeMoves.roofRound`, `BipartiteThreeMoves.roofLargest`, `BipartiteThreeMoves.RoofTest` |
| Section 1, zigzag | `BipartiteThreeMoves.upPart`, `BipartiteThreeMoves.downPart`, `BipartiteThreeMoves.core`, `BipartiteThreeMoves.Zigzag`, `BipartiteThreeMoves.zigzagRound`, `BipartiteThreeMoves.zigzagLargest`, `BipartiteThreeMoves.ZigzagTest` |
| Section 1, the procedure and its count | `BipartiteThreeMoves.settle`, `BipartiteThreeMoves.reachRun`, `BipartiteThreeMoves.linkedRun`, `BipartiteThreeMoves.intervalRun`, `BipartiteThreeMoves.roofRun`, `BipartiteThreeMoves.zigzagRun`, `BipartiteThreeMoves.decideThree` |
| Section 2, unions, intersections, lazy steps, lazy routes | `BipartiteThreeMoves.IsUp.union`, `BipartiteThreeMoves.IsUp.inter`, `BipartiteThreeMoves.Up`, `BipartiteThreeMoves.up_refl`, `BipartiteThreeMoves.Three` |
| Section 4, monotone rounds that only delete, the set `b` | `BipartiteThreeMoves.reach_mono`, `BipartiteThreeMoves.roofRound_subset`, `BipartiteThreeMoves.zigzagRound_subset`, `BipartiteThreeMoves.roofRound_mono`, `BipartiteThreeMoves.zigzagRound_mono`, `BipartiteThreeMoves.Roof.base_subset`, `BipartiteThreeMoves.Zigzag.base_subset` |
| Section 4, the clauses cannot be dropped | `BipartiteThreeMoves.Anchors.not_supClosed`, `BipartiteThreeMoves.Anchors.graph_bipartite` |
| Section 4, the clauses hold if `B` is not empty | `BipartiteThreeMoves.Anchors.base_nonempty`, `BipartiteThreeMoves.Anchors.clause_automatic` |
| Section 5, backwards and complements | `BipartiteThreeMoves.Three.symm`, `BipartiteThreeMoves.Three.of_compl`, `BipartiteThreeMoves.criterion_of_zigzag` |
| Section 5, growth and count | `BipartiteThreeMoves.reachRun_fst`, `BipartiteThreeMoves.settle_fst`, `BipartiteThreeMoves.decideThree_snd` |
| Section 5, the bounds on the path | `BipartiteThreeMoves.Sanity.weight_step`, `BipartiteThreeMoves.Sanity.size_step` |

## Outside the Lean project

### Cited from the literature
* The results quoted in the remark of Section 1: Theorems 6, 29, 30, Observations 4, 5, 27 and Section 4.4 of Cardinal, Mann,
  A. Suzuki, T. Suzuki, Tamura and Zhou; Theorems 23(i), 27 and Remark 13 of Lee; Stanley's transfer between chain and order
  polytopes (cited, not read; through [SO] and Remark 13 of Lee); the edge criterion of Ikebe and Tamura and of Hibi and Li
  (cited, not read; as reported by Lee); Proposition 16 of Aliniaeifard, Benedetti, Bergeron, Li and Saliola; the theorem of
  Chvátal on adjacency (cited, not read; as Theorem 1 of Cardinal et al.) (Section 1).
* Distance at most two on bipartite graphs, from our earlier work [SO] ("Two moves on bipartite independent-set polytopes"),
  proved in its own Lean project (remark of Section 1).

### Reading of the source
* The readings in the remark of Section 1: the complexity on bipartite and distance-hereditary graphs is stated as open in the
  source; Theorem 30 of the source also gives the distances of Proposition 5(a), (b); Observation 27 of the source is the
  comparability of adjacent upper sets in these coordinates; the attribution of the edge criterion as reported by Lee; and what is
  taken from our earlier work [SO] ("Two moves on bipartite independent-set polytopes") (the coordinates, the interval test, the deletion
  operator with its greatest fixed set, the Lean treatment of the real polytope), length three being the part added here.

### Scope
* Every threshold above three, the threshold as part of the input, distance-hereditary graphs, and hardness are the next questions.
* A route as output of the procedure is the next step.
* A bound on elementary operations, on the cost of a round or of the set operations between rounds, or on storage is the next
  question.
* Whether each of the three kinds of test is needed is the next question.

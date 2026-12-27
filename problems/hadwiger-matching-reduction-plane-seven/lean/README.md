# Lean projects

The folder holds two Lake projects; each builds alone and depends only on Lean and mathlib.

* `HadwigerAndPlane/`: the statement of the two questions (`Statement`), Hadwiger's conjecture for
  `t ≥ 7` through graphs of independence number two, Cayley complements of sum-free sets over
  `F₂`, the hole graphs of the OpenAI construction, and a proper seven-colouring of the plane.
* `HadwigerNelsonSeven/`: the chromatic number of the plane: weak measurable colourings, palettes,
  the palette transfer, the realized annulus, the three-label annulus law and list certificates.

## Build

```sh
cd HadwigerAndPlane && lake exe cache get && lake build
cd ../HadwigerNelsonSeven && lake exe cache get && lake build
```

Lean `v4.33.1`; mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`, pinned in each
`lake-manifest.json`. Both lakefiles set `warningAsError = true` and the mathlib linter set.

## Entry points

* `HadwigerAndPlane/HadwigerAndPlane.lean` imports every module of the project; the statement is
  `HadwigerAndPlane.Statement` in `HadwigerAndPlane/Statement.lean`.
* `HadwigerNelsonSeven/HadwigerNelsonSeven.lean` imports every module of the project; the statement
  of the plane question is `HadwigerNelsonSeven.Statement` in `HadwigerNelsonSeven/Statement.lean`.

## Formal scope

* `HasCliqueMinor G t`: `t` pairwise disjoint vertex sets of `G`, each inducing a connected
  subgraph, with an edge of `G` between any two of them. `hadwigerNumber G` is the largest such `t`.
* `IsTouchingMatching G M`: `M` is a set of pairwise disjoint edges of `G` with an edge of `G`
  between any two of its members; `connectedMatchingNumber G` (written `cm(G)`) is its largest size.
* `HadwigerFromSeven`: for every `t ≥ 7`, every finite simple graph with no `K_t` minor is
  `(t - 1)`-colourable (mathlib's `Colorable`).
* `Plane` is `EuclideanSpace ℝ (Fin 2)`; `IsProperColouring c` for `c : Plane → Fin k` says that
  points at distance `1` get different colours (no regularity is imposed).
* `PlaneChromaticSeven`: no proper colouring with `6` colours and a proper colouring with `7`.
  `Statement` is `¬ HadwigerFromSeven ∧ PlaneChromaticSeven`.
* `IsHole a T U u i j`: the hole relation of the OpenAI preprint over `F₂` (witnesses `l_i`, `l_j` with
  `U_i l_i = U_j l_j`, `u_j ∘ U_i = a + T l_i`, `u_i ∘ U_j = a + T l_j`, `a l_i + a l_j = 1`);
  `holeGraph o` joins two distinct positions of a list `o` unless their elements form a hole.
* `rawSupersatAt`: the raw supersaturation inequality of the preprint at one `N`: every
  probability law on pairs with marginals at most `M μ` and density at most `2^(D N) μ ⊗ μ` has
  four-cross-hole probability at least `2^(-100 g N)`.
* `SparseTouchingFamily`: graphs of every large order `m` with `α ≤ 2` and `cm < m / 100`;
  `HoleSparseFamily` is the same for position graphs; `CounterexampleFamily` adds
  `h(G) < 26m/75 + 2/3 < m/2 ≤ χ(G)`.
* `capGraph S`: for `S` in an `F₂`-vector space `V`, distinct `x, y` are adjacent iff `x + y ∉ S`
  (the complement of the Cayley graph of `S`). A sum-free set has `x + y ∉ S` for all `x, y ∈ S`.
* `capPlanes S d e`: the base points `a` with `a, a + d, a + e, a + d + e ∈ S`; the pairs `{x, x + d}`
  and `{y, y + e}` fail to touch in `capGraph S` iff `x + y ∈ capPlanes S d e`.
* `CharDichotomy`: for one character of the tested entries on a cell pair, either its phase vanishes
  there or its coefficient matrix splits into a low-rank part and parts frozen on the cells.
* `IsWeakMeasurableColouring c`: Definition 1.2 of the OpenAI preprint on the plane: `c` is
  almost everywhere measurable and `∑_i ∫_{B(0,R)} ∫ 1_{A_i}(x) 1_{A_i}(x + u(t)) dt dx = 0` for
  every `R > 0`.
* `IsPaletteFamily c x D`: `D i` is the essential union of the supports `{b_i > 0}` of the circle
  traces `b` at the centre `x`; `PaletteBoundSix`: at every centre of every weak measurable
  six-colouring almost every palette has at most two labels.
* `D7ArcColouring`: no pair of close centres carries the arc data of palette transport, for every
  measurable weak six-colouring and every palette family with the known relations.
* `circleSum x p = x + u(p₀) + u(p₁)` with `u(t) = (cos t, sin t)`.
* `TLA`: for every measurable weak six-colouring, every point `y0` and every triple `T`, the share
  of `T` in the unit annulus `{q : |dist(q, y0) - 1| ≤ ρ}` does not tend to `1` as `ρ → 0+`.
* `M1Realized`: for every measurable weak six-colouring and every measurable palette family with
  (5.2) at every centre, no triple of labels is realized on a set of directions of positive measure.
* `ListCert T0`: a finite set `V` of points such that every colouring with `6` colours, proper on the
  unit pairs of `V`, puts a point of `V` on the unit circle about the origin outside `T0`.
* `cubeRe v`, `cubeIm v`: the real and imaginary parts of `(v₀ + i v₁)³`; `circleSide v` says that the cube
  lies in the open upper half-plane or on the positive real axis.
* `IsCircleTwoColouring col a b`: `col` takes only the values `a`, `b` on the unit circle and differs on
  its unit pairs.
* `brickColour`: the colour `i + 5j mod 7` of the brick `(i, j)` of rows of height `3/5` and bricks
  of width `4/5`, row `j` shifted by `8j/25`.

## Numbered statements

The labels are those of the note; the third column names the declarations and their project.

| Statement | What it says | Lean declarations |
|---|---|---|
| Lemma 1 | A `K_h` minor gives `3h ≤ m + 4 cm(G) + 2` | `three_mul_le_of_hasCliqueMinor`, `HasCliqueMinor`, `IsTouchingMatching`, `connectedMatchingNumber` (HadwigerAndPlane) |
| Lemma 2 | `α(G) ≤ 2` and a `k`-colouring give `m ≤ 2k` | `card_le_two_mul_of_colorable` (HadwigerAndPlane) |
| Theorem 3 | One graph with `α(G) ≤ 2` and `8 cm(G) + 4 < m` refutes Hadwiger's conjecture at `t = χ(G) ≥ 7` | `not_hadwigerFromSeven_of_cm`, `not_hadwigerFromSeven_of_one`, `not_hadwigerFromSeven_of_graph`, `hadwigerNumber`, `HadwigerFromSeven` (HadwigerAndPlane) |
| Proposition 4 | At `α(G) ≤ 2`: `m ≤ 2c(c+1) + 2`; with `4c + 3 ≤ m` every clique has at most `c` vertices and `m ≤ c(c+1)`; with `8c + 4 < m` also `m ≥ 69`, `c ≥ 8` | `card_le_two_mul_cm_mul_succ`, `le_card_of_cm_lt`, `card_le_cm_of_isClique_of_partners`, `le_cm_of_two_mul_le_card_clique`, `card_le_cm_of_isClique_of_room`, `isClique_of_nonAdj`, `card_nonAdj_le`, `card_le_cm_of_isClique`, `cliqueNum_le_cm`, `cliqueNum_le_cm_of_lt`, `exists_isClique_card_le_mul`, `card_le_cm_mul_cm_succ`, `le_card_and_le_cm_of_lt` (HadwigerAndPlane) |
| Proposition 5 | A matching certificate gives `m ≤ 8 cm(G) + 2` | `card_le_eight_mul_cm_add_two_of_matching` (HadwigerAndPlane) |
| Theorem 6 | Hole relations of a symmetric form are triangle-free; position graphs have `α ≤ 2` | `IsHole`, `isHole_parity`, `holeGraph`, `indepNum_holeGraph_le_two` (HadwigerAndPlane) |
| Theorem 7 | Raw supersaturation at one scale gives sparse position graphs; raw supersaturation at all scales gives the conditional refutation through a chain of checked implications, not a single theorem | `rawSupersatAt`, `exists_cm_lt_of_rawSupersatAt`, `exists_cm_lt_of_rawSupersat_holeData`, `holeSparseFamily_of_rawSupersat`, `HoleSparseFamily`, `sparseTouchingFamily_of_holes`, `SparseTouchingFamily`, `counterexampleFamily_of_sparse`, `CounterexampleFamily`, `not_hadwigerFromSeven_of_family` (HadwigerAndPlane) |
| Proposition 8 | Collision lemmas: integration, cell agreement, leaf min-entropy, quotient rank | `collision_assembly_integrated`, `cell_hcell_of_bilinear`, `CharDichotomy`, `leaf_minentropy_tuple`, `linearIndependent_mkQ_of_le`, `finrank_sup_span_of_indep_mkQ` (HadwigerAndPlane) |
| Theorem 9 | Laws of the Cayley complements of sum-free sets over `F₂`; `S` and subgroups avoiding `S` are cliques of `Γ_S`, and `n ≥ 3` with `|S| ≥ 2^(n−3)` gives `2ⁿ ≤ 8 cm` | `capGraph`, `indepNum_capGraph_le_two`, `card_le_cm_of_coset`, `card_le_cm_of_sumAvoid`, `card_le_two_mul_cm_of_cap`, `sum_card_filter_add_mem`, `card_le_eight_mul_cm_add_two_of_small`, `isClique_capGraph_self`, `isClique_capGraph_of_avoid`, `card_le_cm_capGraph`, `two_pow_le_eight_mul_cm_of_card`, `card_lt_of_eight_mul_cm_add_four_lt`, `exists_mem_of_eight_mul_cm_add_four_lt` (HadwigerAndPlane) |
| Theorem 10 | Quadric, odd-weight and threshold classes satisfy `2ⁿ ≤ 4 cm`; the greedy law and the codimension-three law give `2ⁿ ≤ 8 cm`; translation-invariant holes reduce to these graphs | `card_le_four_mul_cm_of_quadric`, `two_pow_le_four_mul_cm_of_odd`, `two_pow_le_four_mul_cm_of_weight`, `le_weight_of_threshold_subset`, `two_pow_le_four_mul_cm_of_threshold_subset`, `capPlanes`, `sum_card_capPlanes`, `le_cm_of_directions`, `two_pow_le_eight_mul_cm_of_sq_le`, `two_pow_le_eight_mul_cm_of_weight`, `two_pow_le_eight_mul_cm_of_threshold_subset`, `cm_le_of_equiv`, `cm_capGraph_le_holeGraph`, `two_pow_le_eight_mul_cm_holeGraph` (HadwigerAndPlane) |
| Theorem 11 | A proper seven-colouring of the plane; no proper two-colouring | `exists_properColouring_seven`, `brickColour`, `brickColour_proper`, `not_exists_properColouring_two`, `plane_iff_chromaticNumber`, `PlaneChromaticSeven`, `Statement`, `Plane`, `IsProperColouring` (HadwigerAndPlane) |
| Proposition 12 | A measurable proper colouring is a weak measurable colouring | `IsWeakMeasurableColouring`, `isWeakMeasurableColouring_of_proper` (HadwigerNelsonSeven) |
| Theorem 13 | The palette transfer: (5.2), density zero, (5.3), (5.7) | `IsWeakMeasurableColouring.exists_palette_transfer`, `ae_disjoint_palette_sixty` (HadwigerNelsonSeven) |
| Theorem 14 | The arc case of palette transport is the measurable six-colour question; its data are satisfiable | `D7ArcColouring`, `d7ArcColouring_iff`, `exists_arc_binary_data`, `palette_transport_arc_data_satisfiable` (HadwigerNelsonSeven) |
| Theorem 15 | A realized triple gives a unit annulus coloured outside it | `realizedAnnulus`, `ae_circle_avoids_of_realized`, `circleSum`, `volume_image_circleSum_le`, `exists_circleSum_near`, `realizedAnnulus_hyps_witness` (HadwigerNelsonSeven) |
| Theorem 16 | The three-label annulus law gives the realized palette bound | `TLA`, `M1Realized`, `m1Realized_of_tla`, `PaletteBoundSix`, `IsPaletteFamily` (HadwigerNelsonSeven) |
| Theorem 17 | List certificates: rigid motions, compactness, cores without proper four-colourings; the circle-parity law and the off-circle core | `ListCert`, `exists_listColouring_of_share`, `tla_of_listCert`, `tla_of_listCert_triple`, `m1Realized_of_listCert`, `exists_colouring_of_finite_lists`, `listCert_iff`, `tla_of_not_colourable`, `exists_circleTriple_of_not_tla`, `exists_proper_of_not_tla`, `not_fourColourable_of_listCert`, `exists_core_of_listCert`, `cube_neg_of_unit`, `circleSide_ne`, `exists_circlePair_colouring`, `not_fourColourable_offCircle_of_listCert`, `exists_offCore_of_listCert`, `col_ne_of_norm_sqrt_three` (HadwigerNelsonSeven) |
| Theorem 18 | Chords of the unit circle: `x = p + q` for a common unit neighbour `x ≠ 0`; every circle two-colouring separates `p`, `q` iff `‖p + q‖² ∈ {0, 3}`; independence of the two neighbours; the chain law; the half-neighbourhood reduction for pairs | `IsCircleTwoColouring`, `norm_add_sq_of_unit`, `eq_add_of_chord`, `forall_col_ne_iff`, `exists_circleTwoColouring_of_chord`, `exists_forced_of_chain`, `circleThree_of_halfNeighbour` (HadwigerNelsonSeven) |

The declarations `exists_properColouring_seven`, `statement_iff_chromaticNumber` and `Statement` of
`HadwigerNelsonSeven` restate Theorem 11 and the plane question in the second project.

## Modules

* Graphs: `Statement`, `Sanity`, `Family`, `FamilyReduce`, `TouchingDomination`,
  `TouchingMatchingLaw`, `CliqueMatching`, `CliqueGreedy`.
* Holes and the sample: `Holes`, `HoleData`, `SampleCount`, `Container`, `Supersaturation`,
  `Fingerprint`, `Entropy`, `TerminalCut`, `RawSupersat`.
* Frames, mixers and cut forms of the construction: `Peeling`, `Peel*`, `Frame*`, `RawFrame`,
  `ReferenceCap`, `Mixer*`, `ProfileCount`, `Cut*`.
* Collision lemmas: `Collision*`.
* Sum-free sets: `CapGraph`, `CapSumAvoid`, `CapWeight`, `CapCount`, `CapThresholdUnion`, `CapGreedy`,
  `CapWeightThree`, `CapHoleBridge`.
* The plane: `BrickSeven` (in both projects), and in `HadwigerNelsonSeven` the modules `Palette*`,
  `Trace*`, `Pair*`, `Arc*`, `Transport*`, `RealizedAnnulus*`, `ListCert*`, `CircleChordParity` and the local models
  `K2c*`, `OrbitSixCycle`, `TernaryAnnulus`.

## Outside the Lean projects

* Cited: OpenAI, *A counterexample to Hadwiger's conjecture* (preprint, 23 September 2026, openai/math),
  the main theorem and its corollary in Section 1, the minor bound stated there, and the construction
  of Sections 2 to 14;
  OpenAI, *The Euclidean plane is not five-colorable* (preprint, 23 September 2026, openai/math),
  Definition 1.2, Definition 5.1, Lemma 5.2, Corollary 5.4, Proposition 5.6.
* Cited, not read: H. Hadwiger, Vierteljschr. Naturforsch. Ges. Zürich 88 (1943) 133-142;
  Z. Dvořák, S. Norin and J. Turcotte, arXiv:2612.22338 (unrefereed preprint, 14 December 2026: every
  graph with no `K_7` minor is 7-colourable); S. Norin, arXiv:2612.26943 (unrefereed preprint, 16 December
  2026: `3t − 2` colours suffice with no `K_{t+1}` minor, i.e. `χ(G) ≤ 3 h(G) − 2`);
  N. Robertson, P. Seymour, R. Thomas, Combinatorica 13 (1993) 279-361; A. D. N. J. de Grey,
  Geombinatorics 28 (2018) 18-31, arXiv:1804.02385; the hexagonal seven-colouring of Hadwiger and
  Isbell, as described in Section 1 of the second OpenAI preprint; J. Fox, SIAM J. Discrete Math. 24 (2010)
  1313-1321; Chen and Deng, Graphs Combin. 41 (2025) 107, arXiv:2409.05920; N. G. de Bruijn and
  P. Erdős, Indag. Math. 13 (1951) 371-373.
* Argued in the note: the raw supersaturation assumption; the composition of Theorem 7(b), Theorem 6 and Theorem 3 at one `N`; the
  remark after Theorem 10 (Theorem 9(g) with Theorem 10(e)); the remarks on the next formulas.
* State of the question: the December 2026 preprints above give `t ≤ 7` true, some `t ≥ 7` false (OpenAI), and
  `χ(G) ≤ 3 h(G) − 2`; no Lean statement or declaration changes.
* Reading of the source: the Lean comparator statement `exists_counterexamples` of the OpenAI
  repository (commit 231fff3d8) implies `¬ HadwigerFromSeven` in our reading of its text; its code is
  not built, imported or run here.

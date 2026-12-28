# Lean projects

The folder holds two Lake projects; each builds alone and depends only on Lean and mathlib.

* `HadwigerAndPlane/`: the statement of the two questions (`Statement`), Hadwiger's conjecture for
  `t ≥ 7` through graphs of independence number two, Cayley complements of sum-free sets over
  `F₂` and their list graphs, the bound `2ⁿ ≤ 8 cm` for `3 ≤ n ≤ 17` and in the ranges of Theorem 13,
  the reduction to one class, laws of a witness, sets over the point base of a cap of `PG(5,4)`, counts of
  touching matchings, the hole graphs of the OpenAI construction, and a proper seven-colouring of the plane.
* `HadwigerNelsonSeven/`: the chromatic number of the plane: weak measurable colourings, palettes,
  the palette transfer, the realized annulus, the three-label annulus law, list certificates and
  circle two-colourings.

## Build

```sh
cd HadwigerAndPlane && lake exe cache get && lake build
cd ../HadwigerNelsonSeven && lake exe cache get && lake build
```

Lean `v4.33.1`; mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`, pinned in each
`lake-manifest.json`. Both lakefiles set `warningAsError = true` and the mathlib linter set. Some proofs
evaluate fixed finite objects in the kernel with `decide`.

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
* `SparseTouchingFamily` means graphs of arbitrarily large order `m` with `α ≤ 2` and `cm < m / 100`. For every lower bound `M` some order `m ≥ max M 5` suffices.
  `HoleSparseFamily` is the same for position graphs; `CounterexampleFamily` adds
  `h(G) < 26m/75 + 2/3 < m/2 ≤ χ(G)`.
* `capGraph S`: for `S` in an `F₂`-vector space `V`, distinct `x, y` are adjacent iff `x + y ∉ S`
  (the complement of the Cayley graph of `S`). A sum-free set has `x + y ∉ S` for all `x, y ∈ S`.
* `capPlanes S d e`: the base points `a` with `a, a + d, a + e, a + d + e ∈ S`; the pairs `{x, x + d}`
  and `{y, y + e}` fail to touch in `capGraph S` iff `x + y ∈ capPlanes S d e`.
* `capGraph.comap o`: the list graph of a list `o`; positions `p ≠ q` are adjacent iff `o p ≠ o q` and
  `o p + o q ∉ S`. `nonEdgeCap G`: the vectors `e_a + e_b` over the non-adjacent pairs of `G`.
* `CapBound n`: every sum-free `S` in an `F₂`-space of `2 ^ n` elements has `2 ^ n ≤ 8 cm (capGraph S)`.
* `IsEdgeClass`: a set of edges any two of which share a vertex or have no edge between them.
* `layeredDoubling U X`, `layerDoubling U X`, `twoLayer A B`: the layered constructions of the note.
* `fourLine ρ p`: the `F₄`-point `{0, p, ρp, p + ρp}` for `ρ` with `ρ (ρ x) = ρ x + x`; `pointBase ρ P` is
  `{0}` together with the points of `P`; `sectionCount ρ P f` counts `p ∈ P` with `f p = f (ρ p) = 0`;
  `fourHyperplane ρ f` is that subspace and `sectionCap` the section of `P` in it.
* `secantLineCount`, `vectorOrbit`, `planePointsOff`, `planeSolids`, `solidCount`, `solidPlanes`,
  `secantLinesIn`, `tangentsIn`: secant lines through a point, the points of a subspace off `P`, the solids
  through a plane and their counts, and the secant and tangent counts from a vector inside a subspace.
* `CapLawsTwentyTwo ρ P`: the section moments, at least two secants through every point off `P`, the
  excess law, the plane laws over the solids through a `ρ`-closed plane, and `1 ≤ |P ∩ O| ≤ 10` on every
  `ρ`-closed solid, for a `22`-cap of a space of `1024` vectors. `SolidProjectionLaws`: the laws of the
  projection from a vector.
* `capFlagLaw`, `capPairLaw`, `flagSolidMeasure`, `flagPairMeasure`: the flag rows, the pair rows and the
  fixed rational measure at `42` points; `LiftSystemThree`: the joint level-three lift system.
* `sevenCap`, `nineCap`, `capSeventeen`, `zeroDirections`, `cubicPoints`, `outerPoints`, `twistCover`: fixed sets
  and the direction sets of the counting laws.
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

The labels are those of the note; the third column names the main declarations and their project.

| Statement | What it says | Lean declarations |
|---|---|---|
| Lemma 1 | A `K_h` minor gives `3h ≤ m + 4 cm(G) + 2` | `three_mul_le_of_hasCliqueMinor`, `HasCliqueMinor`, `IsTouchingMatching`, `connectedMatchingNumber` (HadwigerAndPlane) |
| Lemma 2 | `α(G) ≤ 2` and a `k`-colouring give `m ≤ 2k` | `card_le_two_mul_of_colorable` (HadwigerAndPlane) |
| Theorem 3 | One graph with `α(G) ≤ 2` and `8 cm(G) + 4 < m` refutes Hadwiger's conjecture at `t = χ(G) ≥ 7` | `not_hadwigerFromSeven_of_cm`, `hadwigerNumber`, `HadwigerFromSeven` (HadwigerAndPlane) |
| Proposition 4 | At `α(G) ≤ 2`: `m ≤ 2c(c+1) + 2`; with `4c + 3 ≤ m` every clique has at most `c` vertices and `m ≤ c(c+1)`; with `8c + 4 < m` also `m ≥ 69`, `c ≥ 8` | `card_le_two_mul_cm_mul_succ`, `cliqueNum_le_cm`, `card_le_cm_mul_cm_succ`, `le_card_and_le_cm_of_lt` (HadwigerAndPlane) |
| Proposition 5 | A matching certificate gives `m ≤ 8 cm(G) + 2` | `card_le_eight_mul_cm_add_two_of_matching` (HadwigerAndPlane) |
| Theorem 6 | Hole relations of a symmetric form are triangle-free; position graphs have `α ≤ 2` | `IsHole`, `isHole_parity`, `holeGraph`, `indepNum_holeGraph_le_two` (HadwigerAndPlane) |
| Theorem 7 | Conditional transfer from raw supersaturation. Part (c) requires admissible data at arbitrarily large orders. The single-scale deduction is on paper | `rawSupersatAt`, `exists_cm_lt_of_rawSupersatAt`, `exists_cm_lt_of_rawSupersat_holeData`, `holeSparseFamily_of_rawSupersat`, `counterexampleFamily_of_sparse`, `not_hadwigerFromSeven_of_family` (HadwigerAndPlane) |
| Proposition 8 | Collision lemmas: integration, cell agreement, leaf min-entropy, quotient rank | `collision_assembly_integrated`, `cell_hcell_of_bilinear`, `CharDichotomy`, `leaf_minentropy_tuple`, `linearIndependent_mkQ_of_le`, `finrank_sup_span_of_indep_mkQ` (HadwigerAndPlane) |
| Theorem 9 | For sum-free S the doubled matching bound on its size needs a nonzero direction outside S. The size threshold giving `2ⁿ ≤ 8 cm` requires `n ≥ 3` | `capGraph`, `indepNum_capGraph_le_two`, `card_le_cm_of_coset`, `card_le_cm_of_sumAvoid`, `card_le_eight_mul_cm_add_two_of_small`, `two_pow_le_eight_mul_cm_of_card` (HadwigerAndPlane) |
| Theorem 10 | Bounds for nonempty sum-free quadrics and nonempty odd-weight sets at `n ≥ 2`. Threshold ranges are specified in the result. The greedy bound requires `n ≥ 3` and both size inequalities | `card_le_four_mul_cm_of_quadric`, `two_pow_le_four_mul_cm_of_odd`, `two_pow_le_four_mul_cm_of_threshold_subset`, `capPlanes`, `two_pow_le_eight_mul_cm_of_sq_le`, `cm_capGraph_le_holeGraph` (HadwigerAndPlane) |
| Theorem 11 | Graphs with α ≤ 2 and 8 cm + 4 < m are exactly list graphs of sum-free sets; the touching-matching count inequality gives one; at \|V\| = 8k it is cm(Γ_S) < k | `exists_graph_iff_exists_cap_list`, `not_hadwigerFromSeven_of_cap_subset_count`, `subset_count_iff_cm_lt_of_card_eq_eight_mul` (HadwigerAndPlane) |
| Theorem 12 | No witness with 2ⁿ ≤ 2¹⁷; cm(Γ_S) ≥ 2¹², 2¹³, 2¹⁴ at n = 15, 16, 17; the band at n = 13 | `two_pow_le_eight_mul_cm_of_le_seventeen`, `not_eight_mul_cm_add_four_lt_of_le_seventeen`, `le_cm_of_thirteen_of_le_card`, `two_pow_eleven_le_cm_of_fourteen`, `two_pow_fourteen_le_cm_of_seventeen` (HadwigerAndPlane) |
| Theorem 13 | Band law for `n ≥ 6`, sparse and Markov laws for `n ≥ 3`, lift, partner and edge-cover bounds with their stated hypotheses | `two_pow_le_eight_mul_cm_of_five_mul_le`, `two_pow_le_eight_mul_cm_of_sparse`, `two_pow_le_eight_mul_cm_of_markov`, `card_le_eight_mul_cm_of_lift`, `card_le_cm_of_partners`, `card_le_eight_mul_of_cover_capGraph` (HadwigerAndPlane) |
| Theorem 14 | A witness descends to a complete aperiodic witness in dimension m ≥ 18 with complete sections at index ≤ 4 | `exists_section_complete_witness_of_eighteen`, `exists_aperiodic_witness` (HadwigerAndPlane) |
| Theorem 15 | The bound for all sum-free sets is equivalent to the bound on the class 𝒞_n, n ≥ 18; two further reductions; the vacuity law; members in dimensions 7 and 3k + 1 | `capBound_iff_class`, `capBound_of_section_complete_of_eighteen`, `capBound_of_chain_admission`, `zero_plane_iff_empty`, `exists_cap_triple_index_sixteen`, `exists_complete_aperiodic_cap_on_no_quadric` (HadwigerAndPlane) |
| Theorem 16 | A witness lies on no quadric; derivative and rank-two laws; \|T_d\| ≥ 28, ≥ 76 when saturated, ≥ 174 at index 32; \|S\| ≥ 176, n ≥ 12 | `eq_zero_of_const_of_lt`, `exists_derivative_eq_of_lt`, `card_le_eight_mul_cm_of_rank_two`, `twenty_eight_le_card_filter_of_eight_mul_cm_lt`, `seventy_six_le_card_filter_of_saturated`, `le_card_of_saturated_of_band`, `one_hundred_seventy_four_le_card_filter_of_index` (HadwigerAndPlane) |
| Theorem 17 | Two directions, plane counts, coset mass, levels, coset levels, index 32, dense cosets, averages, twisted matchings, laws over a base | `two_mul_card_le_cm_of_two_directions`, `card_le_eight_mul_cm_of_plane_count_directions`, `mul_card_le_cm_of_coset_mass`, `card_le_eight_mul_cm_of_level_sum`, `coset_level_le_of_eight_mul_cm_lt`, `card_le_eight_mul_cm_of_low_coset`, `card_le_eight_mul_cm_of_dense_coset`, `card_le_four_mul_cm_of_average`, `card_le_cm_of_twisted`, `card_le_eight_mul_cm_of_index_four_avoid` (HadwigerAndPlane) |
| Theorem 18 | Layered doublings, two-layer sets, complete graph sets and twists are no witnesses; the image-defect law | `not_eight_mul_cm_lt_layeredDoubling`, `card_add_card_le_cm_twoLayer_of_dual`, `two_mul_card_le_eight_mul_cm_twoLayer_of_sq_lt`, `card_le_two_of_graph_of_cap`, `exists_twist_iff`, `card_le_eight_mul_cm_image_add_defect` (HadwigerAndPlane) |
| Theorem 19 | Shifted graph sets with nonempty sum-free C. The bound through 146 uses a paper composition at 144–146. A violation at 144–159 forces a 2-saturated 22-point section obeying L₂₂ | `card_le_eight_mul_cm_of_pointBase_of_le`, `card_le_eight_mul_cm_of_pointBase_shift_of_le`, `exists_sectionCount_le_twenty_one_of_card_eq_one_forty_six`, `exists_pair_free_of_sectionCount_le`, `card_le_eight_mul_cm_of_shift_pair`, `sectionCount_residues_of_card_eq_one_forty_seven`, `exists_sectionCap_capLawsTwentyTwo`, `card_le_eight_mul_cm_of_solid_count` (HadwigerAndPlane) |
| Theorem 20 | Incidence identities for caps of PG(n,4): pair counts through a point and a subspace, plane moments, solids through a vector, the quotient plane | `sum_sectionCount_pair_point`, `sum_sectionCount_pair_annihilator`, `sum_solidPlanes_moments_1024`, `split_plane_and_pencil`, `quotientPlane_lineLaws` (HadwigerAndPlane) |
| Theorem 21 | The laws L₂₂ of a 2-saturated 22-cap of PG(4,4) and the laws of its projections, elations and order-three maps | `CapLawsTwentyTwo`, `capLawsTwentyTwo_of_twoSaturated`, `sum_card_secantPairs_sub_four_eq`, `solidProjectionLaws_of_twoSaturated`, `false_of_elation_axis_ten`, `eigen_ne_bot_of_twoSaturated` (HadwigerAndPlane) |
| Theorem 22 | Degree-four section certificates, the flag and pair laws at 42 points, a parity set in F₂⁸, the band at 2¹⁹ | `zero_le_section_value_forty_two`, `not_capPairLaw_flagMeasure`, `exists_cap_seventeen_meets_ker_ker`, `not_band_nineteen` (HadwigerAndPlane) |
| Theorem 23 | Clique law, sparse side, zero directions and cubic sets for the touching-matching count; family counts | `card_mul_descFactorial_le_card_mul_touching_count`, `choose_le_touching_count_mul_choose`, `not_subset_count_of_zeroDirections`, `not_subset_count_cubic`, `card_le_count_of_pair_count` (HadwigerAndPlane) |
| Theorem 24 | A proper seven-colouring of the plane; no proper two-colouring | `exists_properColouring_seven`, `brickColour`, `brickColour_proper`, `not_exists_properColouring_two`, `PlaneChromaticSeven`, `Statement` (HadwigerAndPlane) |
| Proposition 25 | A measurable proper colouring is a weak measurable colouring | `IsWeakMeasurableColouring`, `isWeakMeasurableColouring_of_proper` (HadwigerNelsonSeven) |
| Theorem 26 | The palette transfer: (5.2), density zero, (5.3), (5.7) | `IsWeakMeasurableColouring.exists_palette_transfer`, `ae_disjoint_palette_sixty` (HadwigerNelsonSeven) |
| Theorem 27 | The arc case of palette transport is the measurable six-colour question; its data are satisfiable | `D7ArcColouring`, `d7ArcColouring_iff`, `palette_transport_arc_data_satisfiable` (HadwigerNelsonSeven) |
| Theorem 28 | A realized triple gives a unit annulus coloured outside it | `realizedAnnulus`, `ae_circle_avoids_of_realized` (HadwigerNelsonSeven) |
| Theorem 29 | The three-label annulus law gives the realized palette bound | `TLA`, `M1Realized`, `m1Realized_of_tla` (HadwigerNelsonSeven) |
| Theorem 30 | List certificates: rigid motions, compactness, cores without proper four-colourings; the circle-parity law and the off-circle core | `ListCert`, `tla_of_listCert_triple`, `listCert_iff`, `exists_proper_of_not_tla`, `not_fourColourable_of_listCert`, `cube_neg_of_unit`, `not_fourColourable_offCircle_of_listCert`, `col_ne_of_norm_sqrt_three` (HadwigerNelsonSeven) |
| Theorem 31 | For distinct points `p, q` on the unit circle, `x = p + q` for a common unit neighbour `x ≠ 0`; every circle two-colouring separates `p`, `q` iff `‖p + q‖² ∈ {0, 3}`; independence of the two neighbours; the chain law; the half-neighbourhood reduction for pairs | `IsCircleTwoColouring`, `eq_add_of_chord`, `forall_col_ne_iff`, `exists_circleTwoColouring_of_chord`, `exists_forced_of_chain`, `circleThree_of_halfNeighbour` (HadwigerNelsonSeven) |
| Theorem 32 | Difference law; triple circle law gives the pair law; disc of radius 2; the pair law gives a finite set off the circle with no proper 4-colouring; nine colours with the circle in two | `col_sub_ne_of_circle`, `circleThree_of_circleFour`, `discSix_of_halfSix`, `exists_offCore_of_circlePair`, `exists_properColouring_nine_circleTwo` (HadwigerNelsonSeven) |

The declarations `exists_properColouring_seven`, `statement_iff_chromaticNumber` and `Statement` of
`HadwigerNelsonSeven` restate Theorem 24 and the plane question in the second project.

## Modules

* Graphs: `Statement`, `Sanity`, `Family`, `FamilyReduce`, `TouchingDomination`,
  `TouchingMatchingLaw`, `CliqueMatching`, `CliqueGreedy`.
* Holes and the sample: `Holes`, `HoleData`, `SampleCount`, `Container`, `Supersaturation`,
  `Fingerprint`, `Entropy`, `TerminalCut`, `RawSupersat`.
* Frames, mixers and cut forms of the construction: `Peeling`, `Peel*`, `Frame*`, `RawFrame`,
  `ReferenceCap`, `Mixer*`, `ProfileCount`, `Cut*`.
* Collision lemmas: `Collision*`.
* Sum-free sets: `CapGraph`, `CapSumAvoid`, `CapWeight`, `CapCount`, `CapThresholdUnion`, `CapGreedy`,
  `CapWeightThree`, `CapHoleBridge`; lists and counts: `CapListUniversal`, `CapListSubsetCount`,
  `CapTouchingExtension`, `CapTranslateMatchingCount`, `CapLiftDirectionCount`, `CapTranslateCount`, `CapPairCount`,
  `CapFamilyCount`, `CapZeroDirectionCount`, `CapHeavyQuotientCount`; dimensions and classes: `CapCliqueGreedy`,
  `CapLift`, `CapDimensionThirteen`, `CapTranslatedStart`, `CapSumDirection`, `CapChainStarts`, `CapCosetStarts`,
  `CapCosetPlaneMass`, `CapSeventeen`, `CapPeriodQuotient`, `CapCompleteSection`, `CapZeroFibre`, `CapZeroFibration`,
  `CapImageMargin`, `CapSectionCosets`, `CapTripleRepresentations`, `CapThresholdQuadricFree`; caps of `PG(5,4)`: `CapFourScalarPoints`, `CapPoint*`, `CapSection*`, `CapSolid*`, `CapPlane*`,
  `CapOrderThree*`, `CapElationAxisTen`, `CapProjectionLaws`, `CapPencilSplit`, `CapFlagMeasure`, `CapParityBlocking`,
  `CapJointLiftSystem`, `CapAffineEightCoplanar`; laws of a witness, of directions and of
  constructions: the remaining `Cap*` modules.
* The plane: `BrickSeven` (in both projects), and in `HadwigerNelsonSeven` the modules `Palette*`,
  `Trace*`, `Pair*`, `Arc*`, `Transport*`, `RealizedAnnulus*`, `ListCert*`, `CircleChordParity`, `CircleTwoCertificate`, `CirclePairCore` and the local models
  `K2c*`, `OrbitSixCycle`, `TernaryAnnulus`.

## Sources and scope

[OpenAI](https://github.com/openai/math) reported counterexamples to Hadwiger's conjecture for some `t ≥ 7` in *A counterexample to Hadwiger's conjecture* and the lower bound `χ(ℝ²) ≥ 6` in *The Euclidean plane is not five-colorable*. Both preprints (23 September 2026) include Lean formalizations and are unrefereed. Neither main claim is assumed here. The source statement `exists_counterexamples` (commit `231fff3d8`) entails `¬ HadwigerFromSeven` on our reading. We do not import or run that code.

### Graphs and caps · `HadwigerAndPlane`

* OpenAI's graph preprint supplies the minor bound (Proposition 3.5, our Lemma 1) and the collision arguments (Sections 4 and 7, our Proposition 8(a)–(c)). Theorems 3, 6 and 7(a) give the matching threshold, the triangle law without injectivity and a counting version of the transfer. Theorem 7(b), (c) gives the transfer towards OpenAI's Theorem 1.1 and Corollary 1.2 **conditional on raw supersaturation** at one admissible scale and at arbitrarily large orders, respectively.
* [Costa, Luu, Wood and Yip](https://arxiv.org/abs/2512.17114), Sections 1 and 4, give the classical colouring bound in Lemma 2 and the sum-free criterion behind Theorem 9(a). Proposition 4's clique clause follows from [Cambie, Lemma 2.1](https://arxiv.org/abs/2108.10303) on an induced subgraph of order `4c + 3`.
* Proposition 4's numerical threshold and Theorem 12 have an external comparison with [Chen and Deng, Theorem 1.6](https://arxiv.org/abs/2409.05920) (connected matchings through `t = 22`). [Sadhu](https://doi.org/10.5281/zenodo.22896747) reports an extension through `t = 42` (22 September 2026, unrefereed). Fox (2010) gives a stronger asymptotic estimate. [Morningstar](https://doi.org/10.5281/zenodo.25403784) gives a probabilistic counterpart to Proposition 5.
* Theorem 18 concerns a variant of the doubling construction of Davydov and Tombak (1989). Theorem 20 refines the standard cap equations of [Kurz, Landjev and Rousseva, Section 2](https://arxiv.org/abs/2108.04871), specialized to a 22-cap in Theorem 21(a). The range in Theorem 19 uses Glynn's 126-point example and [Thas, Theorem 4.3](https://arxiv.org/abs/1702.01097) for comparison. The moment test in Theorem 22 admits parameters for 42 points even though Edel and Bierbrauer (1999) exclude such caps.
* For `t = 7`, [Dvořák, Norin and Turcotte](https://arxiv.org/abs/2612.22338v1) (14 December 2026, Theorem 1.1) give seven colours without a `K₇` minor. The target of six colours remains open. [Norin](https://arxiv.org/abs/2612.26943v1) (16 December 2026) gives `3t − 2` colours without a `K_(t+1)` minor. Both are unrefereed preprints. For the original conjecture and the case `t = 6` see Hadwiger (1943) and Robertson, Seymour and Thomas (1993).

### The plane · `HadwigerNelsonSeven`

* Both projects prove Isbell's upper bound of seven by a brick colouring (Theorem 24). [de Grey](https://arxiv.org/abs/1804.02385) gives the lower bound of five. The question text in the docstring comes from Google DeepMind's `formal-conjectures`, `ErdosProblems/508.lean` (Apache-2.0), which also credits Székely for the square-tiling approach.
* Proposition 25 follows from Definition 1.2 of OpenAI's plane preprint. Theorem 26 formalizes its palette transfer and sixty-degree exclusion (Lemma 5.2 and Corollary 5.4). Its Section 5.3 and Proposition 5.6, and [Wu and Peng, Proposition 7.1](https://doi.org/10.5281/zenodo.25036550), provide comparisons for Theorems 27–29.
* Theorem 30(c) uses the compactness principle of [de Bruijn and Erdős (1951)](https://doi.org/10.1016/S1385-7258%2851%2950053-7) in the list setting of [Rado (1949)](https://doi.org/10.4153/CJM-1949-031-1). The elementary facts in Proposition 8(d) and Theorem 9(e) of the graph project and Theorems 30(f) and 31(a) of the plane project are also proved here. We make no novelty claim for them.

### On paper

The note combines Theorems 7(b), 6 and 3 at one admissible `N`, and Theorems 9(g) and 10(e) in the remark after Theorem 10. For Theorem 19(c) at `|P| ∈ {144, 145, 146}` it combines the corresponding section theorem with `exists_pair_free_of_sectionCount_le` and `card_le_eight_mul_cm_of_shift_pair`. See the [record](../README.md#formal-verification) for source links and the distinction between works consulted and background citations.

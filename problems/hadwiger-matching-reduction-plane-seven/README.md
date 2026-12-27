# Hadwiger's conjecture through graphs of independence number two, and the chromatic number of the plane

Hadwiger's conjecture (H. Hadwiger, 1943) asserts that every finite graph with no `K_t` minor is
`(t − 1)`-colourable; the cases `t ≤ 7` are now known. The case `t = 6` is Robertson, Seymour and Thomas,
Combinatorica 13, 1993; the case `t = 7` is Zdeněk Dvořák, Sergey Norin and Jérémie Turcotte, unrefereed
preprint [arXiv:2612.22338](https://arxiv.org/abs/2612.22338) (14 December 2026), proving that every graph
with no `K_7` minor is 7-colourable. Sergey Norin, unrefereed preprint
[arXiv:2612.26943](https://arxiv.org/abs/2612.26943) (16 December 2026), proves that `3t − 2` colours
suffice for graphs with no `K_{t+1}` minor (`χ(G) ≤ 3t − 2`, equivalently `χ(G) ≤ 3 h(G) − 2` for every
graph). Hadwiger's conjecture was disproved by OpenAI's unrefereed preprint *A counterexample
to Hadwiger's conjecture* (23 September 2026): its Theorem 1.1 gives graphs of independence number at most
two with `cm < m/100`, and its Proposition 3.5 gives the minor bound `h(G) ≤ (m + 4 cm(G) + 2)/3`. The
Hadwiger–Nelson problem, Erdős Problem 508, asks: "How many colors are required to color the plane such
that no two points at distance 1 from each other have the same color?" The current bounds are
`6 ≤ χ(ℝ²) ≤ 7`: the lower bound is from OpenAI's unrefereed preprint *The Euclidean plane is not
five-colorable* (23 September 2026), which proves that the plane has no proper five-colouring even when
arbitrary colour classes are allowed, and the upper bound is Isbell's brick colouring; the alternatives
six and seven are unresolved. De Grey ([arXiv:1804.02385](https://arxiv.org/abs/1804.02385)) proved only the lower bound `χ(ℝ²) ≥ 5`. This
package proves theorems on these questions: laws that exclude classes of graphs of independence number
two as counterexamples to Hadwiger's conjecture for `t ≥ 7`, and laws for six colours of the plane
between the three-label annulus law and finite list certificates. Lemma 1 and Theorem 3 give
independent Lean-checked reproofs and consequences of Proposition 3.5 and Theorem 1.1 of the OpenAI
Hadwiger preprint; Theorem 7(c) is conditional on raw supersaturation at all scales and is a chain of
checked implications, not a single theorem. Every theorem is
checked by Lean 4 with mathlib except where noted under "Argued outside Lean" (the raw supersaturation
assumption, the single-scale composition in the remark after Theorem 7, the reading of the OpenAI
comparator and the remarks on the next formulas). The package also gives an independent proof, checked
by the Lean kernel, of results claimed earlier: the minor bound, the corollary, the triangle-free hole
relations, the passage from raw supersaturation to `cm < m/100` and the collision lemmas of OpenAI's
Hadwiger preprint (2026); the palette transfer (Lemma 5.2) of OpenAI's plane preprint (2026); the
compactness of de Bruijn and Erdős (1951) behind list certificates; and the upper bound `χ(ℝ²) ≤ 7`
(Isbell), here by a brick colouring. The bounds of Proposition 4 are weaker than `m ≥ 181`, `cm ≥ 22`,
which follow from the verification of the connected matching conjecture for `t ≤ 22` by Chen and Deng
(Graphs Combin. 41, 2025); Ankan Sadhu's later unrefereed verification for `t ≤ 42`
([Zenodo 10.5281/zenodo.22896747](https://doi.org/10.5281/zenodo.22896747), 22 September 2026)
is stronger, so `m ≥ 181`, `cm ≥ 22` are explicitly consequences of the `t ≤ 22` verification rather
than the strongest known comparison.

## Our contribution

Throughout, G is a finite simple graph on m vertices, α(G) its independence number and cm(G) its connected
matching number (the largest number of pairwise disjoint edges any two of which are joined by an edge);
Γ_S is the complement of the Cayley graph of S ⊆ F₂ⁿ. The theorems proved here:

- **Matching certificate (Proposition 5).** if α(G) ≤ 2 and a matching covers all but two vertices, each edge with at most seven common non-neighbours, then m ≤ 8 cm(G) + 2 (`card_le_eight_mul_cm_add_two_of_matching`).
- **Laws for sum-free Cayley complements (Theorem 9).** for a sum-free (cap) S in an F₂-space V and an outer direction d ≠ 0 with d ∉ S, subgroups and sets whose pairwise sums avoid d and S ∩ (S + d) bound cm(Γ_S) from below, and for a cap S with 0 ∉ S, |S|² + 7|S| < 8(|V| − 1) gives |V| ≤ 8 cm(Γ_S) + 2 (`card_le_cm_of_coset`, `card_le_cm_of_sumAvoid`, `card_le_eight_mul_cm_add_two_of_small`).
- **Class exclusions (Theorem 10).** nonempty sum-free quadrics with |V| ≥ 4, nonempty odd-weight sets with n ≥ 2, and sum-free critical threshold sets (3t + 2 = 2n) with 1 ≤ t < n give 2ⁿ ≤ 4 cm(Γ_S); every S with n ≥ 3, 4|S| + 4 ≤ 2ⁿ and |S|² ≤ 2^⌊n/2⌋ 2^(n−1) gives 2ⁿ ≤ 8 cm(Γ_S); holes of the form i + j ∈ S give cm ≥ cm(Γ_S); so none of these graphs has 8 cm + 4 < m (`card_le_four_mul_cm_of_quadric`, `two_pow_le_four_mul_cm_of_odd`, `two_pow_le_four_mul_cm_of_threshold_subset`, `two_pow_le_eight_mul_cm_of_sq_le`, `cm_capGraph_le_holeGraph`).
- **Arc case for six colours (Theorem 14).** the arc case of palette transport holds iff the plane has no measurable weak six-colouring, and its arc data are satisfiable (`d7ArcColouring_iff`, `palette_transport_arc_data_satisfiable`).
- **Realized annulus (Theorem 15).** a palette set realized on directions of positive measure gives a unit annulus asymptotically coloured outside it (`realizedAnnulus`).
- **Annulus law to palette bound (Theorem 16).** the three-label annulus law gives the six-label palette bound in realized form (`m1Realized_of_tla`).
- **List certificates (Theorem 17).** one finite certificate for one triple gives the annulus law; if the law fails, the plane has a proper six-colouring; the points of a certificate off the unit circle have no proper four-colouring (`tla_of_listCert_triple`, `exists_proper_of_not_tla`, `not_fourColourable_offCircle_of_listCert`).

## Result

Throughout, `G` is a finite simple graph on `m` vertices, `cm(G)` the largest number of pairwise
disjoint edges any two of which are joined by an edge, `h(G)` the Hadwiger number.

1. **Lemma 1.** If `G` has a `K_h` minor, then `3h ≤ m + 4 cm(G) + 2`.
2. **Lemma 2.** If `α(G) ≤ 2` and `G` is `k`-colourable, then `m ≤ 2k`.
3. **Theorem 3.** If `α(G) ≤ 2` and `8 cm(G) + 4 < m`, then `t = χ(G) ≥ 7`, `G` has no `K_t` minor and is
   not `(t − 1)`-colourable: Hadwiger's conjecture fails for some `t ≥ 7`.
4. **Proposition 4.** If `α(G) ≤ 2`, then `m ≤ 2c(c + 1) + 2` for `c = cm(G)`; with `4c + 3 ≤ m` every
   clique has at most `c` vertices and `m ≤ c(c + 1)`; with `8c + 4 < m` also `m ≥ 69` and `c ≥ 8`.
5. **Proposition 5.** A matching covering all but at most two vertices whose edges each have at most seven
   common non-neighbours gives `m ≤ 8 cm(G) + 2`.
6. **Theorem 6.** The hole relation of the OpenAI construction is symmetric, loopless for injective maps
   `U_i`, and triangle-free for a symmetric form `T`; every position graph then has `α ≤ 2`.
7. **Theorem 7.** (a) The raw supersaturation inequality at one scale, with a count condition, gives a list
   whose position graph has `cm < m/100`; (b) on the hole data of the construction with
   `M = 2^1000`, `D = 4000g`, it gives `m = 2^(1000gN)` raw vertices with `cm < m/100`; (c) conditional on
   raw supersaturation at all scales, the checked implications `holeSparseFamily_of_rawSupersat`,
   `sparseTouchingFamily_of_holes`, `counterexampleFamily_of_sparse` and `not_hadwigerFromSeven_of_family`
   give (not as a single theorem) the main theorem and corollary of the OpenAI preprint and `¬` Hadwiger
   for some `t ≥ 7`. The remark after Theorem 7 instead chains Theorem 7(b) at one admissible `N`,
   Theorem 6 and Theorem 3 on paper to refute `HadwigerFromSeven`.
8. **Proposition 8.** The collision lemmas of the construction: integration of the cell bound, cell agreement
   under the character dichotomy, leaf min-entropy of the peeling, and two quotient-rank identities.
9. **Theorem 9.** For `S ⊆ V` in an `F₂`-space (with `|V| = 2ⁿ` where `n` occurs) and `Γ_S` the
   complement of `Cay(V, S)`: a sum-free (cap) `S` gives `α(Γ_S) ≤ 2`; for an outer direction `d ≠ 0`
   with `d ∉ S`, the coset and direction laws bound `cm(Γ_S)` from below; a cap `S` satisfies
   `|S| ≤ 2 cm` given such a `d`, and the
   identity `Σ_d |S ∩ (S + d)| = |S|²` holds; for a cap `S` with `0 ∉ S`, `|S|² + 7|S| < 8(|V| − 1)` gives
   `|V| ≤ 8 cm + 2`; for a cap `S`, `S` and every additive subgroup avoiding `S` are cliques of `Γ_S`, so
   `|S| ≤ cm` once `4 cm + 3 ≤ |V|`, and `n ≥ 3` with `|S| ≥ 2^(n−3)` gives `2ⁿ ≤ 8 cm`.
10. **Theorem 10.** Nonempty sum-free quadrics `{Q = 1}` in spaces of size `|V| ≥ 4`, nonempty sets of
    odd-weight vectors with `n ≥ 2`, sets of vectors of weight `> t` with `1 ≤ t < n` and `2n ≤ 3t + 2`,
    and sum-free sets containing every vector of weight `> t` with `1 ≤ t < n` and `3t + 2 = 2n` all
    satisfy `2ⁿ ≤ 4 cm(Γ_S)`; every `S` with `n ≥ 3`, `4|S| + 4 ≤ 2ⁿ` and `|S|² ≤ 2^⌊n/2⌋ 2^(n−1)` satisfies
    `2ⁿ ≤ 8 cm(Γ_S)`, and so do sets of vectors of weight `> t` with `1 ≤ t`, `t + 2 ≤ n` and `2n ≤ 3t + 5`,
    and sum-free sets containing every vector of weight `> t` with `2 ≤ t < n` and `3t + 1 ≤ 2n ≤ 3t + 2`;
    holes of the form `i + j ∈ S` on an `F₂`-space give position graphs with `cm ≥ cm(Γ_S)`. None of these
    satisfies `8 cm + 4 < 2ⁿ`.
11. **Theorem 11.** The brick colouring `(x, y) ↦ i + 5j mod 7`, `j = ⌊5y/3⌋`, `i = ⌊5x/4 − 2j/5⌋`, is a proper
    seven-colouring of the plane; there is no proper two-colouring; "no proper six-colouring and a proper
    seven-colouring" is `χ(ℝ²) = 7`.
12. **Proposition 12.** A measurable proper colouring is a weak measurable colouring (Definition 1.2 of the
    OpenAI plane preprint).
13. **Theorem 13.** Every measurable weak `k`-colouring has a measurable palette with (5.2), the density
    form, the transport law (5.3) and the hexagon law (5.7).
14. **Theorem 14.** The arc case of palette transport holds exactly when the plane has no measurable weak
    six-colouring, and its arc data are satisfiable by singleton palettes.
15. **Theorem 15.** A label set realized on directions of positive measure gives a unit annulus whose share
    in the complementary labels tends to `1`.
16. **Theorem 16.** The three-label annulus law gives the realized six-label palette bound.
17. **Theorem 17.** A finite list certificate for one triple gives the three-label annulus law; a certificate
    for `T₀` exists iff no proper six-colouring maps the unit circle into `T₀`; no proper six-colouring
    gives the law, and its failure gives a proper six-colouring; every certificate with the origin has no
    proper four-colouring. Unit pairs of the unit circle have opposite cubes, `w³ = −v³`, so the circle is
    bipartite; the points of a certificate off the unit circle have no proper four-colouring; with the circle
    coloured inside `{a, b}`, every point at distance `√3` from the origin avoids `a` and `b`.
18. **Theorem 18.** For `p ≠ q` on the unit circle: a point `x ≠ 0` at distance `1` from both is `p + q`;
    every two-colouring of the circle in `{a, b}`, proper on its unit pairs, separates `p` and `q` iff
    `‖p + q‖² ∈ {0, 3}`; for `0 < ‖x‖ < 2`, `‖x‖ ∉ {1, √3}` both a joining and a separating two-colouring
    exist; with the circle inside `{a, b}`, a chain on the circle with differently coloured ends has a chord
    point `p_i + p_{i+1}` outside `{a, b}`; and a finite set with no proper 5-colouring among the neighbours
    of the `a`-coloured circle points, for every such two-colouring, puts a point of the circle outside `{a, b}`.

## How the proof works

* **Minor bound.** Branch sets of size one pair into edges and branch sets of size two are edges; together
  they form a touching matching, so `p + ⌊s/2⌋ ≤ cm` and `3h ≤ m + 2s + p ≤ m + 4 cm + 2`.
* **One graph.** With `α ≤ 2`, colour classes have at most two vertices, so `χ ≥ m/2`; and
  `(m + 4 cm + 2)/3 < m/2` is exactly `8 cm + 4 < m`.
* **Domination.** A maximum touching subfamily of a maximum matching dominates it; the fibre of each of its
  edges is touching (else an independent triple), which gives `m ≤ 2c(c + 1) + 2`; with at most seven common
  non-neighbours each fibre has at most three edges, which gives `m ≤ 8 cm + 2`.
* **Cliques.** If every vertex of a clique `K` has `|K|` neighbours outside `K`, Hall's theorem matches `K`
  out of itself, and the matched pairs touch through `K`; at `α ≤ 2` the non-neighbours of a vertex form a
  clique, so every clique has at most `cm` vertices once `4 cm + 3 ≤ m`, and a greedy clique gives
  `m ≤ cm (cm + 1)`, hence `m ≥ 69` and `cm ≥ 8` under `8 cm + 4 < m`.
* **No hole triangle.** The six identities of three pairwise holes, each evaluated at the witnesses of the
  other two, add up to `0 = 1` in `F₂` when `T` is symmetric.
* **Sum-free sets.** The pairs `{x, x + d}` with `d ∉ S` are edges of `Γ_S`; they touch iff `x + y ∉ S ∩ (S + d)`,
  so a subgroup avoiding `S ∩ (S + d)` and `d` gives a touching matching; a linear functional equal to `1`
  on `S` gives `|V| ≤ 4 cm`. Greedily, pairs fail to touch only on plane sets whose sizes sum to
  `|S ∩ (S + d)|²`, which gives `2ⁿ ≤ 8 cm` once `|S|² ≤ 2^⌊n/2⌋ 2^(n−1)`.
* **Bricks.** Bricks of size `4/5 × 3/5` have diameter `1`, and two bricks of one colour differ by
  `(a, b)` with `a + 5b ≡ 0 (mod 7)`; their gaps exceed `1`.
* **List certificates.** Rigid motions of a finite set into a thin annulus carry a weak colouring to proper
  colourings of the set; the union bound `3|V| vol(N_s ∖ c⁻¹T) < πs` leaves a motion with the unit circle in
  `T`. Tychonoff compactness turns "every finite set admits a colouring" into a colouring of the plane.
  Since `(1/2 ± i√3/2)³ = −1`, the side of `v³` flips on every unit pair of the circle; colouring the circle
  by two colours of the triple by side, and the rest by the other four colours, shows that the off-circle
  points of a certificate have no proper four-colouring.
* **Chords.** Two unit circles about `p`, `q` meet only in `0` and `p + q`. With `t = ⟨p, q⟩`,
  `Im(q³ p̄³) = s(4t² − 1)`; off `t ∈ {±1, ±1/2}` the side colourings anchored at `p` and at `q` disagree on
  the pair, so the circle alone forces a colour only at the centre and on the ring of radius `√3`.

## Formal verification

Two Lake projects under `lean/`. Every statement below is backed by Lean theorems or definitions; the
proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. Outside Lean are the raw
supersaturation assumption at all scales in Theorem 7(c), the single-scale composition of the remark after
Theorem 7 (Theorems 7(b), 6 and 3 chained on paper), the reading of the OpenAI comparator statement, and
the remarks on the next formulas (see "Argued outside Lean").

| Statement | What it says | Lean declaration |
|---|---|---|
| Lemma 1 | A `K_h` minor gives `3h ≤ m + 4 cm(G) + 2` | [`three_mul_le_of_hasCliqueMinor`](lean/HadwigerAndPlane/HadwigerAndPlane/FamilyReduce.lean#L85), [`HasCliqueMinor`](lean/HadwigerAndPlane/HadwigerAndPlane/Statement.lean#L43), [`IsTouchingMatching`](lean/HadwigerAndPlane/HadwigerAndPlane/Family.lean#L31), [`connectedMatchingNumber`](lean/HadwigerAndPlane/HadwigerAndPlane/Family.lean#L37) |
| Lemma 2 | `α(G) ≤ 2` and a `k`-colouring give `m ≤ 2k` | [`card_le_two_mul_of_colorable`](lean/HadwigerAndPlane/HadwigerAndPlane/FamilyReduce.lean#L236) |
| Theorem 3 | One graph with `α(G) ≤ 2` and `8 cm(G) + 4 < m` refutes Hadwiger's conjecture at `t = χ(G) ≥ 7` | [`not_hadwigerFromSeven_of_cm`](lean/HadwigerAndPlane/HadwigerAndPlane/TouchingDomination.lean#L281), [`not_hadwigerFromSeven_of_one`](lean/HadwigerAndPlane/HadwigerAndPlane/TouchingDomination.lean#L262), [`not_hadwigerFromSeven_of_graph`](lean/HadwigerAndPlane/HadwigerAndPlane/Family.lean#L69), [`hadwigerNumber`](lean/HadwigerAndPlane/HadwigerAndPlane/Family.lean#L26), [`HadwigerFromSeven`](lean/HadwigerAndPlane/HadwigerAndPlane/Statement.lean#L58) |
| Proposition 4 | At `α(G) ≤ 2`: `m ≤ 2c(c+1) + 2`; with `4c + 3 ≤ m` cliques have at most `c` vertices and `m ≤ c(c+1)`; with `8c + 4 < m` also `m ≥ 69`, `c ≥ 8` | [`card_le_two_mul_cm_mul_succ`](lean/HadwigerAndPlane/HadwigerAndPlane/TouchingDomination.lean#L192), [`le_card_of_cm_lt`](lean/HadwigerAndPlane/HadwigerAndPlane/TouchingDomination.lean#L243), [`card_le_cm_of_isClique_of_partners`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L41), [`le_cm_of_two_mul_le_card_clique`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L78), [`card_le_cm_of_isClique_of_room`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L95), [`isClique_of_nonAdj`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L110), [`card_nonAdj_le`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L138), [`card_le_cm_of_isClique`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L148), [`cliqueNum_le_cm`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L160), [`cliqueNum_le_cm_of_lt`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L169), [`exists_isClique_card_le_mul`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueGreedy.lean#L26), [`card_le_cm_mul_cm_succ`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueGreedy.lean#L51), [`le_card_and_le_cm_of_lt`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueGreedy.lean#L65) |
| Proposition 5 | A matching certificate gives `m ≤ 8 cm(G) + 2` | [`card_le_eight_mul_cm_add_two_of_matching`](lean/HadwigerAndPlane/HadwigerAndPlane/TouchingMatchingLaw.lean#L117) |
| Theorem 6 | Hole relations of a symmetric form are triangle-free; position graphs have `α ≤ 2` | [`IsHole`](lean/HadwigerAndPlane/HadwigerAndPlane/Holes.lean#L111), [`isHole_parity`](lean/HadwigerAndPlane/HadwigerAndPlane/Holes.lean#L163), [`holeGraph`](lean/HadwigerAndPlane/HadwigerAndPlane/Holes.lean#L173), [`indepNum_holeGraph_le_two`](lean/HadwigerAndPlane/HadwigerAndPlane/Holes.lean#L201) |
| Theorem 7 | Raw supersaturation at one scale gives sparse position graphs; raw supersaturation at all scales gives the conditional refutation through checked implications (not a single theorem); the remark after Theorem 7 chains Theorem 7(b) at one `N`, Theorem 6 and Theorem 3 on paper | [`rawSupersatAt`](lean/HadwigerAndPlane/HadwigerAndPlane/RawSupersat.lean#L40), [`exists_cm_lt_of_rawSupersatAt`](lean/HadwigerAndPlane/HadwigerAndPlane/RawSupersat.lean#L49), [`exists_cm_lt_of_rawSupersat_holeData`](lean/HadwigerAndPlane/HadwigerAndPlane/HoleData.lean#L258), [`holeSparseFamily_of_rawSupersat`](lean/HadwigerAndPlane/HadwigerAndPlane/HoleData.lean#L287), [`HoleSparseFamily`](lean/HadwigerAndPlane/HadwigerAndPlane/Holes.lean#L226), [`sparseTouchingFamily_of_holes`](lean/HadwigerAndPlane/HadwigerAndPlane/Holes.lean#L233), [`SparseTouchingFamily`](lean/HadwigerAndPlane/HadwigerAndPlane/FamilyReduce.lean#L27), [`counterexampleFamily_of_sparse`](lean/HadwigerAndPlane/HadwigerAndPlane/FamilyReduce.lean#L255), [`CounterexampleFamily`](lean/HadwigerAndPlane/HadwigerAndPlane/Family.lean#L50), [`not_hadwigerFromSeven_of_family`](lean/HadwigerAndPlane/HadwigerAndPlane/Family.lean#L81) |
| Proposition 8 | Collision lemmas: integration, cell agreement, leaf min-entropy, quotient rank | [`collision_assembly_integrated`](lean/HadwigerAndPlane/HadwigerAndPlane/CollisionIntegrate.lean#L143), [`cell_hcell_of_bilinear`](lean/HadwigerAndPlane/HadwigerAndPlane/CollisionHcell.lean#L72), [`CharDichotomy`](lean/HadwigerAndPlane/HadwigerAndPlane/CollisionHcell.lean#L48), [`leaf_minentropy_tuple`](lean/HadwigerAndPlane/HadwigerAndPlane/FramePinMove.lean#L338), [`linearIndependent_mkQ_of_le`](lean/HadwigerAndPlane/HadwigerAndPlane/CollisionQuotientRank.lean#L25), [`finrank_sup_span_of_indep_mkQ`](lean/HadwigerAndPlane/HadwigerAndPlane/CollisionQuotientRank.lean#L36) |
| Theorem 9 | Laws of the Cayley complements of sum-free (cap) sets over `F₂`; for a cap `S`, `S` is a clique of `Γ_S`, and `n ≥ 3` with `\|S\| ≥ 2^(n−3)` gives `2ⁿ ≤ 8 cm` | [`capGraph`](lean/HadwigerAndPlane/HadwigerAndPlane/CapGraph.lean#L52), [`indepNum_capGraph_le_two`](lean/HadwigerAndPlane/HadwigerAndPlane/CapGraph.lean#L62), [`card_le_cm_of_coset`](lean/HadwigerAndPlane/HadwigerAndPlane/CapGraph.lean#L98), [`card_le_cm_of_sumAvoid`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSumAvoid.lean#L28), [`card_le_two_mul_cm_of_cap`](lean/HadwigerAndPlane/HadwigerAndPlane/CapCount.lean#L83), [`sum_card_filter_add_mem`](lean/HadwigerAndPlane/HadwigerAndPlane/CapCount.lean#L30), [`card_le_eight_mul_cm_add_two_of_small`](lean/HadwigerAndPlane/HadwigerAndPlane/CapCount.lean#L45), [`isClique_capGraph_self`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L182), [`isClique_capGraph_of_avoid`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L188), [`card_le_cm_capGraph`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L193), [`two_pow_le_eight_mul_cm_of_card`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L199), [`card_lt_of_eight_mul_cm_add_four_lt`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L213), [`exists_mem_of_eight_mul_cm_add_four_lt`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L222) |
| Theorem 10 | Quadric, odd-weight and threshold classes satisfy `2ⁿ ≤ 4 cm`; the greedy law and the codimension-three law give `2ⁿ ≤ 8 cm`; translation-invariant holes reduce to these graphs | [`card_le_four_mul_cm_of_quadric`](lean/HadwigerAndPlane/HadwigerAndPlane/CapGraph.lean#L322), [`two_pow_le_four_mul_cm_of_odd`](lean/HadwigerAndPlane/HadwigerAndPlane/CapWeight.lean#L75), [`two_pow_le_four_mul_cm_of_weight`](lean/HadwigerAndPlane/HadwigerAndPlane/CapWeight.lean#L91), [`le_weight_of_threshold_subset`](lean/HadwigerAndPlane/HadwigerAndPlane/CapThresholdUnion.lean#L27), [`two_pow_le_four_mul_cm_of_threshold_subset`](lean/HadwigerAndPlane/HadwigerAndPlane/CapThresholdUnion.lean#L73), [`capPlanes`](lean/HadwigerAndPlane/HadwigerAndPlane/CapGreedy.lean#L34), [`sum_card_capPlanes`](lean/HadwigerAndPlane/HadwigerAndPlane/CapGreedy.lean#L53), [`le_cm_of_directions`](lean/HadwigerAndPlane/HadwigerAndPlane/CapGreedy.lean#L194), [`two_pow_le_eight_mul_cm_of_sq_le`](lean/HadwigerAndPlane/HadwigerAndPlane/CapGreedy.lean#L224), [`two_pow_le_eight_mul_cm_of_weight`](lean/HadwigerAndPlane/HadwigerAndPlane/CapWeightThree.lean#L29), [`two_pow_le_eight_mul_cm_of_threshold_subset`](lean/HadwigerAndPlane/HadwigerAndPlane/CapWeightThree.lean#L121), [`cm_le_of_equiv`](lean/HadwigerAndPlane/HadwigerAndPlane/CapHoleBridge.lean#L26), [`cm_capGraph_le_holeGraph`](lean/HadwigerAndPlane/HadwigerAndPlane/CapHoleBridge.lean#L73), [`two_pow_le_eight_mul_cm_holeGraph`](lean/HadwigerAndPlane/HadwigerAndPlane/CapHoleBridge.lean#L88) |
| Theorem 11 | A proper seven-colouring of the plane; no proper two-colouring | [`exists_properColouring_seven`](lean/HadwigerAndPlane/HadwigerAndPlane/BrickSeven.lean#L176), [`brickColour`](lean/HadwigerAndPlane/HadwigerAndPlane/BrickSeven.lean#L33), [`brickColour_proper`](lean/HadwigerAndPlane/HadwigerAndPlane/BrickSeven.lean#L67), [`not_exists_properColouring_two`](lean/HadwigerAndPlane/HadwigerAndPlane/Sanity.lean#L216), [`plane_iff_chromaticNumber`](lean/HadwigerAndPlane/HadwigerAndPlane/Sanity.lean#L143), [`PlaneChromaticSeven`](lean/HadwigerAndPlane/HadwigerAndPlane/Statement.lean#L64), [`Statement`](lean/HadwigerAndPlane/HadwigerAndPlane/Statement.lean#L69), [`Plane`](lean/HadwigerAndPlane/HadwigerAndPlane/Statement.lean#L49), [`IsProperColouring`](lean/HadwigerAndPlane/HadwigerAndPlane/Statement.lean#L53) |
| Proposition 12 | A measurable proper colouring is a weak measurable colouring | [`IsWeakMeasurableColouring`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/Palette.lean#L64), [`isWeakMeasurableColouring_of_proper`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/Palette.lean#L110) |
| Theorem 13 | The palette transfer: (5.2), density zero, (5.3), (5.7) | [`IsWeakMeasurableColouring.exists_palette_transfer`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/PaletteTransfer.lean#L135), [`ae_disjoint_palette_sixty`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/PaletteSixty.lean#L22) |
| Theorem 14 | The arc case of palette transport is the measurable six-colour question; its data are satisfiable | [`D7ArcColouring`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ArcColouringLevel.lean#L112), [`d7ArcColouring_iff`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ArcColouringLevel.lean#L128), [`exists_arc_binary_data`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ArcColouringLevel.lean#L84), [`palette_transport_arc_data_satisfiable`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/PaletteArcWitness.lean#L131) |
| Theorem 15 | A realized triple gives a unit annulus coloured outside it | [`realizedAnnulus`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulus.lean#L395), [`ae_circle_avoids_of_realized`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ArcColouringLevel.lean#L148), [`circleSum`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusArea.lean#L41), [`volume_image_circleSum_le`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusArea.lean#L67), [`exists_circleSum_near`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusCover.lean#L153), [`realizedAnnulus_hyps_witness`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusTLA.lean#L54) |
| Theorem 16 | The three-label annulus law gives the realized palette bound | [`TLA`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusTLA.lean#L28), [`M1Realized`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusTLA.lean#L37), [`m1Realized_of_tla`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusTLA.lean#L44), [`PaletteBoundSix`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/Palette.lean#L104), [`IsPaletteFamily`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/Palette.lean#L92) |
| Theorem 17 | List certificates: rigid motions, compactness, cores without proper four-colourings; the circle-parity law and the off-circle core | [`ListCert`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusRigid.lean#L31), [`exists_listColouring_of_share`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusRigid.lean#L240), [`tla_of_listCert`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusRigid.lean#L320), [`tla_of_listCert_triple`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusRigid.lean#L387), [`m1Realized_of_listCert`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusRigid.lean#L392), [`exists_colouring_of_finite_lists`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCompact.lean#L29), [`listCert_iff`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCompact.lean#L51), [`tla_of_not_colourable`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCompact.lean#L74), [`exists_circleTriple_of_not_tla`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCompact.lean#L91), [`exists_proper_of_not_tla`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCompact.lean#L98), [`not_fourColourable_of_listCert`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCore.lean#L21), [`exists_core_of_listCert`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCore.lean#L74), [`cube_neg_of_unit`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCircle.lean#L75), [`circleSide_ne`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCircle.lean#L98), [`exists_circlePair_colouring`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCircle.lean#L122), [`not_fourColourable_offCircle_of_listCert`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCircle.lean#L172), [`exists_offCore_of_listCert`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCircle.lean#L185), [`col_ne_of_norm_sqrt_three`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCircle.lean#L220) |
| Theorem 18 | Chords of the unit circle: the sum law, the separation law `‖p + q‖² ∈ {0, 3}`, independence of the two neighbours, the chain law, the half-neighbourhood reduction for pairs | [`IsCircleTwoColouring`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/CircleChordParity.lean#L38), [`norm_add_sq_of_unit`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/CircleChordParity.lean#L48), [`eq_add_of_chord`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/CircleChordParity.lean#L58), [`forall_col_ne_iff`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/CircleChordParity.lean#L357), [`exists_circleTwoColouring_of_chord`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/CircleChordParity.lean#L382), [`exists_forced_of_chain`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/CircleChordParity.lean#L411), [`circleThree_of_halfNeighbour`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/CircleChordParity.lean#L461) |

The plane question is also stated in the second project:
[`Statement`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/Statement.lean#L38), [`statement_iff_chromaticNumber`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/Sanity.lean#L36), [`exists_properColouring_seven`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/BrickSeven.lean#L176).

**Argued outside Lean.** The raw supersaturation assumption at all scales in Theorem 7(c); the remark
after Theorem 7 of the note: Theorem 7(b) at one admissible `N`, Theorem 6 and Theorem 3 compose on paper
to a refutation of `HadwigerFromSeven` (three checked theorems, chained on paper), whereas Theorem 7(c) is
the conditional chain of checked implications `holeSparseFamily_of_rawSupersat`,
`sparseTouchingFamily_of_holes`, `counterexampleFamily_of_sparse` and `not_hadwigerFromSeven_of_family`
(not a single theorem); the reading of the OpenAI comparator statement `exists_counterexamples` (openai/math,
commit 231fff3d8) as `¬ HadwigerFromSeven`; the remarks on the next formulas.

**Credits.** OpenAI, *A counterexample to Hadwiger's conjecture* and *The Euclidean plane is not
five-colorable* (unrefereed preprints, 23 September 2026, [github.com/openai/math](https://github.com/openai/math)): the definitions and the
statements reproved here were read from them; their Lean code is not used. The docstring of the Hadwiger–Nelson
statement quotes the problem text of formal-conjectures (Google DeepMind, Apache-2.0,
`ErdosProblems/508.lean`); the Lean text is written independently. No third-party code is copied. Cited, not read: Z. Dvořák, S. Norin and J. Turcotte, arXiv:2612.22338 (unrefereed preprint, 14 December 2026);
S. Norin, arXiv:2612.26943 (unrefereed preprint, 16 December 2026); J. Fox, SIAM J. Discrete Math. 24 (2010)
1313-1321; Chen and Deng, Graphs Combin. 41 (2025) 107, [arXiv:2409.05920](https://arxiv.org/abs/2409.05920); Ankan Sadhu,
*The Füredi–Gyárfás–Simonyi Conjecture for t ≤ 42* (unrefereed preprint, 22 September 2026),
[Zenodo 10.5281/zenodo.22896747](https://doi.org/10.5281/zenodo.22896747); N. G. de Bruijn and P. Erdős,
Indag. Math. 13 (1951) 371-373.

[Guide](GUIDE.pdf) · [Research note](hadwiger-matching-reduction-plane-seven.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

```sh
cd lean/HadwigerAndPlane && lake exe cache get && lake build
cd ../HadwigerNelsonSeven && lake exe cache get && lake build
```

Lean `v4.33.1`, mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The note is `hadwiger-matching-reduction-plane-seven.pdf`
(source `note.tex`); the guide for readers outside the field is `GUIDE.pdf`.

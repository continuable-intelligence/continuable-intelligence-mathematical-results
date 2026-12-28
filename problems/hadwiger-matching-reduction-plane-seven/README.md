# Hadwiger's conjecture through graphs of independence number two, and the chromatic number of the plane

Hadwiger's conjecture (1943) asks whether every finite graph with no `K_t` minor is `(t − 1)`-colourable. The cases through `t = 6` are known, the last by Robertson, Seymour and Thomas (1993). On 23 September 2026 [OpenAI](https://github.com/openai/math) reported counterexamples for some `t ≥ 7` and, in a separate preprint, a lower bound of six for the chromatic number of the plane. Both preprints include Lean formalizations and are unrefereed. Our proofs use neither claim as a premise.

At `t = 7` the conjectured target is six colours. [Dvořák, Norin and Turcotte](https://arxiv.org/abs/2612.22338v1) (14 December 2026, Theorem 1.1) obtain seven for graphs with no `K₇` minor, leaving the six-colour question open. [Norin](https://arxiv.org/abs/2612.26943v1) (16 December 2026) obtains `3t − 2` colours for graphs with no `K_(t+1)` minor. These are unrefereed preprints.

The Hadwiger–Nelson problem ([Erdős 508](https://www.erdosproblems.com/508)) asks how many colours the plane needs if points one unit apart must differ. The lower bound of five is due to [de Grey](https://arxiv.org/abs/1804.02385), the upper bound of seven to Isbell. The reported September lower bound would narrow the range to `6 ≤ χ(ℝ²) ≤ 7`.

Our matching criterion and list representation reduce the search for a graph of independence number at most two satisfying `8 cm + 4 < m` to lists in binary vector spaces. For whole Cayley complements of sum-free sets, we prove `2ⁿ ≤ 8 cm(Γ_S)` for `3 ≤ n ≤ 17` and in further ranges below. For `n ≥ 3` the general bound reduces to a class of complete sets in dimensions at least 18. For the plane we relate six-colourings to an annulus law, finite list certificates and finite sets near the unit circle. The raw supersaturation result is conditional. The paper identifies the steps composed outside Lean.

## Our contribution

Throughout, G is a finite simple graph on m vertices, α(G) its independence number and cm(G) its connected
matching number (the largest number of pairwise disjoint edges any two of which are joined by an edge);
Γ_S is the complement of the Cayley graph of S ⊆ F₂ⁿ. We list the theorems alongside related results.

- **Matching threshold (Theorem 3).** If α(G) ≤ 2 and 8 cm(G) + 4 < m, then t = χ(G) ≥ 7, G has no K_t minor and is not (t − 1)-colourable (`not_hadwigerFromSeven_of_cm`). The implication also gives a conditional route to the reported counterexample conclusion. Related result from OpenAI's Hadwiger preprint, Proposition 3.5, states the case cm(G) < m/100; the threshold is where its minor bound falls below m/2 ≤ χ(G).
- **Explicit bounds for every order (Proposition 4).** if α(G) ≤ 2 and c = cm(G), then m ≤ 2c(c + 1) + 2, and m ≤ c(c + 1) when 4c + 3 ≤ m (`card_le_two_mul_cm_mul_succ`, `card_le_cm_mul_cm_succ`). Neighbour: [Fox (2010)](https://doi.org/10.1137/090766814) gives cm(G) at least of order m^{4/5} log^{1/5} m, stronger for large m, with constants not made explicit.
- **Matching certificate (Proposition 5).** if α(G) ≤ 2 and a matching covers all but two vertices, each edge with at most seven common non-neighbours, then m ≤ 8 cm(G) + 2 (`card_le_eight_mul_cm_add_two_of_matching`). Neighbour: Morningstar (Zenodo, 2026, not refereed) bounds cm(G) from below by a pairing probability summed over all edges; Proposition 5 is a deterministic bound from one matching.
- **Hole relation (Theorem 6).** the hole relation is symmetric, loopless for injective maps U_i, and triangle-free for a symmetric form T without injectivity (`isHole_parity`, `indepNum_holeGraph_le_two`). Neighbour: OpenAI's Lemma 2.2 states the three properties with every U_i injective.
- **Finite transfer (Theorem 7(a)).** raw supersaturation at one scale with n_K (C(m, k) M^{−k} + m^{2k} B^{−k}) < 1 gives a list whose position graph has cm < m/100 (`exists_cm_lt_of_rawSupersatAt`). Neighbour: the transfer lemma of OpenAI's Lean library, with the error term (|A × A| + 1)^L (2^m (2/M)^k + m^{2k} D^{−k}).
- **Sum-free Cayley complements (Theorem 9(b)–(d), (f), (g)).** For a nonzero direction d outside S, sets of points whose distinct pairwise sums avoid d and S ∩ (S + d) have size at most cm(Γ_S). In particular such a direction gives |S| ≤ 2 cm for sum-free S. For sum-free S the inequality |S|² + 7|S| < 8(|V| − 1) gives |V| ≤ 8 cm + 2 (`card_le_cm_of_coset`, `card_le_cm_of_sumAvoid`, `card_le_eight_mul_cm_add_two_of_small`).
- **Class exclusions (Theorem 10).** For n ≥ 2, a nonempty sum-free quadric {Q = 1} or a nonempty set of odd-weight vectors gives 2ⁿ ≤ 4 cm(Γ_S). The threshold classes satisfy the bounds under the ranges in Theorem 10 below. For n ≥ 3 the greedy bound 2ⁿ ≤ 8 cm(Γ_S) holds if 4|S| + 4 ≤ 2ⁿ and |S|² ≤ 2^⌊n/2⌋ 2^(n−1). For translation-invariant holes the position graph of an enumeration inherits these bounds (`card_le_four_mul_cm_of_quadric`, `two_pow_le_four_mul_cm_of_odd`, `two_pow_le_four_mul_cm_of_threshold_subset`, `two_pow_le_eight_mul_cm_of_sq_le`, `cm_capGraph_le_holeGraph`). The objects: Costa, Luu, Wood and Yip ([arXiv:2512.17114](https://arxiv.org/abs/2512.17114)) ask Hadwiger's conjecture for Cayley graphs of sum-free sets and prove it for inflations of the Clebsch complement.
- **List form (Theorem 11).** a graph on m vertices with α ≤ 2 and 8 cm + 4 < m exists iff some sum-free S ⊆ F₂ᵐ and an injective list of m points give a list graph with 8 cm + 4 < m; the touching-matching count inequality N_k(Γ_S) C(|V| − 2k, m − 2k) < C(|V|, m) with 8k ≤ m + 3 gives such a list and refutes Hadwiger's conjecture; at |V| = 8k the inequality is cm(Γ_S) < k (`exists_graph_iff_exists_cap_list`, `not_hadwigerFromSeven_of_cap_subset_count`, `subset_count_iff_cm_lt_of_card_eq_eight_mul`).
- **Small dimensions (Theorem 12).** For every sum-free S in a binary vector space of order 2ⁿ, 3 ≤ n ≤ 17 gives 2ⁿ ≤ 8 cm(Γ_S). The weaker exclusion of 8 cm + 4 < 2ⁿ holds for every n ≤ 17 (`two_pow_le_eight_mul_cm_of_le_seventeen`, `two_pow_fourteen_le_cm_of_seventeen`). Chen and Deng's matching verification covers the bound for 3 ≤ n ≤ 7. Sadhu's extension below would cover n = 8 as well.
- **Every dimension (Theorem 13).** for sum-free S, the band law at n ≥ 6 with 5·2ⁿ ≤ 64|S|, the sparse law at n ≥ 3 with 8|S|⁴ ≤ 2³ⁿ and Markov's threshold at n ≥ 3 give 2ⁿ ≤ 8 cm(Γ_S); lift, partner and edge-class laws (`two_pow_le_eight_mul_cm_of_five_mul_le`, `two_pow_le_eight_mul_cm_of_sparse`, `two_pow_le_eight_mul_cm_of_markov`).
- **Descent and one class (Theorems 14, 15).** a witness descends to a complete aperiodic witness in a dimension m ≥ 18; the bound for all sum-free sets is equivalent to the bound on one class 𝒞_n of complete sets with n ≥ 18 (`exists_section_complete_witness_of_eighteen`, `capBound_iff_class`).
- **Laws of a witness (Theorems 16, 17).** a witness lies on no quadric, has |S ∩ (S + d)| ≥ 28 at every outer direction (≥ 76 when saturated at index 16), and fails the direction, coset, level and base laws (`eq_zero_of_const_of_lt`, `twenty_eight_le_card_filter_of_eight_mul_cm_lt`, `seventy_six_le_card_filter_of_saturated`, `mul_card_le_cm_of_coset_mass`).
- **Constructions excluded (Theorem 18).** layered doublings, two-layer sets with a quadric layer and complete graph sets are no witnesses (`not_eight_mul_cm_lt_layeredDoubling`, `two_mul_card_le_eight_mul_cm_twoLayer_of_sq_lt`, `card_le_two_of_graph_of_cap`). Neighbour: the doubling construction of complete binary caps of Davydov and Tombak (1989), of which the layered doubling is a layered variant.
- **Caps of PG(5,4) (Theorems 19, 21(b)–(h)).** for shifted graph sets with nonempty sum-free C over a cap P the bound holds through |P| = 146 (the last three cases chain checked lemmas on paper); in this class at 144 ≤ |P| ≤ 159 a counterexample needs a 2-saturated 22-point cap of PG(4,4) obeying fixed moment, plane and solid laws (`card_le_eight_mul_cm_of_pointBase_shift_of_le`, `exists_sectionCount_le_twenty_one_of_card_eq_one_forty_six`, `exists_sectionCap_capLawsTwentyTwo`, `capLawsTwentyTwo_of_twoSaturated`). The range: the largest known cap of PG(5,4) has 126 points (Glynn, 1999), and 159 is the known upper bound (Thas, [arXiv:1702.01097](https://arxiv.org/abs/1702.01097), Theorem 4.3).
- **Incidence identities (Theorem 20).** section counts of a cap of PG(N,4) through a point and through ρ-closed subspaces, with the secant counts σ, τ, α, the plane sums and the quotient-plane sums (`sum_sectionCount_pair_point`, `sum_sectionCount_pair_annihilator`, `quotientPlane_lineLaws`). Neighbour: the standard equations of caps, which count all hyperplane sections (double counting of point–hyperplane incidences; e.g. Kurz, Landjev and Rousseva, [arXiv:2108.04871](https://arxiv.org/abs/2108.04871)).
- **Moment tests at 42 points (Theorem 22).** the degree-four moment test admits the moments of 42 points of PG(4,4), and a plane-row solution at 42 points is refuted by pair counts (`zero_le_section_value_forty_two`, `not_capPairLaw_flagMeasure`). Neighbour: Edel and Bierbrauer ([Des. Codes Cryptogr. 16, 1999](https://doi.org/10.1023/A:1008389013117)) proved that 41 is the largest size of a cap in PG(4,4).
- **Counting (Theorem 23).** the touching-matching count obeys a clique law, and the count inequality fails on dense sets, on sets with many zero directions and on cubic sets (`card_mul_descFactorial_le_card_mul_touching_count`, `choose_le_touching_count_mul_choose`, `not_subset_count_of_zeroDirections`).
- **Proper is weak (Proposition 25).** a measurable proper colouring of the plane is itself a weak measurable colouring (`isWeakMeasurableColouring_of_proper`). Neighbour: immediate from Definition 1.2 of OpenAI's plane preprint, whose Proposition 4.2 produces some weak measurable colouring from any proper colouring.
- **Arc case for six colours (Theorem 27).** the arc case of palette transport holds iff the plane has no measurable weak six-colouring, and its arc data are satisfiable (`d7ArcColouring_iff`, `palette_transport_arc_data_satisfiable`). Neighbour: the binary centres of OpenAI's plane preprint, Section 5.3, for five colours.
- **Realized annulus (Theorem 28).** a palette set realized on directions of positive measure gives a unit annulus asymptotically coloured outside it (`realizedAnnulus`). Neighbour: OpenAI's Lemma 5.2, and the proof of Proposition 7.1 of Wu and Peng (Zenodo, 2026, not refereed), where a realized four-set confines a unit circle to the complementary pair.
- **Annulus law to palette bound (Theorem 29).** the three-label annulus law gives the six-label palette bound in realized form (`m1Realized_of_tla`). Neighbour: OpenAI's Proposition 5.6 bounds palettes by two for five colours; Wu and Peng's Proposition 7.1 bounds them by three for six colours.
- **List certificates (Theorem 30(a), (b), (d), (e), (g), (h)).** one finite certificate for one triple gives the annulus law; if the law fails, the plane has a proper six-colouring; the points of a certificate off the unit circle have no proper four-colouring (`tla_of_listCert_triple`, `exists_proper_of_not_tla`, `not_fourColourable_offCircle_of_listCert`).
- **Circle chords (Theorem 31(b)–(e)).** every circle two-colouring separates p and q iff |p + q|² ∈ {0, 3}; other chords admit both patterns; a chain forces a colour outside the pair; the half-neighbour test (`forall_col_ne_iff`, `exists_circleTwoColouring_of_chord`, `exists_forced_of_chain`, `circleThree_of_halfNeighbour`).
- **Circle pairs (Theorem 32).** the circle law for triples gives the law for pairs; the law for one pair gives a finite set off the unit circle with no proper four-colouring; the half-neighbour hypothesis gives a finite set in the disc of radius 2 with no proper five-colouring; the plane has a proper nine-colouring with the unit circle in two colours (`circleThree_of_circleFour`, `exists_offCore_of_circlePair`, `discSix_of_halfSix`, `exists_properColouring_nine_circleTwo`).

## Known results re-proved in Lean

The results below have earlier counterparts. We cite the existing statements and identify the transfer hypotheses used in this project.

- **Lemma 1** (minor bound 3h ≤ m + 4 cm(G) + 2): OpenAI, *A counterexample to Hadwiger's conjecture*, Proposition 3.5 (`three_mul_le_of_hasCliqueMinor`).
- **Lemma 2** (χ ≥ m/α): classical; stated e.g. by Costa, Luu, Wood and Yip, [arXiv:2512.17114](https://arxiv.org/abs/2512.17114) (`card_le_two_mul_of_colorable`).
- **Proposition 4, clique and threshold clauses.** The clique bound follows from [Cambie, Lemma 2.1](https://arxiv.org/abs/2108.10303) by restricting to 4c + 3 vertices (`cliqueNum_le_cm`). Lean proves m ≥ 69 and c ≥ 8 under α ≤ 2 and 8c + 4 < m (`le_card_and_le_cm_of_lt`). [Chen and Deng](https://arxiv.org/abs/2409.05920) verify the Füredi–Gyárfás–Simonyi conjecture through t = 22. [Ankan Sadhu](https://doi.org/10.5281/zenodo.22896747) (22 September 2026, unrefereed preprint) reports a stronger verification through t = 42. To compare, a verification through T forces c ≥ T. Otherwise take 4(c + 1) − 1 vertices. Their induced subgraph has a connected matching of size c + 1 by the verification, or directly if complete, contradicting the definition of c. Thus m ≥ 8T + 5, giving m ≥ 181 for T = 22 and m ≥ 341 under Sadhu's claim. These literature comparisons are outside our Lean proof.
- **Theorem 7(b), (c).** The conclusions correspond to OpenAI's Theorem 1.1 and Corollary 1.2. We reprove the transfer conditionally on raw supersaturation at the prescribed scales (`exists_cm_lt_of_rawSupersat_holeData`, `holeSparseFamily_of_rawSupersat`, `not_hadwigerFromSeven_of_family`). The single-scale implication is composed on paper.
- **Proposition 8(a)–(c)**: the collision criterion, cell agreement and leaf min-entropy of OpenAI's Sections 4 and 7 (`collision_assembly_integrated`, `cell_hcell_of_bilinear`, `leaf_minentropy_tuple`).
- **Theorem 9(a)** (α(Γ_S) ≤ 2 for sum-free S): Costa, Luu, Wood and Yip, [arXiv:2512.17114](https://arxiv.org/abs/2512.17114), Section 4 (`indepNum_capGraph_le_two`).
- **Theorem 21(a)**: the standard equations of caps for a 22-cap of PG(4,4).
- **Theorem 24** (χ(ℝ²) ≤ 7, no proper two-colouring): Isbell; colourings by square tilings are attributed to Székely in formal-conjectures (`brickColour_proper`, `not_exists_properColouring_two`).
- **Theorem 26** (palette transfer): OpenAI, *The Euclidean plane is not five-colorable*, Lemma 5.2 and Corollary 5.4 (`IsWeakMeasurableColouring.exists_palette_transfer`, `ae_disjoint_palette_sixty`).
- **Theorem 30(c)** (certificates by compactness): [de Bruijn and Erdős (1951)](https://doi.org/10.1016/S1385-7258%2851%2950053-7), and for lists [Rado's selection principle (1949)](https://doi.org/10.4153/CJM-1949-031-1) (`listCert_iff`).

## Also proved in Lean

Textbook facts whose source was not located in this check: Proposition 8(d), independence of images in
quotients (`linearIndependent_mkQ_of_le`, `finrank_sup_span_of_indep_mkQ`); Theorem 9(e), the count
Σ_d |S ∩ (S + d)| = |S|²; Theorem 30(f), unit pairs on the unit circle are 60° apart, so its unit-distance graph is
bipartite (`cube_neg_of_unit`); Theorem 31(a), for distinct unit vectors `p` and `q`, any nonzero point at distance one from both is `p + q` (`eq_add_of_chord`).

## Result

Throughout, `G` is a finite simple graph on `m` vertices, `cm(G)` the largest number of pairwise
disjoint edges any two of which are joined by an edge, `h(G)` the Hadwiger number.

1. **Lemma 1.** If `G` has a `K_h` minor, then `3h ≤ m + 4 cm(G) + 2`.
2. **Lemma 2.** If `α(G) ≤ 2` and `G` is `k`-colourable, then `m ≤ 2k`.
3. **Theorem 3.** If `α(G) ≤ 2` and `8 cm(G) + 4 < m`, then `t = χ(G) ≥ 7`, `G` has no `K_t` minor and is
   not `(t − 1)`-colourable: Hadwiger's conjecture fails for some `t ≥ 7`.
4. **Proposition 4.** If `α(G) ≤ 2`, then `m ≤ 2c(c + 1) + 2` for `c = cm(G)`; with `4c + 3 ≤ m` every
   clique has at most `c` vertices and `m ≤ c(c + 1)`; with `8c + 4 < m` also `m ≥ 69` and `c ≥ 8`.
5. **Proposition 5.** For `α(G) ≤ 2`, a matching covering all but at most two vertices whose edges each have at most seven
   common non-neighbours gives `m ≤ 8 cm(G) + 2`.
6. **Theorem 6.** The hole relation of the OpenAI construction is symmetric, loopless for injective maps
   `U_i`, and triangle-free for a symmetric form `T`; every position graph then has `α ≤ 2`.
7. **Theorem 7.** (a) At one scale, the raw supersaturation inequality and the stated count condition give a list with `cm < m/100`.
   (b) For admissible hole data, raw supersaturation at `M = 2^1000`, `D = 4000g` gives such a list of length `m = 2^(1000gN)`.
   (c) If a family with fixed `g,b,j,r₀,J,h` satisfies (b) at arbitrarily large orders, the family implications give graphs of arbitrarily large order with `α ≤ 2` and `cm < m/100`, hence a counterexample for some `t ≥ 7`. The existence of those data is a hypothesis. The note separately chains (b), Theorem 6 and Theorem 3 at a single admissible scale.
8. **Proposition 8.** The collision lemmas of the construction: integration of the cell bound, cell agreement
   under the character dichotomy, leaf min-entropy of the peeling, and two quotient-rank identities.
9. **Theorem 9.** For `S ⊆ V` in a finite binary vector space, write `Γ_S` for the complement of `Cay(V,S)` and `T_d = S ∩ (S + d)`.
   For `d ≠ 0` outside `S`, any subgroup avoiding `d` and `T_d`, or set with all distinct pairwise sums outside `{d} ∪ T_d`, has size at most `cm(Γ_S)`.
   If `S` is sum-free, then `α(Γ_S) ≤ 2` and the existence of such a direction `d` gives `|S| ≤ 2 cm`.
   For all `S`, `Σ_d |T_d| = |S|²`. For sum-free `S`, `|S|² + 7|S| < 8(|V| − 1)` gives `|V| ≤ 8 cm + 2`.
   The sum-free set and every subgroup avoiding it are cliques, so `4 cm + 3 ≤ |V|` implies `|S| ≤ cm`. For `|V| = 2ⁿ` with `n ≥ 3`, a sum-free `S` with `|S| ≥ 2^(n−3)` gives `2ⁿ ≤ 8 cm`.
10. **Theorem 10.** Each of the following gives `2ⁿ ≤ 4 cm(Γ_S)`. A nonempty sum-free quadric `{Q = 1}` with `n ≥ 2`. A nonempty set of odd-weight vectors with `n ≥ 2`. A set of vectors of weight `> t` with `1 ≤ t < n` and `2n ≤ 3t + 2`. A sum-free set containing every vector of weight `> t` with `1 ≤ t < n` and `3t + 2 = 2n`.
    The bound `2ⁿ ≤ 8 cm(Γ_S)` holds for any `S` with `n ≥ 3`, `4|S| + 4 ≤ 2ⁿ` and `|S|² ≤ 2^⌊n/2⌋ 2^(n−1)`. It also holds when all weights exceed `t`, `1 ≤ t`, `t + 2 ≤ n` and `2n ≤ 3t + 5`, or when `S` is sum-free and contains every vector of weight `> t` with `2 ≤ t < n` and `3t + 1 ≤ 2n ≤ 3t + 2`. For holes given by `i + j ∈ S` on distinct points, the position graph of an enumeration has `cm ≥ cm(Γ_S)` and inherits these bounds under the same hypotheses.
11. **Theorem 11.** (a) For every `m`, a graph on `m` vertices with `α ≤ 2` and `8 cm + 4 < m` exists iff some sum-free
    `S ⊆ F₂ᵐ` and some injective list `o` of `m` points give a list graph (positions `p ≠ q` adjacent iff `o_p + o_q ∉ S`) with
    `8 cm + 4 < m`. (b) If `S` is sum-free in a finite `F₂`-space `V`, `8k ≤ m + 3` and
    `N_k(Γ_S) · C(|V| − 2k, m − 2k) < C(|V|, m)`, where `N_k` counts touching matchings with `k` edges, some list of `m` points
    has a list graph with `cm < k`, and Hadwiger's conjecture fails for some `t ≥ 7`. (c) At `|V| = 8k`, `k ≥ 1`,
    `8k ≤ m + 3`, `m ≤ |V|`, the inequality of (b) holds iff `cm(Γ_S) < k`.
12. **Theorem 12.** Call a sum-free `S` with `8 cm(Γ_S) + 4 < |V|` a witness. No sum-free set in an `F₂`-space with
    `2ⁿ` elements, `n ≤ 17`, is a witness, and `2ⁿ ≤ 8 cm(Γ_S)` for `3 ≤ n ≤ 17`; every sum-free set at `n = 13` with
    `798 ≤ |S| ≤ 1023` has `cm ≥ 1024`; at `n = 14, 15, 16, 17`, `cm(Γ_S) ≥ 2¹¹, 2¹², 2¹³, 2¹⁴`.
13. **Theorem 13.** For `S` sum-free, `|V| = 2ⁿ`: `n ≥ 6` and `5·2ⁿ ≤ 64|S|` give `2ⁿ ≤ 8 cm(Γ_S)` (band law);
    `n ≥ 3` and `8|S|⁴ ≤ 2³ⁿ` give it (sparse law); for every `S`, `n ≥ 3`, `β ≥ 1` and
    `(β + 1)(β² + 4|S| + 4) + 4|S|² ≤ 4(β + 1)2ⁿ` give it (Markov's threshold). Lift laws along a surjection `π` with
    `π(S)` inside a sum-free set. If each point in `A` has at most `Δ` other points of `A` with sum in `S` and `2|A| + (Δ+1)|S| ≤ |V|`, then `|A| ≤ cm(Γ_S)`. If `|S| + 2 ≤ |V|`, any cover of the edges of `Γ_S` by `F` classes of pairwise incident or non-touching edges has `|V| ≤ 8F`.
14. **Theorem 14.** A witness with `|V| = 2ⁿ` yields, for some `18 ≤ m ≤ n`, a complete witness `S₁` in a space of
    `2ᵐ` elements with every nonzero vector in `3S₁`, `64|S₁| < 5·2ᵐ`, `2ᵐ|S| ≤ 2ⁿ|S₁|`, and complete sections by
    subgroups of index at most four.
15. **Theorem 15.** "`2ⁿ ≤ 8 cm(Γ_S)` for every sum-free `S` and every `n ≥ 3`" holds iff it holds on the class `𝒞_n`
    (`n ≥ 18`): complete, every nonzero vector in `3S`, `64|S| < 5·2ⁿ`, and for every submodule `N ≠ 0` with `8|N| ≤ 2ⁿ`
    some `a, b, c ∈ S ∖ N` with `a + b + c ∈ N`. It also follows from the bound on the complete sets of dimension `n ≥ 18`
    with complete sections at index at most four, and on those that further fail the plane-mass, coset-mass, chain
    and Markov laws. On a class with complete sections, "every member has a subgroup of index at most eight avoiding
    `S ∩ (S + d)` and an outer `d`" holds iff the class is empty. Complete aperiodic sets with the triple
    condition exist in `F₂⁷`, and on no quadric with `2^(3k+1) ≤ 4 cm` in `F₂^(3k+1)`.
16. **Theorem 16.** A sum-free nonempty `S` with `8 cm(Γ_S) + 4 < |V|` lies on no quadric; for any `S` with
    `8 cm + 4 < |V|`, every function constant on `S` has, along every outer direction `d` of a subgroup `H` of index at most
    four, a point of `H` where its derivative vanishes; a rank-two derivative gives `|V| ≤ 8 cm`; a sum-free `S` with `8 cm < |V|` has
    `|S ∩ (S + d)| ≥ 28` at every outer `d`, `≥ 76` when saturated at index `16`, `≥ 174` under the index-32 hypothesis;
    a saturated set with `8 cm < |V| = 2ⁿ` and `64|S| < 5|V|` has `|S| ≥ 176` and `n ≥ 12`.
17. **Theorem 17.** Laws that give `|V| ≤ 8 cm(Γ_S)` (or `2|K| ≤ cm`, `r|K| ≤ cm`, `|V| ≤ 4 cm`): two directions
    with a coset free of planes, plane counts of directions avoided by a subgroup, the coset-mass law, the level law,
    the coset-level law, five laws at index `32`, dense cosets, averages over a subgroup, twisted matchings, and
    laws over a base `X` (a map `h : W → F₂²` with `h(d) = 0` off `T_d`; at most `13` representatives).
18. **Theorem 18.** Layered doublings are sum-free and never have `8 cm < |V|`; two-layer sets `A ⊕ B` have
    `cm(Γ_A) ≤ cm(Γ_{A⊕B})` and, with `B` on a nondegenerate quadric and `|A|² + 36|A| + 18 < 18|W|`,
    `2|W| ≤ 8 cm`; a complete graph set `{(x, F(x))}` has `|U| ≤ 2`; the twist criterion; the image-defect law.
19. **Theorem 19.** For a cap `P` of `PG(5,4)` (`|W| = 4096`) with base `X_P`: `(3|P| + 1)² + 27(3|P| + 1) < 28(|W| − 1)`
    gives `|W × U| ≤ 8 cm(Γ_S)` for every `S` over `X_P`; the shifted graph set with nonempty sum-free `C` has it for `|P| ≤ 143`; every cap with
    `|P| ∈ {144, 145, 146}` has a section `k_f ≤ 21`, and the note chains the section and matching lemmas to give the same bound for those shifted graph sets; at `146` and `147` residue
    laws for the sections; at `144 ≤ |P| ≤ 159` such a shifted graph set with `8 cm < |W × U|` has a section of exactly `22` points,
    `2`-saturated in `PG(4,4)`, obeying the laws `L₂₂`; two laws for sections with `k_f ≤ 22`.
20. **Theorem 20.** Incidence identities: `64 Σ k_f(k_f − 1) = |W|(|P|(|P| − 1) + 3σ(Q))` over the hyperplanes through a vector
    `Q`; the same through a subspace, with the bridge to secant counts; plane moments `21t`, `5t(t − 1)`, `(t)₃` at `|W| = 1024`;
    the count `|P ∩ V| = 2d(V) + e(V)` through a vector off `P`; line laws of the quotient plane of order four.
21. **Theorem 21.** The laws `L₂₂` of a `2`-saturated `22`-cap of `PG(4,4)`: three section moments; at least two
    secants through every point off `P` and nonnegative excess on every subspace; the solid sums `22 + 4a` and
    `106 + 42a + 2ε(V)` over the solids through a plane; every solid holds `1` to `10` points. Also
    `Σ (N₂(Q) − 4) = 330`, the projection laws, no elation with `10` points on its axis, and the eigenspace laws of
    order-three maps.
22. **Theorem 22.** A degree-four section certificate cannot exclude a cap of `42` points of `PG(4,4)` with sections
    `≤ 17`; a fixed rational flag measure satisfies the flag and plane rows at `42` and admits no pair counts; a fixed
    `17`-point sum-free set in `F₂⁸` meets the common kernel of every two functionals, with a parity law for sets of
    the same moments; the band inequality at `2¹⁹` fails for every `i`.
23. **Theorem 23.** For sum-free `S` in `W`: `|W| (|S|)_{2k} ≤ |S| N_k 2ᵏ k!`; the count inequality of Theorem 11 fails when
    `4k(k − 1)(2Δ + C(|S|, 2)) ≤ (2k − 1)|W|Δ`, `Δ = |W| − 1 − |S|`, when `2|W| ≤ 9kz` for `z` zero directions, and on
    cubic sets `{(x, x³)} × Z`; at `|V| = 8k` a family count below `|F|` gives `cm < k` on more than three quarters of the
    members, and a second-moment bound gives `|F| ≤` count.
24. **Theorem 24.** The brick colouring `(x, y) ↦ i + 5j mod 7`, `j = ⌊5y/3⌋`, `i = ⌊5x/4 − 2j/5⌋`, is a proper
    seven-colouring of the plane; there is no proper two-colouring; "no proper six-colouring and a proper
    seven-colouring" is `χ(ℝ²) = 7`.
25. **Proposition 25.** A measurable proper colouring is a weak measurable colouring (Definition 1.2 of the
    OpenAI plane preprint).
26. **Theorem 26.** Every measurable weak `k`-colouring has a measurable palette with (5.2), the density
    form, the transport law (5.3) and the hexagon law (5.7).
27. **Theorem 27.** The arc case of palette transport holds exactly when the plane has no measurable weak
    six-colouring, and its arc data are satisfiable by singleton palettes.
28. **Theorem 28.** A label set realized on directions of positive measure gives a unit annulus whose share
    in the complementary labels tends to `1`.
29. **Theorem 29.** The three-label annulus law gives the realized six-label palette bound.
30. **Theorem 30.** A finite list certificate for one triple gives the three-label annulus law; a certificate
    for `T₀` exists iff no proper six-colouring maps the unit circle into `T₀`; no proper six-colouring
    gives the law, and its failure gives a proper six-colouring; every certificate with the origin has no
    proper four-colouring. Unit pairs of the unit circle have opposite cubes, `w³ = −v³`, so the circle is
    bipartite; the points of a certificate off the unit circle have no proper four-colouring; with the circle
    coloured inside `{a, b}`, every point at distance `√3` from the origin avoids `a` and `b`.
31. **Theorem 31.** For `p ≠ q` on the unit circle: a point `x ≠ 0` at distance `1` from both is `p + q`;
    every two-colouring of the circle in `{a, b}`, proper on its unit pairs, separates `p` and `q` iff
    `‖p + q‖² ∈ {0, 3}`; for `0 < ‖x‖ < 2`, `‖x‖ ∉ {1, √3}` both a joining and a separating two-colouring
    exist; with the circle inside `{a, b}`, a chain on the circle with differently coloured ends has a chord
    point `p_i + p_{i+1}` outside `{a, b}`; and a finite set with no proper 5-colouring among the neighbours
    of the `a`-coloured circle points, for every such two-colouring, puts a point of the circle outside `{a, b}`.
32. **Theorem 32.** In a proper colouring with the unit circle inside `{a, b}`, the difference of two circle points of
    one colour avoids `a` and `b`; a list certificate for a set is one for each subset, and the circle law for triples
    gives it for pairs; the half-neighbour hypothesis of Theorem 31 for one pair gives a finite set in the closed disc
    of radius `2` with no proper five-colouring; the circle law for one pair gives a finite set off the unit circle with
    no proper four-colouring; the plane has a proper nine-colouring with the unit circle in two colours.

## How the proof works

- **Minor bound.** Branch sets of size one pair into edges and branch sets of size two are edges; together
  they form a touching matching, so `p + ⌊s/2⌋ ≤ cm` and `3h ≤ m + 2s + p ≤ m + 4 cm + 2`.
- **One graph.** With `α ≤ 2`, colour classes have at most two vertices, so `χ ≥ m/2`; and
  `(m + 4 cm + 2)/3 < m/2` is exactly `8 cm + 4 < m`.
- **Domination.** A maximum touching subfamily of a maximum matching dominates it; the fibre of each of its
  edges is touching (else an independent triple), which gives `m ≤ 2c(c + 1) + 2`; with at most seven common
  non-neighbours each fibre has at most three edges, which gives `m ≤ 8 cm + 2`.
- **Cliques.** If every vertex of a clique `K` has `|K|` neighbours outside `K`, Hall's theorem matches `K`
  out of itself, and the matched pairs touch through `K`; at `α ≤ 2` the non-neighbours of a vertex form a
  clique, so every clique has at most `cm` vertices once `4 cm + 3 ≤ m`, and a greedy clique gives
  `m ≤ cm (cm + 1)`, hence `m ≥ 69` and `cm ≥ 8` under `8 cm + 4 < m`.
- **No hole triangle.** The six identities of three pairwise holes, each evaluated at the witnesses of the
  other two, add up to `0 = 1` in `F₂` when `T` is symmetric.
- **Sum-free sets.** The pairs `{x, x + d}` with `d ∉ S` are edges of `Γ_S`; they touch iff `x + y ∉ S ∩ (S + d)`,
  so a subgroup avoiding `S ∩ (S + d)` and `d` gives a touching matching; a linear functional equal to `1`
  on `S` gives `|V| ≤ 4 cm`. Greedily, pairs fail to touch only on plane sets whose sizes sum to
  `|S ∩ (S + d)|²`, which gives `2ⁿ ≤ 8 cm` once `|S|² ≤ 2^⌊n/2⌋ 2^(n−1)`.
- **Bricks.** Bricks of size `4/5 × 3/5` have diameter `1`, and two bricks of one colour differ by
  `(a, b)` with `a + 5b ≡ 0 (mod 7)`; their gaps exceed `1`.
- **List certificates.** Rigid motions of a finite set into a thin annulus carry a weak colouring to proper
  colourings of the set; the union bound `3|V| vol(N_s ∖ c⁻¹T) < πs` leaves a motion with the unit circle in
  `T`. Tychonoff compactness turns "every finite set admits a colouring" into a colouring of the plane.
  Since `(1/2 ± i√3/2)³ = −1`, the side of `v³` flips on every unit pair of the circle; colouring the circle
  by two colours of the triple by side, and the rest by the other four colours, shows that the off-circle
  points of a certificate have no proper four-colouring.
- **Chords.** Two unit circles about `p`, `q` meet only in `0` and `p + q`. With `t = ⟨p, q⟩`,
  `Im(q³ p̄³) = s(4t² − 1)`; off `t ∈ {±1, ±1/2}` the side colourings anchored at `p` and at `q` disagree on
  the pair, so the circle alone forces a colour only at the centre and on the ring of radius `√3`.
- **Lists.** For a graph with `α ≤ 2` on `m` vertices, `S` is the set of `e_a + e_b` over its non-adjacent pairs; three such
  vectors with `1_A + 1_B = 1_C` are the pairs of an independent triple, so `S` is sum-free, and the list `p ↦ e_p` returns
  the graph. A touching matching of `k` edges lies in `C(|V| − 2k, m − 2k)` of the `m`-subsets, so the count inequality
  leaves an `m`-subset that carries none.
- **Small dimension.** Start cliques split by a functional, a greedy energy step, two starts on translates, and the
  band law; the lift laws carry a bound from a quotient, so a witness may be taken complete and aperiodic.
- **Every dimension.** The pairs `{x, x + d}` along the outer `d` minimizing `|T_d|` with a second direction `d + w`; the
  count `Σ_d |T_d| = |S|²` and Markov's inequality bound the heavy directions; the band `64|S| ≥ 5·2ⁿ` leaves one start.
- **Laws of a witness.** A quadric constant on `S` with value `1` at an outer `d` makes `B(·, d)` a functional with
  `d` in its kernel and `T_d` off it; moment laws over the dual and Farkas' lemma over `F₂` give a subgroup of index
  at most eight missing `T_d` once `|T_d| ≤ 27`; fourth moments raise the threshold under saturation.
- **Caps of PG(5,4).** Each point lies on `|W|/4` of the hyperplanes `A_f`, each pair on `|W|/16`, each triple of a cap
  on `|W|/64`; cubic and residue weights on these moments give a section with `k_f ≤ 21` up to `|P| = 146`, and
  one section of `22` points from `144` to `159`; inside it, pair counts through points, planes and solids give `L₂₂`.
- **Circle pairs.** `p − q` is at distance `1` from `p` and from `−q`; antipodes differ, so the colour of `p − q` is
  neither `a` nor `b`. The side colouring of the circle and a certificate for `{a, b}` leave no four-colouring off the circle.

## Formal verification

The two Lake projects under `lean/` prove the declarations in the table. The intended axiom bound for both projects allows only `propext`, `Classical.choice` and `Quot.sound`. Some steps evaluate finite objects with `decide`. Theorem 7 is conditional on raw supersaturation. The single-scale deduction, the remark after Theorem 10 and the three cases of Theorem 19(c) specified below are composed on paper.

| Statement | What it says | Lean declaration |
|---|---|---|
| Lemma 1 | A `K_h` minor gives `3h ≤ m + 4 cm(G) + 2` | [`three_mul_le_of_hasCliqueMinor`](lean/HadwigerAndPlane/HadwigerAndPlane/FamilyReduce.lean#L85), [`HasCliqueMinor`](lean/HadwigerAndPlane/HadwigerAndPlane/Statement.lean#L43), [`IsTouchingMatching`](lean/HadwigerAndPlane/HadwigerAndPlane/Family.lean#L31), [`connectedMatchingNumber`](lean/HadwigerAndPlane/HadwigerAndPlane/Family.lean#L37) |
| Lemma 2 | `α(G) ≤ 2` and a `k`-colouring give `m ≤ 2k` | [`card_le_two_mul_of_colorable`](lean/HadwigerAndPlane/HadwigerAndPlane/FamilyReduce.lean#L236) |
| Theorem 3 | One graph with `α(G) ≤ 2` and `8 cm(G) + 4 < m` refutes Hadwiger's conjecture at `t = χ(G) ≥ 7` | [`not_hadwigerFromSeven_of_cm`](lean/HadwigerAndPlane/HadwigerAndPlane/TouchingDomination.lean#L281), [`hadwigerNumber`](lean/HadwigerAndPlane/HadwigerAndPlane/Family.lean#L26), [`HadwigerFromSeven`](lean/HadwigerAndPlane/HadwigerAndPlane/Statement.lean#L58) |
| Proposition 4 | At `α(G) ≤ 2`: `m ≤ 2c(c+1) + 2`; with `4c + 3 ≤ m` cliques have at most `c` vertices and `m ≤ c(c+1)`; with `8c + 4 < m` also `m ≥ 69`, `c ≥ 8` | [`card_le_two_mul_cm_mul_succ`](lean/HadwigerAndPlane/HadwigerAndPlane/TouchingDomination.lean#L192), [`cliqueNum_le_cm`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L160), [`card_le_cm_mul_cm_succ`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueGreedy.lean#L51), [`le_card_and_le_cm_of_lt`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueGreedy.lean#L65) |
| Proposition 5 | A matching certificate gives `m ≤ 8 cm(G) + 2` | [`card_le_eight_mul_cm_add_two_of_matching`](lean/HadwigerAndPlane/HadwigerAndPlane/TouchingMatchingLaw.lean#L117) |
| Theorem 6 | Hole relations of a symmetric form are triangle-free; position graphs have `α ≤ 2` | [`IsHole`](lean/HadwigerAndPlane/HadwigerAndPlane/Holes.lean#L111), [`isHole_parity`](lean/HadwigerAndPlane/HadwigerAndPlane/Holes.lean#L163), [`holeGraph`](lean/HadwigerAndPlane/HadwigerAndPlane/Holes.lean#L173), [`indepNum_holeGraph_le_two`](lean/HadwigerAndPlane/HadwigerAndPlane/Holes.lean#L201) |
| Theorem 7 | Conditional transfer from raw supersaturation. Part (c) requires admissible data at arbitrarily large orders. The single-scale deduction is on paper | [`rawSupersatAt`](lean/HadwigerAndPlane/HadwigerAndPlane/RawSupersat.lean#L40), [`exists_cm_lt_of_rawSupersatAt`](lean/HadwigerAndPlane/HadwigerAndPlane/RawSupersat.lean#L49), [`exists_cm_lt_of_rawSupersat_holeData`](lean/HadwigerAndPlane/HadwigerAndPlane/HoleData.lean#L258), [`holeSparseFamily_of_rawSupersat`](lean/HadwigerAndPlane/HadwigerAndPlane/HoleData.lean#L287), [`counterexampleFamily_of_sparse`](lean/HadwigerAndPlane/HadwigerAndPlane/FamilyReduce.lean#L255), [`not_hadwigerFromSeven_of_family`](lean/HadwigerAndPlane/HadwigerAndPlane/Family.lean#L81) |
| Proposition 8 | Collision lemmas: integration, cell agreement, leaf min-entropy, quotient rank | [`collision_assembly_integrated`](lean/HadwigerAndPlane/HadwigerAndPlane/CollisionIntegrate.lean#L143), [`cell_hcell_of_bilinear`](lean/HadwigerAndPlane/HadwigerAndPlane/CollisionHcell.lean#L72), [`CharDichotomy`](lean/HadwigerAndPlane/HadwigerAndPlane/CollisionHcell.lean#L48), [`leaf_minentropy_tuple`](lean/HadwigerAndPlane/HadwigerAndPlane/FramePinMove.lean#L338), [`linearIndependent_mkQ_of_le`](lean/HadwigerAndPlane/HadwigerAndPlane/CollisionQuotientRank.lean#L25), [`finrank_sup_span_of_indep_mkQ`](lean/HadwigerAndPlane/HadwigerAndPlane/CollisionQuotientRank.lean#L36) |
| Theorem 9 | For sum-free S the doubled matching bound on its size needs a nonzero direction outside S. The size threshold giving `2ⁿ ≤ 8 cm` requires `n ≥ 3` | [`capGraph`](lean/HadwigerAndPlane/HadwigerAndPlane/CapGraph.lean#L52), [`indepNum_capGraph_le_two`](lean/HadwigerAndPlane/HadwigerAndPlane/CapGraph.lean#L62), [`card_le_cm_of_coset`](lean/HadwigerAndPlane/HadwigerAndPlane/CapGraph.lean#L98), [`card_le_cm_of_sumAvoid`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSumAvoid.lean#L28), [`card_le_eight_mul_cm_add_two_of_small`](lean/HadwigerAndPlane/HadwigerAndPlane/CapCount.lean#L45), [`two_pow_le_eight_mul_cm_of_card`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L199) |
| Theorem 10 | Bounds for nonempty sum-free quadrics and nonempty odd-weight sets at `n ≥ 2`. Threshold ranges are specified in the result. The greedy bound requires `n ≥ 3` and both size inequalities | [`card_le_four_mul_cm_of_quadric`](lean/HadwigerAndPlane/HadwigerAndPlane/CapGraph.lean#L322), [`two_pow_le_four_mul_cm_of_odd`](lean/HadwigerAndPlane/HadwigerAndPlane/CapWeight.lean#L75), [`two_pow_le_four_mul_cm_of_threshold_subset`](lean/HadwigerAndPlane/HadwigerAndPlane/CapThresholdUnion.lean#L73), [`capPlanes`](lean/HadwigerAndPlane/HadwigerAndPlane/CapGreedy.lean#L34), [`two_pow_le_eight_mul_cm_of_sq_le`](lean/HadwigerAndPlane/HadwigerAndPlane/CapGreedy.lean#L224), [`cm_capGraph_le_holeGraph`](lean/HadwigerAndPlane/HadwigerAndPlane/CapHoleBridge.lean#L73) |
| Theorem 11 | Graphs with α ≤ 2 and 8 cm + 4 < m are exactly list graphs of sum-free sets; the touching-matching count inequality gives one; at \|V\| = 8k it is cm(Γ_S) < k | [`exists_graph_iff_exists_cap_list`](lean/HadwigerAndPlane/HadwigerAndPlane/CapListUniversal.lean#L199), [`not_hadwigerFromSeven_of_cap_subset_count`](lean/HadwigerAndPlane/HadwigerAndPlane/CapListSubsetCount.lean#L197), [`subset_count_iff_cm_lt_of_card_eq_eight_mul`](lean/HadwigerAndPlane/HadwigerAndPlane/CapLiftDirectionCount.lean#L236) |
| Theorem 12 | No witness with 2ⁿ ≤ 2¹⁷; cm(Γ_S) ≥ 2¹², 2¹³, 2¹⁴ at n = 15, 16, 17; the band at n = 13 | [`two_pow_le_eight_mul_cm_of_le_seventeen`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSeventeen.lean#L473), [`not_eight_mul_cm_add_four_lt_of_le_seventeen`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSeventeen.lean#L482), [`le_cm_of_thirteen_of_le_card`](lean/HadwigerAndPlane/HadwigerAndPlane/CapTranslatedStart.lean#L304), [`two_pow_eleven_le_cm_of_fourteen`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSumDirection.lean#L325), [`two_pow_fourteen_le_cm_of_seventeen`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSeventeen.lean#L465) |
| Theorem 13 | Band law for `n ≥ 6`, sparse and Markov laws for `n ≥ 3`, lift, partner and edge-cover bounds with their stated hypotheses | [`two_pow_le_eight_mul_cm_of_five_mul_le`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSumDirection.lean#L227), [`two_pow_le_eight_mul_cm_of_sparse`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSumsetStarts.lean#L185), [`two_pow_le_eight_mul_cm_of_markov`](lean/HadwigerAndPlane/HadwigerAndPlane/CapPlaneMass.lean#L255), [`card_le_eight_mul_cm_of_lift`](lean/HadwigerAndPlane/HadwigerAndPlane/CapLift.lean#L186), [`card_le_cm_of_partners`](lean/HadwigerAndPlane/HadwigerAndPlane/CapCliquePartners.lean#L116), [`card_le_eight_mul_of_cover_capGraph`](lean/HadwigerAndPlane/HadwigerAndPlane/CapEdgeClassCover.lean#L190) |
| Theorem 14 | A witness descends to a complete aperiodic witness in dimension m ≥ 18 with complete sections at index ≤ 4 | [`exists_section_complete_witness_of_eighteen`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSeventeen.lean#L512), [`exists_aperiodic_witness`](lean/HadwigerAndPlane/HadwigerAndPlane/CapPeriodQuotient.lean#L339) |
| Theorem 15 | The bound for all sum-free sets is equivalent to the bound on the class 𝒞_n, n ≥ 18; two further reductions; the vacuity law; members in dimensions 7 and 3k + 1 | [`capBound_iff_class`](lean/HadwigerAndPlane/HadwigerAndPlane/CapImageMargin.lean#L71), [`capBound_of_section_complete_of_eighteen`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSeventeen.lean#L534), [`capBound_of_chain_admission`](lean/HadwigerAndPlane/HadwigerAndPlane/CapCosetChain.lean#L488), [`zero_plane_iff_empty`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSectionCosets.lean#L109), [`exists_cap_triple_index_sixteen`](lean/HadwigerAndPlane/HadwigerAndPlane/CapTripleRepresentations.lean#L276), [`exists_complete_aperiodic_cap_on_no_quadric`](lean/HadwigerAndPlane/HadwigerAndPlane/CapThresholdQuadricFree.lean#L304) |
| Theorem 16 | A witness lies on no quadric; derivative and rank-two laws; \|T_d\| ≥ 28, ≥ 76 when saturated, ≥ 174 at index 32; \|S\| ≥ 176, n ≥ 12 | [`eq_zero_of_const_of_lt`](lean/HadwigerAndPlane/HadwigerAndPlane/CapQuadricDoubling.lean#L170), [`exists_derivative_eq_of_lt`](lean/HadwigerAndPlane/HadwigerAndPlane/CapDerivative.lean#L103), [`card_le_eight_mul_cm_of_rank_two`](lean/HadwigerAndPlane/HadwigerAndPlane/CapDerivative.lean#L152), [`twenty_eight_le_card_filter_of_eight_mul_cm_lt`](lean/HadwigerAndPlane/HadwigerAndPlane/CapOuterSecantCount.lean#L155), [`seventy_six_le_card_filter_of_saturated`](lean/HadwigerAndPlane/HadwigerAndPlane/CapBlockingQuartic.lean#L363), [`le_card_of_saturated_of_band`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSaturationCount.lean#L203), [`one_hundred_seventy_four_le_card_filter_of_index`](lean/HadwigerAndPlane/HadwigerAndPlane/CapAnnihilatorFlat.lean#L334) |
| Theorem 17 | Two directions, plane counts, coset mass, levels, coset levels, index 32, dense cosets, averages, twisted matchings, laws over a base | [`two_mul_card_le_cm_of_two_directions`](lean/HadwigerAndPlane/HadwigerAndPlane/CapTwoDirections.lean#L180), [`card_le_eight_mul_cm_of_plane_count_directions`](lean/HadwigerAndPlane/HadwigerAndPlane/CapPlaneCount.lean#L396), [`mul_card_le_cm_of_coset_mass`](lean/HadwigerAndPlane/HadwigerAndPlane/CapCosetMass.lean#L328), [`card_le_eight_mul_cm_of_level_sum`](lean/HadwigerAndPlane/HadwigerAndPlane/CapLevelDirections.lean#L92), [`coset_level_le_of_eight_mul_cm_lt`](lean/HadwigerAndPlane/HadwigerAndPlane/CapCosetExcess.lean#L259), [`card_le_eight_mul_cm_of_low_coset`](lean/HadwigerAndPlane/HadwigerAndPlane/CapLowCosetDirections.lean#L98), [`card_le_eight_mul_cm_of_dense_coset`](lean/HadwigerAndPlane/HadwigerAndPlane/CapEnergyCoset.lean#L213), [`card_le_four_mul_cm_of_average`](lean/HadwigerAndPlane/HadwigerAndPlane/CapMatchingAverage.lean#L436), [`card_le_cm_of_twisted`](lean/HadwigerAndPlane/HadwigerAndPlane/CapTwistedMatching.lean#L109), [`card_le_eight_mul_cm_of_index_four_avoid`](lean/HadwigerAndPlane/HadwigerAndPlane/CapPointConics.lean#L42) |
| Theorem 18 | Layered doublings, two-layer sets, complete graph sets and twists are no witnesses; the image-defect law | [`not_eight_mul_cm_lt_layeredDoubling`](lean/HadwigerAndPlane/HadwigerAndPlane/CapLayeredCoset.lean#L91), [`card_add_card_le_cm_twoLayer_of_dual`](lean/HadwigerAndPlane/HadwigerAndPlane/CapLayerMatchings.lean#L105), [`two_mul_card_le_eight_mul_cm_twoLayer_of_sq_lt`](lean/HadwigerAndPlane/HadwigerAndPlane/CapLightDirections.lean#L457), [`card_le_two_of_graph_of_cap`](lean/HadwigerAndPlane/HadwigerAndPlane/CapShiftFibre.lean#L94), [`exists_twist_iff`](lean/HadwigerAndPlane/HadwigerAndPlane/CapTwistSections.lean#L125), [`card_le_eight_mul_cm_image_add_defect`](lean/HadwigerAndPlane/HadwigerAndPlane/CapImageDefect.lean#L243) |
| Theorem 19 | Shifted graph sets with nonempty sum-free C. The bound through 146 uses a paper composition at 144–146. A violation at 144–159 forces a 2-saturated 22-point section obeying L₂₂ | [`card_le_eight_mul_cm_of_pointBase_of_le`](lean/HadwigerAndPlane/HadwigerAndPlane/CapFourScalarPoints.lean#L230), [`card_le_eight_mul_cm_of_pointBase_shift_of_le`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSectionMoments.lean#L571), [`exists_sectionCount_le_twenty_one_of_card_eq_one_forty_six`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSectionSplit.lean#L300), [`exists_pair_free_of_sectionCount_le`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSectionMoments.lean#L439), [`card_le_eight_mul_cm_of_shift_pair`](lean/HadwigerAndPlane/HadwigerAndPlane/CapShiftSection.lean#L110), [`sectionCount_residues_of_card_eq_one_forty_seven`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSectionResidueThree.lean#L143), [`exists_sectionCap_capLawsTwentyTwo`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSectionLaws.lean#L90), [`card_le_eight_mul_cm_of_solid_count`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSolidCount.lean#L292) |
| Theorem 20 | Incidence identities for caps of PG(n,4): pair counts through a point and a subspace, plane moments, solids through a vector, the quotient plane | [`sum_sectionCount_pair_point`](lean/HadwigerAndPlane/HadwigerAndPlane/CapPointMoments.lean#L156), [`sum_sectionCount_pair_annihilator`](lean/HadwigerAndPlane/HadwigerAndPlane/CapPlaneMoments.lean#L155), [`sum_solidPlanes_moments_1024`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSolidPlanes.lean#L449), [`split_plane_and_pencil`](lean/HadwigerAndPlane/HadwigerAndPlane/CapPencilSplit.lean#L177), [`quotientPlane_lineLaws`](lean/HadwigerAndPlane/HadwigerAndPlane/CapProjectionLaws.lean#L219) |
| Theorem 21 | The laws L₂₂ of a 2-saturated 22-cap of PG(4,4) and the laws of its projections, elations and order-three maps | [`CapLawsTwentyTwo`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSectionLaws.lean#L35), [`capLawsTwentyTwo_of_twoSaturated`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSectionLaws.lean#L59), [`sum_card_secantPairs_sub_four_eq`](lean/HadwigerAndPlane/HadwigerAndPlane/CapOrderThreeExcess.lean#L161), [`solidProjectionLaws_of_twoSaturated`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSolidProjection.lean#L373), [`false_of_elation_axis_ten`](lean/HadwigerAndPlane/HadwigerAndPlane/CapElationAxisTen.lean#L1013), [`eigen_ne_bot_of_twoSaturated`](lean/HadwigerAndPlane/HadwigerAndPlane/CapOrderThreeSplit.lean#L375) |
| Theorem 22 | Degree-four section certificates, the flag and pair laws at 42 points, a parity set in F₂⁸, the band at 2¹⁹ | [`zero_le_section_value_forty_two`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSectionMomentMeasure.lean#L33), [`not_capPairLaw_flagMeasure`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSolidPairLaw.lean#L45), [`exists_cap_seventeen_meets_ker_ker`](lean/HadwigerAndPlane/HadwigerAndPlane/CapParityBlocking.lean#L166), [`not_band_nineteen`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSumsetPowerTwo.lean#L251) |
| Theorem 23 | Clique law, sparse side, zero directions and cubic sets for the touching-matching count; family counts | [`card_mul_descFactorial_le_card_mul_touching_count`](lean/HadwigerAndPlane/HadwigerAndPlane/CapTranslateMatchingCount.lean#L228), [`choose_le_touching_count_mul_choose`](lean/HadwigerAndPlane/HadwigerAndPlane/CapTouchingExtension.lean#L421), [`not_subset_count_of_zeroDirections`](lean/HadwigerAndPlane/HadwigerAndPlane/CapZeroDirectionCount.lean#L318), [`not_subset_count_cubic`](lean/HadwigerAndPlane/HadwigerAndPlane/CapHeavyQuotientCount.lean#L365), [`card_le_count_of_pair_count`](lean/HadwigerAndPlane/HadwigerAndPlane/CapPairCount.lean#L183) |
| Theorem 24 | A proper seven-colouring of the plane; no proper two-colouring | [`exists_properColouring_seven`](lean/HadwigerAndPlane/HadwigerAndPlane/BrickSeven.lean#L176), [`brickColour`](lean/HadwigerAndPlane/HadwigerAndPlane/BrickSeven.lean#L33), [`brickColour_proper`](lean/HadwigerAndPlane/HadwigerAndPlane/BrickSeven.lean#L67), [`not_exists_properColouring_two`](lean/HadwigerAndPlane/HadwigerAndPlane/Sanity.lean#L216), [`PlaneChromaticSeven`](lean/HadwigerAndPlane/HadwigerAndPlane/Statement.lean#L64), [`Statement`](lean/HadwigerAndPlane/HadwigerAndPlane/Statement.lean#L69) |
| Proposition 25 | A measurable proper colouring is a weak measurable colouring | [`IsWeakMeasurableColouring`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/Palette.lean#L64), [`isWeakMeasurableColouring_of_proper`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/Palette.lean#L110) |
| Theorem 26 | The palette transfer: (5.2), density zero, (5.3), (5.7) | [`IsWeakMeasurableColouring.exists_palette_transfer`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/PaletteTransfer.lean#L135), [`ae_disjoint_palette_sixty`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/PaletteSixty.lean#L22) |
| Theorem 27 | The arc case of palette transport is the measurable six-colour question; its data are satisfiable | [`D7ArcColouring`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ArcColouringLevel.lean#L112), [`d7ArcColouring_iff`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ArcColouringLevel.lean#L128), [`palette_transport_arc_data_satisfiable`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/PaletteArcWitness.lean#L131) |
| Theorem 28 | A realized triple gives a unit annulus coloured outside it | [`realizedAnnulus`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulus.lean#L395), [`ae_circle_avoids_of_realized`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ArcColouringLevel.lean#L148) |
| Theorem 29 | The three-label annulus law gives the realized palette bound | [`TLA`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusTLA.lean#L28), [`M1Realized`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusTLA.lean#L37), [`m1Realized_of_tla`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusTLA.lean#L44) |
| Theorem 30 | List certificates: rigid motions, compactness, cores without proper four-colourings; the circle-parity law and the off-circle core | [`ListCert`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusRigid.lean#L31), [`tla_of_listCert_triple`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusRigid.lean#L387), [`listCert_iff`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCompact.lean#L51), [`exists_proper_of_not_tla`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCompact.lean#L98), [`not_fourColourable_of_listCert`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCore.lean#L21), [`cube_neg_of_unit`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCircle.lean#L75), [`not_fourColourable_offCircle_of_listCert`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCircle.lean#L172), [`col_ne_of_norm_sqrt_three`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCircle.lean#L220) |
| Theorem 31 | Chords of the unit circle: the sum law, the separation law `‖p + q‖² ∈ {0, 3}`, independence of the two neighbours, the chain law, the half-neighbourhood reduction for pairs | [`IsCircleTwoColouring`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/CircleChordParity.lean#L38), [`eq_add_of_chord`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/CircleChordParity.lean#L58), [`forall_col_ne_iff`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/CircleChordParity.lean#L357), [`exists_circleTwoColouring_of_chord`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/CircleChordParity.lean#L382), [`exists_forced_of_chain`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/CircleChordParity.lean#L411), [`circleThree_of_halfNeighbour`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/CircleChordParity.lean#L461) |
| Theorem 32 | Difference law; triple circle law gives the pair law; disc of radius 2; the pair law gives a finite set off the circle with no proper 4-colouring; nine colours with the circle in two | [`col_sub_ne_of_circle`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/CircleTwoCertificate.lean#L29), [`circleThree_of_circleFour`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/CircleTwoCertificate.lean#L64), [`discSix_of_halfSix`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/CircleTwoCertificate.lean#L78), [`exists_offCore_of_circlePair`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/CirclePairCore.lean#L21), [`exists_properColouring_nine_circleTwo`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/CircleTwoCertificate.lean#L94) |

The plane question is also stated in the second project:
[`Statement`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/Statement.lean#L38), [`statement_iff_chromaticNumber`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/Sanity.lean#L36), [`exists_properColouring_seven`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/BrickSeven.lean#L176).

**Further kernel statements.** The package also proves: the joint level-three lift system has a rational solution
at length `38` and rank `12` ([`exists_liftSystemThree_thirty_eight`](lean/HadwigerAndPlane/HadwigerAndPlane/CapJointLiftSystem.lean#L229)); five coplanar blocks of two parallel
classes of `AG(3,2)` force the planes `x₃ = 0` and `x₃ = 1` in characteristic `2` ([`det_eq_zero_of_affineEight_parallel`](lean/HadwigerAndPlane/HadwigerAndPlane/CapAffineEightCoplanar.lean#L41));
the weaker thresholds `15`, `30`, `68` of the saturated direction law ([`fifteen_le_card_filter_of_saturated`](lean/HadwigerAndPlane/HadwigerAndPlane/CapSaturatedDirections.lean#L136),
[`thirty_le_card_filter_of_saturated`](lean/HadwigerAndPlane/HadwigerAndPlane/CapBlockingDirections.lean#L179), [`sixty_eight_le_card_filter_of_saturated`](lean/HadwigerAndPlane/HadwigerAndPlane/CapBlockingCubic.lean#L328)); the law of pairwise free
directions ([`card_le_eight_mul_cm_of_free_pairs`](lean/HadwigerAndPlane/HadwigerAndPlane/CapFreePair.lean#L99)); the defect form of the zero-fibre law
([`card_ker_mul_card_le_cm_add_of_matching`](lean/HadwigerAndPlane/HadwigerAndPlane/CapLiftDefect.lean#L323)); the lift of a coset level and the pair-energy law
([`level_sum_add_lt_of_coset_level_sum`](lean/HadwigerAndPlane/HadwigerAndPlane/CapCosetLevelLift.lean#L114), [`pair_energy_gt_of_coset_level_sum_of_level_le`](lean/HadwigerAndPlane/HadwigerAndPlane/CapCosetPairEnergy.lean#L173)); the avoided directions
of one coset under saturation ([`card_filter_avoid_coset_le_card_add`](lean/HadwigerAndPlane/HadwigerAndPlane/CapAvoidCosetCover.lean#L129)); the plane law of the layer doubling
([`layerDoubling_plane`](lean/HadwigerAndPlane/HadwigerAndPlane/CapLayerDoubling.lean#L256)); and a nine-point set with no linear second coordinate ([`not_additive_nineCap`](lean/HadwigerAndPlane/HadwigerAndPlane/CapPointGraph.lean#L189)).

**Argued outside Lean.** Given the hypotheses of Theorem 7(b) at one admissible `N`, the note combines it with Theorems 6 and 3. The resulting order `m ≥ 2^1000` and `cm < m/100` imply `8 cm + 4 < m`. No unconditional raw supersaturation input at that scale is supplied. Other written steps are the remark after Theorem 10 and, in Theorem 19(c), at `|P| ∈ {144, 145, 146}`, the chaining of three checked
theorems (a section with `k_f ≤ 21`, the point with at most one pair, the bound); the reading of the OpenAI comparator
statement `exists_counterexamples` (openai/math, commit 231fff3d8) as `¬ HadwigerFromSeven`; the next formulas.

**Credits.** OpenAI, *A counterexample to Hadwiger's conjecture* and *The Euclidean plane is not
five-colorable* (preprints, 23 September 2026, github.com/openai/math): the definitions and the statements
reproved here were read from them; their Lean code is not used. Both main claims of these preprints are made with
Lean formalizations and have not been refereed; this package uses neither as a premise. The docstring of the Hadwiger–Nelson
statement quotes the problem text of formal-conjectures (Google DeepMind, Apache-2.0,
`ErdosProblems/508.lean`); the Lean text is written independently. No third-party code is copied. Read: S. Cambie, [arXiv:2108.10303](https://arxiv.org/abs/2108.10303); Costa, Luu, Wood and Yip,
[arXiv:2512.17114](https://arxiv.org/abs/2512.17114); Chen and Deng, Graphs Combin. 41 (2025) 107, [arXiv:2409.05920](https://arxiv.org/abs/2409.05920); C. O. Morningstar, Zenodo
[10.5281/zenodo.25403784](https://doi.org/10.5281/zenodo.25403784); P. Wu and Q. Peng, Zenodo [10.5281/zenodo.25036550](https://doi.org/10.5281/zenodo.25036550); S. Kurz, I. Landjev and A. Rousseva,
[arXiv:2108.04871](https://arxiv.org/abs/2108.04871); J. A. Thas, [arXiv:1702.01097](https://arxiv.org/abs/1702.01097). Cited, not read: J. Fox, [SIAM J. Discrete Math. 24 (2010)](https://doi.org/10.1137/090766814)
1313-1321; A. A. Davydov and L. M. Tombak, Problems Inform. Transmission 25 (1989) 265-275; Y. Edel and
J. Bierbrauer, [Des. Codes Cryptogr. 16 (1999) 151-160](https://doi.org/10.1023/A:1008389013117); D. G. Glynn, Utilitas Math. 55 (1999) 201-210; R. Rado,
[Canad. J. Math. 1 (1949) 337-343](https://doi.org/10.4153/CJM-1949-031-1); N. G. de Bruijn and P. Erdős, [Indag. Math. 13 (1951) 371-373](https://doi.org/10.1016/S1385-7258%2851%2950053-7).

## Next formulas

- One witness: a sum-free `S` with `8 cm(Γ_S) + 4 < 2ⁿ`; by Theorems 14–16 it may be taken in the class `𝒞_n`,
  `n ≥ 18`, on no quadric, with `|S ∩ (S + d)| ≥ 28` at every outer `d`. Or a list of `m` points of a sum-free set with
  `N_k(Γ_S) C(|V| − 2k, m − 2k) < C(|V|, m)` and `8k ≤ m + 3` (Theorem 11). Either refutes Hadwiger's conjecture by Theorem 3.
- In the other direction, `CB(18)`: every sum-free `S` in an `F₂`-space with `2¹⁸` elements has `cm(Γ_S) ≥ 2¹⁵`; the bound
  for all `n` is the bound on `𝒞_n` (Theorem 15).
- No `2`-saturated cap of `22` points in `PG(4,4)` satisfies the laws `L₂₂`; by Theorem 19 this gives
  `|W × U| ≤ 8 cm(Γ_S)` for the sets over caps of `PG(5,4)` with `144 ≤ |P| ≤ 159`.
- For the plane: the three-label annulus law, which a list certificate for one triple gives (Theorem 30); and, for one
  pair `{a, b}`, a finite set with no proper five-colouring among the neighbours of the `a`-coloured circle points, for
  every circle two-colouring (Theorem 31); by Theorem 32 such sets lie in the closed disc of radius `2`.

## Supporting declarations

These links give the intermediate results and definitions behind the arguments above. A definition records the meaning of a term or the precise claim under study.

For a finite graph G, write m for its order, α(G) for its independence number, c for its connected matching number and h(G) for its Hadwiger number. In the binary vector space of order 2ⁿ, Γ_S denotes the complement of the Cayley graph generated by S, c its connected matching number and T_d the set of s in S with s + d in S. The symbol # denotes cardinality. The final group concerns unit-distance colourings of the plane.

| Kind | Statement or definition | Lean declaration |
| --- | --- | --- |
| Theorem | For a graph of order m ≥ 13 with α(G) ≤ 2, the inequality 8c + 4 < m would refute Hadwiger’s conjecture at t = χ(G) ≥ 7. | [`HadwigerAndPlane.not_hadwigerFromSeven_of_one`](lean/HadwigerAndPlane/HadwigerAndPlane/TouchingDomination.lean#L262) |
| Theorem | A finite graph with h(G) < k = χ(G) and k ≥ 7 would be a counterexample at t = k. | [`HadwigerAndPlane.not_hadwigerFromSeven_of_graph`](lean/HadwigerAndPlane/HadwigerAndPlane/Family.lean#L69) |
| Theorem | If α(G) ≤ 2 and 8c + 4 < m, then m ≥ 37 and c ≥ 4. | [`HadwigerAndPlane.le_card_of_cm_lt`](lean/HadwigerAndPlane/HadwigerAndPlane/TouchingDomination.lean#L243) |
| Theorem | A clique of size r gives c ≥ r if each of its vertices has at least r neighbours outside it. | [`HadwigerAndPlane.card_le_cm_of_isClique_of_partners`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L41) |
| Theorem | A clique of size at least 2j gives c ≥ j. | [`HadwigerAndPlane.le_cm_of_two_mul_le_card_clique`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L78) |
| Theorem | A clique of size r gives c ≥ r if each of its vertices has at most D non-neighbours and 2r + D ≤ m. | [`HadwigerAndPlane.card_le_cm_of_isClique_of_room`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L95) |
| Theorem | If α(G) ≤ 2, the non-neighbours of any vertex form a clique. | [`HadwigerAndPlane.isClique_of_nonAdj`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L110) |
| Theorem | If α(G) ≤ 2, each vertex has at most 2c + 1 non-neighbours. | [`HadwigerAndPlane.card_nonAdj_le`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L138) |
| Theorem | If α(G) ≤ 2 and 4c + 3 ≤ m, every clique has size at most c. | [`HadwigerAndPlane.card_le_cm_of_isClique`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L148) |
| Theorem | If α(G) ≤ 2 and 8c + 4 < m, the clique number is at most c. | [`HadwigerAndPlane.cliqueNum_le_cm_of_lt`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L169) |
| Theorem | If each vertex has at most D non-neighbours, every set of w vertices contains a clique of size at least w/(D + 1). | [`HadwigerAndPlane.exists_isClique_card_le_mul`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueGreedy.lean#L26) |
| Definition | The proposed existence of arbitrarily large lists of length m with symmetric binary hole data and connected matching number below m/100 in the position graph. | [`HadwigerAndPlane.HoleSparseFamily`](lean/HadwigerAndPlane/HadwigerAndPlane/Holes.lean#L226) |
| Theorem | Such lists imply the existence of arbitrarily large graphs with α(G) ≤ 2 and c < m/100. | [`HadwigerAndPlane.sparseTouchingFamily_of_holes`](lean/HadwigerAndPlane/HadwigerAndPlane/Holes.lean#L233) |
| Definition | The assertion that graphs with α(G) ≤ 2 and c < m/100 exist for arbitrarily large m. | [`HadwigerAndPlane.SparseTouchingFamily`](lean/HadwigerAndPlane/HadwigerAndPlane/FamilyReduce.lean#L27) |
| Definition | The proposed family with α(G) ≤ 2, c < m/100 and h(G) < 26m/75 + 2/3 < m/2 ≤ χ(G) at arbitrarily large orders. | [`HadwigerAndPlane.CounterexampleFamily`](lean/HadwigerAndPlane/HadwigerAndPlane/Family.lean#L50) |
| Theorem | For sum-free S, a direction d ≠ 0 outside S gives #S ≤ 2c. | [`HadwigerAndPlane.card_le_two_mul_cm_of_cap`](lean/HadwigerAndPlane/HadwigerAndPlane/CapCount.lean#L83) |
| Theorem | Summing #T_d over all d gives (#S)². | [`HadwigerAndPlane.sum_card_filter_add_mem`](lean/HadwigerAndPlane/HadwigerAndPlane/CapCount.lean#L30) |
| Theorem | A sum-free set S is a clique of Γ_S. | [`HadwigerAndPlane.isClique_capGraph_self`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L182) |
| Theorem | A subset closed under addition and disjoint from S is a clique of Γ_S. | [`HadwigerAndPlane.isClique_capGraph_of_avoid`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L188) |
| Theorem | If S is sum-free and 4c + 3 ≤ 2ⁿ, then #S ≤ c. | [`HadwigerAndPlane.card_le_cm_capGraph`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L193) |
| Theorem | If n ≥ 3, S is sum-free and 8c + 4 < 2ⁿ, then #S < 2ⁿ⁻³. | [`HadwigerAndPlane.card_lt_of_eight_mul_cm_add_four_lt`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L213) |
| Theorem | If n ≥ 3, S is sum-free and 8c + 4 < 2ⁿ, then S meets every additive subgroup of size at least 2ⁿ⁻³. | [`HadwigerAndPlane.exists_mem_of_eight_mul_cm_add_four_lt`](lean/HadwigerAndPlane/HadwigerAndPlane/CliqueMatching.lean#L222) |
| Theorem | If every vector in S has weight greater than t, then 1 ≤ t < n and 2n ≤ 3t + 2 imply 2ⁿ ≤ 4c. | [`HadwigerAndPlane.two_pow_le_four_mul_cm_of_weight`](lean/HadwigerAndPlane/HadwigerAndPlane/CapWeight.lean#L91) |
| Theorem | If t < n and sum-free S contains every vector of weight greater than t, then its vectors have weight at least 2n − 2t − 1. | [`HadwigerAndPlane.le_weight_of_threshold_subset`](lean/HadwigerAndPlane/HadwigerAndPlane/CapThresholdUnion.lean#L27) |
| Theorem | For fixed d, summing the number of a with a, a + d, a + e, a + d + e in S over e gives (#T_d)². | [`HadwigerAndPlane.sum_card_capPlanes`](lean/HadwigerAndPlane/HadwigerAndPlane/CapGreedy.lean#L53) |
| Theorem | Let D be a nonempty set of nonzero directions outside S with (#T_d)² ≤ B for d in D. If k(B + 4 #D) ≤ 2ⁿ #D, then c ≥ k. | [`HadwigerAndPlane.le_cm_of_directions`](lean/HadwigerAndPlane/HadwigerAndPlane/CapGreedy.lean#L194) |
| Theorem | If all vectors in S have weight greater than t, with t ≥ 1, t + 2 ≤ n and 2n ≤ 3t + 5, then 2ⁿ ≤ 8c. | [`HadwigerAndPlane.two_pow_le_eight_mul_cm_of_weight`](lean/HadwigerAndPlane/HadwigerAndPlane/CapWeightThree.lean#L29) |
| Theorem | For sum-free S containing all vectors of weight greater than t, the conditions 2 ≤ t < n and 3t + 1 ≤ 2n ≤ 3t + 2 imply 2ⁿ ≤ 8c. | [`HadwigerAndPlane.two_pow_le_eight_mul_cm_of_threshold_subset`](lean/HadwigerAndPlane/HadwigerAndPlane/CapWeightThree.lean#L121) |
| Theorem | Pulling a finite graph back along a bijection of the vertex sets cannot decrease its connected matching number. | [`HadwigerAndPlane.cm_le_of_equiv`](lean/HadwigerAndPlane/HadwigerAndPlane/CapHoleBridge.lean#L26) |
| Theorem | If holes between distinct indices are given by membership of their sum in S, then n ≥ 3, 4 #S + 4 ≤ 2ⁿ and (#S)² ≤ 2^⌊n/2⌋ · 2ⁿ⁻¹ give 2ⁿ ≤ 8c for the hole graph on 2ⁿ positions. | [`HadwigerAndPlane.two_pow_le_eight_mul_cm_holeGraph`](lean/HadwigerAndPlane/HadwigerAndPlane/CapHoleBridge.lean#L88) |
| Theorem | The conjunction of a proper seven-colouring and the absence of a proper six-colouring is equivalent to chromatic number seven. | [`HadwigerAndPlane.plane_iff_chromaticNumber`](lean/HadwigerAndPlane/HadwigerAndPlane/Sanity.lean#L143) |
| Abbreviation | The Euclidean plane with its usual distance. | [`HadwigerAndPlane.Plane`](lean/HadwigerAndPlane/HadwigerAndPlane/Statement.lean#L49) |
| Definition | A proper colouring assigns different colours to points at distance one. | [`HadwigerAndPlane.IsProperColouring`](lean/HadwigerAndPlane/HadwigerAndPlane/Statement.lean#L53) |
| Theorem | For measurable palettes nonempty almost everywhere at each centre and 0 < d ≤ 1/40, a pair of distinct labels intersects the palettes almost everywhere on a positive-measure set of angles at x and on its prescribed preimage at x + (d,0). | [`HadwigerNelsonSeven.exists_arc_binary_data`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ArcColouringLevel.lean#L84) |
| Definition | The circle-sum map adds two unit direction vectors to a centre. | [`HadwigerNelsonSeven.circleSum`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusArea.lean#L41) |
| Theorem | The area of the image of a parameter set under the circle-sum map is at most four times its area. | [`HadwigerNelsonSeven.volume_image_circleSum_le`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusArea.lean#L67) |
| Theorem | Away from the two exceptional points, every point of a sufficiently thin unit annulus has a circle-sum representation with first angle within a constant times the half-width of the reference angle. | [`HadwigerNelsonSeven.exists_circleSum_near`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusCover.lean#L153) |
| Theorem | A constant colour and a disjoint constant triple of labels witness the hypotheses of the realized-annulus lemma. | [`HadwigerNelsonSeven.realizedAnnulus_hyps_witness`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusTLA.lean#L54) |
| Definition | The proposed bound of two labels almost everywhere in every maximal palette of a weak measurable six-colouring. | [`HadwigerNelsonSeven.PaletteBoundSix`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/Palette.lean#L104) |
| Definition | For each label, its measurable set of angles is the essential union of its positive trace sets. | [`HadwigerNelsonSeven.IsPaletteFamily`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/Palette.lean#L92) |
| Theorem | For a measurable weak six-colouring, a finite set V and a unit annulus of half-width s > 0, if 3 #V times the area outside the selected colours is below πs, V admits a proper six-colouring using those colours on its unit-circle points. | [`HadwigerNelsonSeven.exists_listColouring_of_share`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusRigid.lean#L240) |
| Theorem | List certificates for every triple imply the three-label annulus law. | [`HadwigerNelsonSeven.tla_of_listCert`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusRigid.lean#L320) |
| Theorem | A list certificate for one triple implies the realized palette bound. | [`HadwigerNelsonSeven.m1Realized_of_listCert`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/RealizedAnnulusRigid.lean#L392) |
| Theorem | If a list assignment with six available colours admits a proper list colouring on every finite set, it admits one on the whole plane. | [`HadwigerNelsonSeven.exists_colouring_of_finite_lists`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCompact.lean#L29) |
| Theorem | Nonexistence of a proper six-colouring of the plane implies the three-label annulus law. | [`HadwigerNelsonSeven.tla_of_not_colourable`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCompact.lean#L74) |
| Theorem | Failure of the three-label annulus law gives a proper six-colouring of the plane using at most three colours on the unit circle. | [`HadwigerNelsonSeven.exists_circleTriple_of_not_tla`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCompact.lean#L91) |
| Theorem | A list certificate for one triple implies the existence of a finite set containing the origin with no proper four-colouring. | [`HadwigerNelsonSeven.exists_core_of_listCert`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCore.lean#L74) |
| Theorem | Two unit-circle points at distance one lie on opposite sides in the circle partition. | [`HadwigerNelsonSeven.circleSide_ne`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCircle.lean#L98) |
| Theorem | If the points of a finite set off the unit circle admit a proper four-colouring, the set admits a proper six-colouring using only two prescribed distinct colours on the circle. | [`HadwigerNelsonSeven.exists_circlePair_colouring`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCircle.lean#L122) |
| Theorem | A list certificate for one triple gives a finite set disjoint from the unit circle with no proper four-colouring. | [`HadwigerNelsonSeven.exists_offCore_of_listCert`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/ListCertCircle.lean#L185) |
| Theorem | For unit vectors p and q, the squared norm of p + q is 2 + 2⟨p,q⟩. | [`HadwigerNelsonSeven.norm_add_sq_of_unit`](lean/HadwigerNelsonSeven/HadwigerNelsonSeven/CircleChordParity.lean#L48) |

## Build

```sh
cd lean/HadwigerAndPlane && lake exe cache get && lake build
cd ../HadwigerNelsonSeven && lake exe cache get && lake build
```
Lean `v4.33.1`, mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. See the [research note](hadwiger-matching-reduction-plane-seven.pdf) and [guide](GUIDE.pdf).

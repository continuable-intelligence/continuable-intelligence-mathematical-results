import HadwigerAndPlane.CapHeavyQuotientCount

set_option autoImplicit false

/-!
# Zero directions: dominating edges and the count of touching matchings

For a graph `G` on a finite vertex type write `E(G)` for its edges as two-element finsets and
`N_k(G)` for the number of touching matchings of size `k`. An edge `f` of a subgraph `H ≤ G`
dominates `G` when every vertex off `f` is adjacent in `G` to a point of `f`. Every matching of
dominating edges is a touching matching of `G`, and the extension law of `CapTouchingExtension`
counted over the edges of `H` alone has no untouched edges:
`N_k(G) |E(H)| ≤ (k + 1) N_(k+1)(G) + N_k(G) 2kΔ` with every degree of `H` at most `Δ`. For a
`d`-regular `H` on `N` vertices, iterated from `N_0 = 1`, it gives
`(N)_(2k) ≤ N_k(G) (m)_(2k)` whenever `8k ≤ m + 3`, `8k ≤ N` and `2N ≤ 9kd`.

For `S ⊆ W` in a finite `ZMod 2`-module, `δ` is a zero direction of `S` when `δ ≠ 0`, `δ ∉ S`
and `s + δ ∉ S` for every `s ∈ S`. Every edge `{u, u + δ}` of `capGraph S` along a zero
direction dominates it: a vertex `v` adjacent to neither point has `v + u ∈ S` and
`(v + u) + δ ∈ S`. The edges along zero directions are the edges of the graph `capGraph S'` with
`S'` the complement of the zero directions and `0`, regular of degree `z`, the number of zero
directions. So the count condition of `not_hadwigerFromSeven_of_cap_subset_count` fails on `S`
whenever `8k ≤ m + 3`, `8k ≤ |W|` and `2|W| ≤ 9kz`.

For `S = {(x, x ^ 3) : x ≠ 0} × Z` over a field with `q` elements every `((0, y), w)` with
`y ≠ 0` is a zero direction (the curve has one point over each abscissa), so `z ≥ (q - 1)|Z|`
and the count condition fails for every `k` with `2q ^ 2 ≤ 9k(q - 1)` and `8k ≤ q ^ 2 |Z|`.

* `card_edges_le_card_extension_add_of_dominating`,
  `touching_count_mul_card_edges_le_of_dominating`: the extension law with dominating edges.
* `descFactorial_step_le_of_dominating`, `descFactorial_le_touching_count_mul_of_dominating`,
  `not_subset_count_of_dominating`: the induction on `k` and the subset count.
* `zeroDirections`, `mem_zeroDirections`, `exists_adj_of_mem_zeroDirections`,
  `descFactorial_le_touching_count_mul_of_zeroDirections`, `not_subset_count_of_zeroDirections`:
  the zero directions of a set.
* `card_le_card_zeroDirections_cubic`, `not_subset_count_cubic_of_zeroDirections`: the cubic
  product.

No enumeration and no sample: one inclusion of edge sets, the double count of
`sum_card_extension_le`, one injection and one induction on `k`.
-/

namespace HadwigerAndPlane

open Finset

open scoped Classical in
/-- Every edge of `H ≤ G` that dominates `G` and misses the vertices of a touching matching `M`
of `G` extends `M`; every other edge of `H` meets a vertex of `M`. With every degree of `H` at
most `Δ`: `|E(H)| ≤ #ext(M) + 2|M|Δ`. -/
theorem card_edges_le_card_extension_add_of_dominating {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) {Δ : ℕ} (hHG : H ≤ G)
    (hdom : ∀ f ∈ ((univ : Finset V).powersetCard 2).filter fun f : Finset V => H.IsClique ↑f,
      ∀ v, v ∉ f → ∃ w ∈ f, G.Adj v w)
    (hdeg : ∀ u : V, (((univ : Finset V).powersetCard 2).filter
      fun f : Finset V => H.IsClique ↑f ∧ u ∈ f).card ≤ Δ)
    {M : Finset (Finset V)} (hM : IsTouchingMatching G M) :
    (((univ : Finset V).powersetCard 2).filter fun f : Finset V => H.IsClique ↑f).card ≤
      (((univ : Finset V).powersetCard 2).filter fun f : Finset V => G.IsClique ↑f ∧
        Disjoint f (M.biUnion id) ∧ ∀ e ∈ M, ∃ v ∈ e, ∃ w ∈ f, G.Adj v w).card +
        2 * M.card * Δ := by
  have hsub : ((univ : Finset V).powersetCard 2).filter (fun f : Finset V => H.IsClique ↑f) ⊆
      (((univ : Finset V).powersetCard 2).filter fun f : Finset V => G.IsClique ↑f ∧
        Disjoint f (M.biUnion id) ∧ ∀ e ∈ M, ∃ v ∈ e, ∃ w ∈ f, G.Adj v w) ∪
      ((M.biUnion id).biUnion fun u => ((univ : Finset V).powersetCard 2).filter
          fun f : Finset V => H.IsClique ↑f ∧ u ∈ f) := by
    intro f hf
    obtain ⟨hf2, hfc⟩ := mem_filter.1 hf
    by_cases hd : Disjoint f (M.biUnion id)
    · refine mem_union_left _ (mem_filter.2 ⟨hf2, SimpleGraph.IsClique.mono hHG hfc, hd,
        fun e he => ?_⟩)
      obtain ⟨v, hv⟩ := card_pos.1 (by rw [(hM.1 e he).1]; norm_num : 0 < e.card)
      have hvf : v ∉ f := fun h => disjoint_left.1 hd h (mem_biUnion.2 ⟨e, he, hv⟩)
      obtain ⟨w, hw, hvw⟩ := hdom f hf v hvf
      exact ⟨v, hv, w, hw, hvw⟩
    · obtain ⟨u, huf, huM⟩ := not_disjoint_iff.1 hd
      exact mem_union_right _ (mem_biUnion.2 ⟨u, huM, mem_filter.2 ⟨hf2, hfc, huf⟩⟩)
  have h1 : ((M.biUnion id).biUnion fun u => ((univ : Finset V).powersetCard 2).filter
      fun f : Finset V => H.IsClique ↑f ∧ u ∈ f).card ≤ 2 * M.card * Δ := by
    rw [← card_biUnion_of_isTouchingMatching hM]
    exact card_biUnion_le_card_mul _ _ _ fun u _ => hdeg u
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left h1 _

open scoped Classical in
/-- The extension law with dominating edges: for `H ≤ G` whose edges dominate `G` and every
degree of `H` at most `Δ`, `N_k(G) |E(H)| ≤ (k + 1) N_(k+1)(G) + N_k(G) 2kΔ`. -/
theorem touching_count_mul_card_edges_le_of_dominating {V : Type} [Fintype V]
    (G H : SimpleGraph V) {Δ : ℕ} (hHG : H ≤ G)
    (hdom : ∀ f ∈ ((univ : Finset V).powersetCard 2).filter fun f : Finset V => H.IsClique ↑f,
      ∀ v, v ∉ f → ∃ w ∈ f, G.Adj v w)
    (hdeg : ∀ u : V, (((univ : Finset V).powersetCard 2).filter
      fun f : Finset V => H.IsClique ↑f ∧ u ∈ f).card ≤ Δ)
    (k : ℕ) :
    (((univ : Finset (Finset V)).powersetCard k).filter fun M => IsTouchingMatching G M).card *
        (((univ : Finset V).powersetCard 2).filter fun f : Finset V => H.IsClique ↑f).card ≤
      (k + 1) * (((univ : Finset (Finset V)).powersetCard (k + 1)).filter
        fun M => IsTouchingMatching G M).card +
      (((univ : Finset (Finset V)).powersetCard k).filter fun M => IsTouchingMatching G M).card *
        (2 * k * Δ) := by
  classical
  set T := ((univ : Finset (Finset V)).powersetCard k).filter
    (fun M => IsTouchingMatching G M) with hT
  calc T.card * (((univ : Finset V).powersetCard 2).filter fun f : Finset V => H.IsClique ↑f).card
      = ∑ _M ∈ T, (((univ : Finset V).powersetCard 2).filter
          fun f : Finset V => H.IsClique ↑f).card := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ M ∈ T, ((((univ : Finset V).powersetCard 2).filter fun f : Finset V => G.IsClique ↑f ∧
          Disjoint f (M.biUnion id) ∧ ∀ e ∈ M, ∃ v ∈ e, ∃ w ∈ f, G.Adj v w).card +
          2 * k * Δ) := by
        refine sum_le_sum fun M hM => ?_
        obtain ⟨hMk, hTM⟩ := mem_filter.1 hM
        have h := card_edges_le_card_extension_add_of_dominating G H hHG hdom hdeg hTM
        rwa [(mem_powersetCard.1 hMk).2] at h
    _ = ∑ M ∈ T, (((univ : Finset V).powersetCard 2).filter fun f : Finset V => G.IsClique ↑f ∧
          Disjoint f (M.biUnion id) ∧ ∀ e ∈ M, ∃ v ∈ e, ∃ w ∈ f, G.Adj v w).card +
          T.card * (2 * k * Δ) := by rw [sum_add_distrib, sum_const, smul_eq_mul]
    _ ≤ _ := Nat.add_le_add_right (sum_card_extension_le G k) _

/-- One step of the induction on `k` with dominating edges: from `D ≤ A F`, the extension law
`A E ≤ (j + 1) B + A (2jd)`, `2E = Nd`, `8k ≤ N`, `2N ≤ 9kd`, `j < k` and `8k ≤ m + 3` the next
falling factorials compare, through
`2(j + 1)(N - 2j)(N - 2j - 1) ≤ 2kN² ≤ 9dNk² ≤ d(N - 4j)(m - 2j)(m - 2j - 1)`. -/
theorem descFactorial_step_le_of_dominating {A B D F E N d j k m : ℕ} (hjk : j + 1 ≤ k)
    (h8 : 8 * k ≤ m + 3) (hN : 8 * k ≤ N) (hd : 2 * N ≤ 9 * k * d) (hE : 2 * E = N * d)
    (hext : A * E ≤ (j + 1) * B + A * (2 * j * d)) (hD : D ≤ A * F) :
    (N - (2 * j + 1)) * ((N - 2 * j) * D) ≤ B * ((m - (2 * j + 1)) * ((m - 2 * j) * F)) := by
  obtain ⟨P, rfl⟩ : ∃ P, N = 4 * j + P := ⟨N - 4 * j, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, m = 2 * j + 1 + c := ⟨m - (2 * j + 1), by omega⟩
  rw [show 2 * j + 1 + c - (2 * j + 1) = c by omega, show 2 * j + 1 + c - 2 * j = c + 1 by omega]
  have hP : 4 * j + P ≤ 2 * P := by omega
  have key1 : A * d * P ≤ 2 * (j + 1) * B := by
    have h2 : 2 * (A * E) = A * ((4 * j + P) * d) := by rw [← hE]; ring
    nlinarith [hext, h2]
  have key2 : 18 * (k * k) ≤ c * (c + 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hc' : 6 * k' + 4 ≤ c := by omega
    nlinarith [Nat.mul_le_mul hc' hc']
  have key3 : 9 * k * (A * d * P) ≤ B * (c * (c + 1)) := by
    have h1 : A * d * P * (c * (c + 1)) ≤ 2 * k * B * (c * (c + 1)) := by
      apply Nat.mul_le_mul_right
      calc A * d * P ≤ 2 * (j + 1) * B := key1
        _ ≤ 2 * k * B := by apply Nat.mul_le_mul_right; omega
    have h2 : A * d * P * (18 * (k * k)) ≤ A * d * P * (c * (c + 1)) :=
      Nat.mul_le_mul_left _ key2
    have h3 : 2 * k * (9 * k * (A * d * P)) ≤ 2 * k * (B * (c * (c + 1))) := by
      calc 2 * k * (9 * k * (A * d * P)) = A * d * P * (18 * (k * k)) := by ring
        _ ≤ A * d * P * (c * (c + 1)) := h2
        _ ≤ 2 * k * B * (c * (c + 1)) := h1
        _ = 2 * k * (B * (c * (c + 1))) := by ring
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  have key4 : (4 * j + P) * (4 * j + P) * A ≤ B * (c * (c + 1)) := by
    calc (4 * j + P) * (4 * j + P) * A ≤ (2 * P) * (4 * j + P) * A := by
          apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_right _ hP
      _ = P * (2 * (4 * j + P)) * A := by ring
      _ ≤ P * (9 * k * d) * A := by
          apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ hd
      _ = 9 * k * (A * d * P) := by ring
      _ ≤ _ := key3
  calc (4 * j + P - (2 * j + 1)) * ((4 * j + P - 2 * j) * D)
      ≤ (4 * j + P) * ((4 * j + P) * D) :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    _ ≤ (4 * j + P) * ((4 * j + P) * (A * F)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hD)
    _ = (4 * j + P) * (4 * j + P) * A * F := by ring
    _ ≤ B * (c * (c + 1)) * F := Nat.mul_le_mul_right _ key4
    _ = B * (c * ((c + 1) * F)) := by ring

open scoped Classical in
/-- Dominating edges bound the count of touching matchings from below: for `H ≤ G` whose edges
dominate `G`, every degree of `H` at most `d`, `2|E(H)| = |V| d`, `8k ≤ m + 3`, `8k ≤ |V|` and
`2|V| ≤ 9kd`: `(|V|)_(2k) ≤ N_k(G) (m)_(2k)`. -/
theorem descFactorial_le_touching_count_mul_of_dominating {V : Type} [Fintype V]
    (G H : SimpleGraph V) {d : ℕ} (hHG : H ≤ G)
    (hdom : ∀ f ∈ ((univ : Finset V).powersetCard 2).filter fun f : Finset V => H.IsClique ↑f,
      ∀ v, v ∉ f → ∃ w ∈ f, G.Adj v w)
    (hdeg : ∀ u : V, (((univ : Finset V).powersetCard 2).filter
      fun f : Finset V => H.IsClique ↑f ∧ u ∈ f).card ≤ d)
    (hE : 2 * (((univ : Finset V).powersetCard 2).filter
      fun f : Finset V => H.IsClique ↑f).card = Fintype.card V * d)
    {k m : ℕ} (h8 : 8 * k ≤ m + 3) (hN : 8 * k ≤ Fintype.card V)
    (hd : 2 * Fintype.card V ≤ 9 * k * d) :
    (Fintype.card V).descFactorial (2 * k) ≤
      (((univ : Finset (Finset V)).powersetCard k).filter
        fun M => IsTouchingMatching G M).card * m.descFactorial (2 * k) := by
  have key : ∀ j, j ≤ k → (Fintype.card V).descFactorial (2 * j) ≤
      (((univ : Finset (Finset V)).powersetCard j).filter
        fun M => IsTouchingMatching G M).card * m.descFactorial (2 * j) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.mul_zero, Nat.descFactorial_zero, Nat.mul_one]
      exact one_le_touching_count_zero G
    | succ j ih =>
      intro hj
      have hD := ih (by omega)
      have hext := touching_count_mul_card_edges_le_of_dominating G H hHG hdom hdeg j
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
      simp only [Nat.descFactorial_succ]
      exact descFactorial_step_le_of_dominating hj h8 hN hd hE hext hD
  exact key k le_rfl

open scoped Classical in
/-- With dominating edges as in `descFactorial_le_touching_count_mul_of_dominating` the count
condition `N_k(G) C(|V| - 2k, m - 2k) < C(|V|, m)` fails. -/
theorem not_subset_count_of_dominating {V : Type} [Fintype V]
    (G H : SimpleGraph V) {d : ℕ} (hHG : H ≤ G)
    (hdom : ∀ f ∈ ((univ : Finset V).powersetCard 2).filter fun f : Finset V => H.IsClique ↑f,
      ∀ v, v ∉ f → ∃ w ∈ f, G.Adj v w)
    (hdeg : ∀ u : V, (((univ : Finset V).powersetCard 2).filter
      fun f : Finset V => H.IsClique ↑f ∧ u ∈ f).card ≤ d)
    (hE : 2 * (((univ : Finset V).powersetCard 2).filter
      fun f : Finset V => H.IsClique ↑f).card = Fintype.card V * d)
    {k m : ℕ} (h8 : 8 * k ≤ m + 3) (hN : 8 * k ≤ Fintype.card V)
    (hd : 2 * Fintype.card V ≤ 9 * k * d) :
    ¬ ((((univ : Finset (Finset V)).powersetCard k).filter
        fun M => IsTouchingMatching G M).card *
        (Fintype.card V - 2 * k).choose (m - 2 * k) < (Fintype.card V).choose m) := by
  intro hcount
  have hD := descFactorial_le_touching_count_mul_of_dominating G H hHG hdom hdeg hE
    (m := m) h8 hN hd
  exact absurd hcount (not_lt.2 (choose_le_mul_choose_of_descFactorial_le (by omega) hD))

open scoped Classical in
/-- The zero directions of `S`: `δ ≠ 0`, `δ ∉ S` and `s + δ ∉ S` for every `s ∈ S`. -/
noncomputable def zeroDirections {W : Type} [AddCommGroup W] [Fintype W] (S : Finset W) :
    Finset W :=
  (univ : Finset W).filter fun δ => δ ≠ 0 ∧ δ ∉ S ∧ ∀ s ∈ S, s + δ ∉ S

open scoped Classical in
/-- Membership in the zero directions. -/
theorem mem_zeroDirections {W : Type} [AddCommGroup W] [Fintype W] {S : Finset W} {δ : W} :
    δ ∈ zeroDirections S ↔ δ ≠ 0 ∧ δ ∉ S ∧ ∀ s ∈ S, s + δ ∉ S := by
  unfold zeroDirections
  exact ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, h⟩⟩

/-- An edge `{x, y}` with `x + y` a zero direction of `S` dominates `capGraph S`: a vertex `v`
off it adjacent to neither point has `v + x ∈ S` and `(v + x) + (x + y) = v + y ∈ S`. -/
theorem exists_adj_of_mem_zeroDirections {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] {S : Finset W} {x y v : W} (hxy : x + y ∈ zeroDirections S) (hvx : v ≠ x)
    (hvy : v ≠ y) : (capGraph S).Adj v x ∨ (capGraph S).Adj v y := by
  by_contra h
  rw [not_or] at h
  have hx : v + x ∈ S := by
    by_contra hx
    exact h.1 (capGraph_adj.2 ⟨hvx, hx⟩)
  have hy : v + y ∈ S := by
    by_contra hy
    exact h.2 (capGraph_adj.2 ⟨hvy, hy⟩)
  have hT := (mem_zeroDirections.1 hxy).2.2 (v + x) hx
  apply hT
  rw [show v + x + (x + y) = v + y by
    rw [add_assoc, ← add_assoc x x y, add_self_zmod_two, zero_add]]
  exact hy

open scoped Classical in
/-- Zero directions bound the count of touching matchings of `capGraph S` from below: with `z`
zero directions, `0 ∉ S`, `8k ≤ m + 3`, `8k ≤ |W|` and `2|W| ≤ 9kz`,
`(|W|)_(2k) ≤ N_k(capGraph S) (m)_(2k)`. The edges along zero directions are those of
`capGraph S'` with `S'` the complement of the zero directions and `0`, a `z`-regular subgraph. -/
theorem descFactorial_le_touching_count_mul_of_zeroDirections {W : Type} [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype W] {S : Finset W} (h0 : (0 : W) ∉ S) {k m : ℕ}
    (h8 : 8 * k ≤ m + 3) (hN : 8 * k ≤ Fintype.card W)
    (hd : 2 * Fintype.card W ≤ 9 * k * (zeroDirections S).card) :
    (Fintype.card W).descFactorial (2 * k) ≤
      (((univ : Finset (Finset W)).powersetCard k).filter
        fun M => IsTouchingMatching (capGraph S) M).card * m.descFactorial (2 * k) := by
  set S' := (univ : Finset W) \ insert 0 (zeroDirections S) with hS'
  have h0' : (0 : W) ∉ S' := fun h => (mem_sdiff.1 h).2 (mem_insert_self _ _)
  have hZ0 : (0 : W) ∉ zeroDirections S := fun h => (mem_zeroDirections.1 h).1 rfl
  have hcard : Fintype.card W - 1 - S'.card = (zeroDirections S).card := by
    have h1 : S'.card = Fintype.card W - ((zeroDirections S).card + 1) := by
      rw [hS', card_univ_sdiff, card_insert_of_notMem hZ0]
    have h2 : (insert (0 : W) (zeroDirections S)).card ≤ Fintype.card W := card_le_univ _
    rw [card_insert_of_notMem hZ0] at h2
    omega
  have hSS' : S ⊆ S' := by
    intro s hs
    refine mem_sdiff.2 ⟨mem_univ _, fun h => ?_⟩
    rcases mem_insert.1 h with h | h
    · exact h0 (h ▸ hs)
    · exact (mem_zeroDirections.1 h).2.1 hs
  refine descFactorial_le_touching_count_mul_of_dominating (capGraph S) (capGraph S')
    (d := (zeroDirections S).card) (capGraph_le_of_subset hSS') ?_ ?_ ?_ h8 hN hd
  · intro f hf v hv
    obtain ⟨hf2, hfc⟩ := mem_filter.1 hf
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hf2).2
    rw [coe_pair, SimpleGraph.isClique_pair] at hfc
    obtain ⟨-, hxyS'⟩ := capGraph_adj.1 (hfc hxy)
    have hz : x + y ∈ zeroDirections S := by
      have hin : x + y ∈ insert 0 (zeroDirections S) := by
        by_contra hc
        exact hxyS' (mem_sdiff.2 ⟨mem_univ _, hc⟩)
      rcases mem_insert.1 hin with h | h
      · exfalso
        apply hxy
        have hx := add_self_zmod_two x
        rw [← h] at hx
        exact add_left_cancel hx
      · exact h
    have hvx : v ≠ x := by
      rintro rfl
      exact hv (mem_insert_self _ _)
    have hvy : v ≠ y := by
      rintro rfl
      exact hv (mem_insert_of_mem (mem_singleton_self _))
    rcases exists_adj_of_mem_zeroDirections hz hvx hvy with h | h
    · exact ⟨x, mem_insert_self x {y}, h⟩
    · exact ⟨y, mem_insert_of_mem (mem_singleton_self y), h⟩
  · intro u
    rw [card_filter_mem_edges_capGraph h0' u, hcard]
  · rw [two_mul_card_edges_capGraph h0', hcard]

open scoped Classical in
/-- With `z` zero directions of `S`, `0 ∉ S`, `8k ≤ m + 3`, `8k ≤ |W|` and `2|W| ≤ 9kz` the count
condition of `not_hadwigerFromSeven_of_cap_subset_count` fails on `S`. -/
theorem not_subset_count_of_zeroDirections {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] {S : Finset W} (h0 : (0 : W) ∉ S) {k m : ℕ} (h8 : 8 * k ≤ m + 3)
    (hN : 8 * k ≤ Fintype.card W)
    (hd : 2 * Fintype.card W ≤ 9 * k * (zeroDirections S).card) :
    ¬ ((((univ : Finset (Finset W)).powersetCard k).filter
        fun M => IsTouchingMatching (capGraph S) M).card *
        (Fintype.card W - 2 * k).choose (m - 2 * k) < (Fintype.card W).choose m) := by
  intro hcount
  have hD := descFactorial_le_touching_count_mul_of_zeroDirections h0 (m := m) h8 hN hd
  exact absurd hcount (not_lt.2 (choose_le_mul_choose_of_descFactorial_le (by omega) hD))

open scoped Classical in
/-- The vertical directions `((0, y), w)`, `y ≠ 0`, are zero directions of
`{(x, x ^ 3) : x ≠ 0} × Z`: `(q - 1)|Z|` of them. -/
theorem card_le_card_zeroDirections_cubic {F Z : Type} [Field F] [Fintype F]
    [Module (ZMod 2) F] [AddCommGroup Z] [Module (ZMod 2) Z] [Fintype Z] :
    (Fintype.card F - 1) * Fintype.card Z ≤
      (zeroDirections (cubicPoints F ×ˢ (univ : Finset Z))).card := by
  have hcard : ((univ : Finset F).erase 0 ×ˢ (univ : Finset Z)).card =
      (Fintype.card F - 1) * Fintype.card Z := by
    rw [card_product, card_erase_of_mem (mem_univ _), card_univ, card_univ]
  rw [← hcard]
  refine card_le_card_of_injOn (fun p => (((0 : F), p.1), p.2)) ?_ ?_
  · intro p hp
    rw [mem_coe] at hp ⊢
    have hy0 : p.1 ≠ 0 := (mem_erase.1 (mem_product.1 hp).1).1
    refine mem_zeroDirections.2 ⟨?_, ?_, ?_⟩
    · intro h
      apply hy0
      have h' := congrArg (fun q : (F × F) × Z => q.1.2) h
      simpa using h'
    · intro h
      have h1 := (mem_product.1 h).1
      simp only [cubicPoints, mem_erase, mem_image, mem_univ, true_and] at h1
      obtain ⟨-, x, hx⟩ := h1
      have e1 := congrArg Prod.fst hx
      have e2 := congrArg Prod.snd hx
      simp only at e1 e2
      apply hy0
      rw [← e2, e1]
      ring
    · intro s hs h
      have h1 := (mem_product.1 hs).1
      have h2 := (mem_product.1 h).1
      simp only [cubicPoints, mem_erase, mem_image, mem_univ, true_and] at h1 h2
      obtain ⟨-, x, hx⟩ := h1
      obtain ⟨-, x', hx'⟩ := h2
      have e1 := congrArg Prod.fst hx'
      have e2 := congrArg Prod.snd hx'
      have f1 := congrArg Prod.fst hx
      have f2 := congrArg Prod.snd hx
      simp only [Prod.fst_add, Prod.snd_add, add_zero] at e1 e2 f1 f2
      apply hy0
      rw [e1, ← f1, f2] at e2
      linear_combination -e2
  · intro p _ p' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.2 h.2

open scoped Classical in
/-- The cubic product `S = {(x, x ^ 3) : x ≠ 0} × Z` over a field with `q` elements fails the count
condition of `not_hadwigerFromSeven_of_cap_subset_count` for every `k` with `8k ≤ m + 3`,
`8k ≤ q ^ 2 |Z|` and `2q ^ 2 ≤ 9k(q - 1)`, whatever the order of `Z`. -/
theorem not_subset_count_cubic_of_zeroDirections {F Z : Type} [Field F] [Fintype F]
    [Module (ZMod 2) F] [AddCommGroup Z] [Module (ZMod 2) Z] [Fintype Z] {k m : ℕ}
    (h8 : 8 * k ≤ m + 3) (hN : 8 * k ≤ Fintype.card F ^ 2 * Fintype.card Z)
    (hk : 2 * Fintype.card F ^ 2 ≤ 9 * k * (Fintype.card F - 1)) :
    ¬ ((((univ : Finset (Finset ((F × F) × Z))).powersetCard k).filter
        fun M => IsTouchingMatching (capGraph (cubicPoints F ×ˢ (univ : Finset Z))) M).card *
        (Fintype.card ((F × F) × Z) - 2 * k).choose (m - 2 * k) <
          (Fintype.card ((F × F) × Z)).choose m) := by
  have hW : Fintype.card ((F × F) × Z) = Fintype.card F ^ 2 * Fintype.card Z := by
    rw [Fintype.card_prod, Fintype.card_prod, sq]
  have h0 : (0 : (F × F) × Z) ∉ cubicPoints F ×ˢ (univ : Finset Z) :=
    fun h => zero_notMem_cubicPoints (mem_product.1 h).1
  refine not_subset_count_of_zeroDirections h0 h8 (by rw [hW]; exact hN) ?_
  rw [hW]
  calc 2 * (Fintype.card F ^ 2 * Fintype.card Z)
      = 2 * Fintype.card F ^ 2 * Fintype.card Z := by ring
    _ ≤ 9 * k * (Fintype.card F - 1) * Fintype.card Z := Nat.mul_le_mul_right _ hk
    _ = 9 * k * ((Fintype.card F - 1) * Fintype.card Z) := by ring
    _ ≤ 9 * k * (zeroDirections (cubicPoints F ×ˢ (univ : Finset Z))).card :=
        Nat.mul_le_mul_left _ card_le_card_zeroDirections_cubic

end HadwigerAndPlane

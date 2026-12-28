import HadwigerAndPlane.CapTouchingExtension

set_option autoImplicit false

/-!
# Touching matchings inside the translates of a cap

For a finset `A` of a finite type write `K_A` for a graph complete on `A` and empty off `A`
(`SimpleGraph.fromRel fun x y => x ∈ A ∧ y ∈ A`), and `N_k(G)` for the number of touching
matchings of `G` of size `k`. Every two-element subset of `A` off the `2k` vertices of a touching
matching of `K_A` extends it, so the extension count gives
`N_k(K_A) C(|A| - 2k, 2) ≤ (k + 1) N_(k+1)(K_A)` and, by induction from `N_0 = 1`,
`(|A|)_(2k) ≤ 2^k k! N_k(K_A)`.

For a cap `S` of a finite `ZMod 2`-module `W` every translate `v + S` is a clique of
`capGraph S`, so the touching matchings of `K_(v + S)` are touching matchings of `capGraph S`.
A touching matching of size `k ≥ 1` with a vertex `x` lies in `v + S` only for `v ∈ x - S`, so in
at most `|S|` translates. The double count of the pairs (translate, matching) gives
`|W| (|S|)_(2k) ≤ |S| N_k(capGraph S) 2^k k!`.

* `biUnion_subset_of_isTouchingMatching_complete`, `choose_le_card_extension_complete`,
  `touching_count_mul_choose_le_complete`, `descFactorial_le_touching_count_complete`: a graph
  complete on a finset and empty off it.
* `filter_touching_subset_of_complete`: a clique `A` of `G` carries the touching matchings of
  `K_A` into those of `G`.
* `capGraph_adj_of_mem_image_add`, `sum_card_filter_subset_image_add_le`: the translates of a cap
  and the double count.
* `card_mul_descFactorial_le_card_mul_touching_count`: the clique law.
* `descFactorial_le_touching_count_mul_of_translates`: the clique law gives
  `(|W|)_(2k) ≤ N_k(capGraph S) (m)_(2k)` whenever
  `|S| 2^k k! (|W|)_(2k) ≤ |W| (|S|)_(2k) (m)_(2k)`.

No enumeration and no sample: one double count and one induction on `k`.
-/

namespace HadwigerAndPlane

open Finset

section Complete

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- The vertices of a touching matching of a graph `K` complete on `A` and empty off `A` lie
in `A`. -/
theorem biUnion_subset_of_isTouchingMatching_complete {K : SimpleGraph V} {A : Finset V}
    (hK : ∀ x y, K.Adj x y ↔ x ≠ y ∧ x ∈ A ∧ y ∈ A) {M : Finset (Finset V)}
    (hM : IsTouchingMatching K M) : M.biUnion id ⊆ A := by
  intro x hx
  obtain ⟨e, he, hxe⟩ := mem_biUnion.1 hx
  obtain ⟨y, hxy, rfl⟩ := exists_eq_pair_of_mem (hM.1 e he).1 hxe
  have hadj : K.Adj x y := (hM.1 _ he).2 (mem_coe.2 (mem_insert_self x {y}))
    (mem_coe.2 (mem_insert_of_mem (mem_singleton_self y))) hxy
  exact ((hK x y).1 hadj).2.1

open scoped Classical in
/-- Every two-element subset of `A` off the vertices of a touching matching `M` of a graph
complete on `A` and empty off `A` extends `M`: at least `C(|A| - 2|M|, 2)` extending
edges. -/
theorem choose_le_card_extension_complete {K : SimpleGraph V} {A : Finset V}
    (hK : ∀ x y, K.Adj x y ↔ x ≠ y ∧ x ∈ A ∧ y ∈ A) {M : Finset (Finset V)}
    (hM : IsTouchingMatching K M) :
    (A.card - 2 * M.card).choose 2 ≤
      (((univ : Finset V).powersetCard 2).filter fun f : Finset V => K.IsClique ↑f ∧
        Disjoint f (M.biUnion id) ∧ ∀ e ∈ M, ∃ v ∈ e, ∃ w ∈ f, K.Adj v w).card := by
  have hsub := biUnion_subset_of_isTouchingMatching_complete hK hM
  have hcard : (A \ M.biUnion id).card = A.card - 2 * M.card := by
    rw [card_sdiff_of_subset hsub, card_biUnion_of_isTouchingMatching hM]
  rw [← hcard, ← card_powersetCard]
  refine card_le_card fun f hf => ?_
  obtain ⟨hfA, hf2⟩ := mem_powersetCard.1 hf
  refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ f, hf2⟩, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    exact (hK x y).2 ⟨hxy, (mem_sdiff.1 (hfA (mem_coe.1 hx))).1,
      (mem_sdiff.1 (hfA (mem_coe.1 hy))).1⟩
  · exact disjoint_left.2 fun x hx hxM => (mem_sdiff.1 (hfA hx)).2 hxM
  · intro e he
    obtain ⟨v, hv⟩ := card_pos.1 (by rw [(hM.1 e he).1]; norm_num : 0 < e.card)
    obtain ⟨w, hw⟩ := card_pos.1 (by rw [hf2]; norm_num : 0 < f.card)
    have hvM : v ∈ M.biUnion id := mem_biUnion.2 ⟨e, he, hv⟩
    have hwA := mem_sdiff.1 (hfA hw)
    exact ⟨v, hv, w, hw, (hK v w).2 ⟨fun h => hwA.2 (h ▸ hvM), hsub hvM, hwA.1⟩⟩

omit [DecidableEq V] in
open scoped Classical in
/-- The extension step on a graph `K` complete on `A` and empty off `A`:
`N_k(K) C(|A| - 2k, 2) ≤ (k + 1) N_(k+1)(K)`. -/
theorem touching_count_mul_choose_le_complete {K : SimpleGraph V} {A : Finset V}
    (hK : ∀ x y, K.Adj x y ↔ x ≠ y ∧ x ∈ A ∧ y ∈ A) (k : ℕ) :
    (((univ : Finset (Finset V)).powersetCard k).filter fun M => IsTouchingMatching K M).card *
        (A.card - 2 * k).choose 2 ≤
      (k + 1) * (((univ : Finset (Finset V)).powersetCard (k + 1)).filter fun M =>
        IsTouchingMatching K M).card := by
  classical
  calc (((univ : Finset (Finset V)).powersetCard k).filter fun M =>
        IsTouchingMatching K M).card * (A.card - 2 * k).choose 2
      = ∑ _M ∈ ((univ : Finset (Finset V)).powersetCard k).filter (fun M =>
          IsTouchingMatching K M), (A.card - 2 * k).choose 2 := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ M ∈ ((univ : Finset (Finset V)).powersetCard k).filter (fun M =>
          IsTouchingMatching K M),
          (((univ : Finset V).powersetCard 2).filter fun f : Finset V => K.IsClique ↑f ∧
            Disjoint f (M.biUnion id) ∧ ∀ e ∈ M, ∃ v ∈ e, ∃ w ∈ f, K.Adj v w).card := by
        refine sum_le_sum fun M hM => ?_
        obtain ⟨hMk, hTM⟩ := mem_filter.1 hM
        have h := choose_le_card_extension_complete hK hTM
        rwa [(mem_powersetCard.1 hMk).2] at h
    _ ≤ _ := sum_card_extension_le K k

omit [DecidableEq V] in
open scoped Classical in
/-- The matchings of a graph `K` complete on `A` and empty off `A`:
`(|A|)_(2k) ≤ 2^k k! N_k(K)`. -/
theorem descFactorial_le_touching_count_complete {K : SimpleGraph V} {A : Finset V}
    (hK : ∀ x y, K.Adj x y ↔ x ≠ y ∧ x ∈ A ∧ y ∈ A) (k : ℕ) :
    A.card.descFactorial (2 * k) ≤ 2 ^ k * k.factorial *
      (((univ : Finset (Finset V)).powersetCard k).filter fun M =>
        IsTouchingMatching K M).card := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Nat.descFactorial_zero, pow_zero, Nat.factorial_zero, Nat.one_mul]
    exact one_le_touching_count_zero K
  | succ k ih =>
    have hstep := touching_count_mul_choose_le_complete hK k
    have h2 : (A.card - 2 * k) * (A.card - 2 * k - 1) = 2 * (A.card - 2 * k).choose 2 := by
      rw [Nat.choose_two_right]
      exact (Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd).symm
    have hd : A.card.descFactorial (2 * (k + 1)) =
        (A.card - 2 * k) * (A.card - 2 * k - 1) * A.card.descFactorial (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.descFactorial_succ,
        Nat.descFactorial_succ, show A.card - (2 * k + 1) = A.card - 2 * k - 1 by omega]
      ring
    rw [hd, h2, Nat.factorial_succ, pow_succ]
    calc 2 * (A.card - 2 * k).choose 2 * A.card.descFactorial (2 * k)
        ≤ 2 * (A.card - 2 * k).choose 2 * (2 ^ k * k.factorial *
          (((univ : Finset (Finset V)).powersetCard k).filter fun M =>
            IsTouchingMatching K M).card) := Nat.mul_le_mul_left _ ih
      _ = 2 * 2 ^ k * k.factorial *
          ((((univ : Finset (Finset V)).powersetCard k).filter fun M =>
            IsTouchingMatching K M).card * (A.card - 2 * k).choose 2) := by ring
      _ ≤ 2 * 2 ^ k * k.factorial * ((k + 1) *
          (((univ : Finset (Finset V)).powersetCard (k + 1)).filter fun M =>
            IsTouchingMatching K M).card) := Nat.mul_le_mul_left _ hstep
      _ = _ := by ring

open scoped Classical in
/-- A clique `A` of `G` carries the touching matchings of a graph complete on `A` and empty
off `A` into the touching matchings of `G` with vertices in `A`. -/
theorem filter_touching_subset_of_complete {K G : SimpleGraph V} {A : Finset V}
    (hK : ∀ x y, K.Adj x y ↔ x ≠ y ∧ x ∈ A ∧ y ∈ A)
    (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) (k : ℕ) :
    ((univ : Finset (Finset V)).powersetCard k).filter (fun M => IsTouchingMatching K M) ⊆
      ((univ : Finset (Finset V)).powersetCard k).filter (fun M =>
        IsTouchingMatching G M ∧ M.biUnion id ⊆ A) := by
  intro M hM
  obtain ⟨hMk, hTM⟩ := mem_filter.1 hM
  have hKG : K ≤ G := fun x y h => by
    obtain ⟨hxy, hx, hy⟩ := (hK x y).1 h
    exact hA x hx y hy hxy
  refine mem_filter.2 ⟨hMk, ⟨fun e he => ⟨(hTM.1 e he).1, (hTM.1 e he).2.mono hKG⟩, hTM.2.1,
    fun e he f hf hef => ?_⟩, biUnion_subset_of_isTouchingMatching_complete hK hTM⟩
  obtain ⟨v, hv, w, hw, hvw⟩ := hTM.2.2 e he f hf hef
  exact ⟨v, hv, w, hw, hKG hvw⟩

end Complete


section Cap

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]

omit [Fintype W] in
open scoped Classical in
/-- A translate `v + S` of a cap `S` is a clique of `capGraph S`. -/
theorem capGraph_adj_of_mem_image_add {S : Finset W} (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (v : W) : ∀ x ∈ S.image (v + ·), ∀ y ∈ S.image (v + ·), x ≠ y → (capGraph S).Adj x y := by
  intro x hx y hy hxy
  obtain ⟨s, hs, hsx⟩ := mem_image.1 hx
  obtain ⟨t, ht, hty⟩ := mem_image.1 hy
  have hsx' : v + s = x := hsx
  have hty' : v + t = y := hty
  refine capGraph_adj.2 ⟨hxy, ?_⟩
  rw [← hsx', ← hty', add_add_add_comm, add_self_zmod_two, zero_add]
  exact hS s hs t ht

omit [Module (ZMod 2) W] in
open scoped Classical in
/-- A touching matching of size `k ≥ 1` lies in at most `|S|` translates `v + S`:
`Σ_v #{M : V(M) ⊆ v + S} ≤ |S| N_k(G)`. -/
theorem sum_card_filter_subset_image_add_le (G : SimpleGraph W) (S : Finset W) {k : ℕ}
    (hk : 1 ≤ k) :
    ∑ v : W, (((univ : Finset (Finset W)).powersetCard k).filter fun M =>
        IsTouchingMatching G M ∧ M.biUnion id ⊆ S.image (v + ·)).card ≤
      S.card * (((univ : Finset (Finset W)).powersetCard k).filter fun M =>
        IsTouchingMatching G M).card := by
  calc ∑ v : W, (((univ : Finset (Finset W)).powersetCard k).filter fun M =>
        IsTouchingMatching G M ∧ M.biUnion id ⊆ S.image (v + ·)).card
      = ∑ v : W, ((((univ : Finset (Finset W)).powersetCard k).filter fun M =>
          IsTouchingMatching G M).filter fun M => M.biUnion id ⊆ S.image (v + ·)).card := by
        refine sum_congr rfl fun v _ => ?_
        rw [filter_filter]
    _ = ∑ M ∈ ((univ : Finset (Finset W)).powersetCard k).filter (fun M =>
          IsTouchingMatching G M),
          ((univ : Finset W).filter fun v => M.biUnion id ⊆ S.image (v + ·)).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ ≤ ∑ _M ∈ ((univ : Finset (Finset W)).powersetCard k).filter (fun M =>
          IsTouchingMatching G M), S.card := by
        refine sum_le_sum fun M hM => ?_
        obtain ⟨hMk, hTM⟩ := mem_filter.1 hM
        obtain ⟨e, he⟩ := card_pos.1 (by rw [(mem_powersetCard.1 hMk).2]; omega : 0 < M.card)
        obtain ⟨x, hx⟩ := card_pos.1 (by rw [(hTM.1 e he).1]; norm_num : 0 < e.card)
        have hxM : x ∈ M.biUnion id := mem_biUnion.2 ⟨e, he, hx⟩
        calc ((univ : Finset W).filter fun v => M.biUnion id ⊆ S.image (v + ·)).card
            ≤ (S.image (x - ·)).card := by
              refine card_le_card fun v hv => ?_
              obtain ⟨s, hs, hsx⟩ := mem_image.1 ((mem_filter.1 hv).2 hxM)
              have hsx' : v + s = x := hsx
              refine mem_image.2 ⟨s, hs, ?_⟩
              show x - s = v
              rw [← hsx', add_sub_cancel_right]
          _ ≤ S.card := card_image_le
    _ = S.card * (((univ : Finset (Finset W)).powersetCard k).filter fun M =>
          IsTouchingMatching G M).card := by rw [sum_const, smul_eq_mul, mul_comm]

open scoped Classical in
/-- The clique law: for a cap `S` and `k ≥ 1`,
`|W| (|S|)_(2k) ≤ |S| N_k(capGraph S) 2^k k!`. -/
theorem card_mul_descFactorial_le_card_mul_touching_count {S : Finset W}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card W * S.card.descFactorial (2 * k) ≤
      S.card * (((univ : Finset (Finset W)).powersetCard k).filter fun M =>
        IsTouchingMatching (capGraph S) M).card * (2 ^ k * k.factorial) := by
  have hstep : ∀ v : W, S.card.descFactorial (2 * k) ≤ 2 ^ k * k.factorial *
      (((univ : Finset (Finset W)).powersetCard k).filter fun M =>
        IsTouchingMatching (capGraph S) M ∧ M.biUnion id ⊆ S.image (v + ·)).card := by
    intro v
    have hcard : (S.image (v + ·)).card = S.card :=
      card_image_of_injective _ (add_right_injective v)
    have hK : ∀ x y, (SimpleGraph.fromRel fun x y : W =>
        x ∈ S.image (v + ·) ∧ y ∈ S.image (v + ·)).Adj x y ↔
        x ≠ y ∧ x ∈ S.image (v + ·) ∧ y ∈ S.image (v + ·) := by
      intro x y
      rw [SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨h, h' | h'⟩
        · exact ⟨h, h'⟩
        · exact ⟨h, h'.2, h'.1⟩
      · rintro ⟨h, h'⟩
        exact ⟨h, Or.inl h'⟩
    have h1 := descFactorial_le_touching_count_complete hK k
    have h2 := card_le_card
      (filter_touching_subset_of_complete hK (capGraph_adj_of_mem_image_add hS v) k)
    rw [hcard] at h1
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  calc Fintype.card W * S.card.descFactorial (2 * k)
      = ∑ _v : W, S.card.descFactorial (2 * k) := by rw [sum_const, card_univ, smul_eq_mul]
    _ ≤ ∑ v : W, 2 ^ k * k.factorial *
          (((univ : Finset (Finset W)).powersetCard k).filter fun M =>
            IsTouchingMatching (capGraph S) M ∧ M.biUnion id ⊆ S.image (v + ·)).card :=
        sum_le_sum fun v _ => hstep v
    _ = 2 ^ k * k.factorial * ∑ v : W,
          (((univ : Finset (Finset W)).powersetCard k).filter fun M =>
            IsTouchingMatching (capGraph S) M ∧ M.biUnion id ⊆ S.image (v + ·)).card := by
        rw [mul_sum]
    _ ≤ 2 ^ k * k.factorial * (S.card * (((univ : Finset (Finset W)).powersetCard k).filter
          fun M => IsTouchingMatching (capGraph S) M).card) :=
        Nat.mul_le_mul_left _ (sum_card_filter_subset_image_add_le (capGraph S) S hk)
    _ = _ := by ring

open scoped Classical in
/-- The clique law gives the subset count: for a cap `S` with `0 < |S|`, `k ≥ 1` and
`|S| 2^k k! (|W|)_(2k) ≤ |W| (|S|)_(2k) (m)_(2k)`, `(|W|)_(2k) ≤ N_k(capGraph S) (m)_(2k)`. -/
theorem descFactorial_le_touching_count_mul_of_translates {S : Finset W}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) {k m : ℕ} (hk : 1 ≤ k) (hs : 0 < S.card)
    (harith : S.card * (2 ^ k * k.factorial) * (Fintype.card W).descFactorial (2 * k) ≤
      Fintype.card W * S.card.descFactorial (2 * k) * m.descFactorial (2 * k)) :
    (Fintype.card W).descFactorial (2 * k) ≤
      (((univ : Finset (Finset W)).powersetCard k).filter
        fun M => IsTouchingMatching (capGraph S) M).card * m.descFactorial (2 * k) := by
  have hclq := card_mul_descFactorial_le_card_mul_touching_count hS hk
  have hpos : 0 < S.card * (2 ^ k * k.factorial) :=
    Nat.mul_pos hs (Nat.mul_pos (pow_pos (by norm_num) k) (Nat.factorial_pos k))
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc S.card * (2 ^ k * k.factorial) * (Fintype.card W).descFactorial (2 * k)
      ≤ Fintype.card W * S.card.descFactorial (2 * k) * m.descFactorial (2 * k) := harith
    _ ≤ S.card * (((univ : Finset (Finset W)).powersetCard k).filter fun M =>
          IsTouchingMatching (capGraph S) M).card * (2 ^ k * k.factorial) *
          m.descFactorial (2 * k) := Nat.mul_le_mul_right _ hclq
    _ = _ := by ring

end Cap

end HadwigerAndPlane

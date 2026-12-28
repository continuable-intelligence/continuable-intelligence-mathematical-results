import HadwigerAndPlane.CapListUniversal
import HadwigerAndPlane.CapPairCount

set_option autoImplicit false

/-!
# The first moment over the vertex subsets of one graph and injective lists

For a graph `G` on a finite vertex type `V`, write `N_k(G)` for the number of touching matchings
of `G` of size `k`. An injective list `o : Fin m → V` has the position graph `G.comap o`, a copy
of the graph induced by `G` on the image of `o`. The count over the `m`-subsets `X` of `V` of the
touching matchings of `G` of size `k` inside `X` is exact: each such matching covers `2k` vertices
and lies in `C(|V| - 2k, m - 2k)` subsets.

* `card_filter_superset_powersetCard`: the `m`-subsets of `V` containing `A` number
  `C(|V| - |A|, m - |A|)` for `|A| ≤ m`.
* `card_biUnion_of_isTouchingMatching`: a touching matching `M` covers `2 |M|` vertices.
* `isTouchingMatching_image_of_comap`: an injective list carries a touching matching of the
  position graph to a touching matching of `G` of the same size.
* `sum_card_touching_subset_eq`: the count over the `m`-subsets is `N_k(G) C(|V| - 2k, m - 2k)`.
* `exists_injective_cm_comap_lt_of_subset_count`: `N_k(G) C(|V| - 2k, m - 2k) < C(|V|, m)` gives
  an injective list of `m` points whose position graph has `cm < k`.
* `subset_count_card_iff`: at `m = |V|` the count condition is `cm(G) < k`.
* `not_hadwigerFromSeven_of_cap_subset_count`: for a cap `S` and `8 k ≤ m + 3` the count condition
  on `capGraph S` refutes `HadwigerFromSeven`.

No enumeration and no sample: one exchange of a double sum, one bijection `X ↦ X \ A`,
and the bound of a sum of positive terms by the number of terms.
-/

namespace HadwigerAndPlane

open Finset

section SubsetCount

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The `m`-subsets of `V` containing `A` number `C(|V| - |A|, m - |A|)` for `|A| ≤ m`. -/
theorem card_filter_superset_powersetCard (A : Finset V) {m : ℕ} (hA : A.card ≤ m) :
    (((univ : Finset V).powersetCard m).filter (A ⊆ ·)).card =
      (Fintype.card V - A.card).choose (m - A.card) := by
  have h : (((univ : Finset V).powersetCard m).filter (A ⊆ ·)).card =
      (powersetCard (m - A.card) (univ \ A)).card := by
    refine card_bij' (fun X _ => X \ A) (fun Y _ => Y ∪ A) ?_ ?_ ?_ ?_
    · intro X hX
      rw [mem_filter, mem_powersetCard] at hX
      refine mem_powersetCard.2 ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩
      rw [card_sdiff_of_subset hX.2, hX.1.2]
    · intro Y hY
      rw [mem_powersetCard] at hY
      have hdis : Disjoint Y A := disjoint_left.2 fun a ha haA => (mem_sdiff.1 (hY.1 ha)).2 haA
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, subset_union_right⟩
      rw [card_union_of_disjoint hdis, hY.2]
      omega
    · intro X hX
      exact sdiff_union_of_subset (mem_filter.1 hX).2
    · intro Y hY
      rw [mem_powersetCard] at hY
      exact union_sdiff_cancel_right (disjoint_left.2 fun a ha haA =>
        (mem_sdiff.1 (hY.1 ha)).2 haA)
  rw [h, card_powersetCard, card_univ_sdiff]

omit [Fintype V] in
/-- A touching matching `M` covers `2 |M|` vertices. -/
theorem card_biUnion_of_isTouchingMatching {G : SimpleGraph V} {M : Finset (Finset V)}
    (hM : IsTouchingMatching G M) : (M.biUnion id).card = 2 * M.card := by
  rw [card_biUnion (t := id) (fun e he f hf hef => hM.2.1 e he f hf hef)]
  calc ∑ e ∈ M, (id e).card = ∑ _e ∈ M, 2 := sum_congr rfl fun e he => (hM.1 e he).1
    _ = 2 * M.card := by rw [sum_const, smul_eq_mul, mul_comm]

omit [Fintype V] in
/-- An injective list carries a touching matching of the position graph to a touching matching of
`G` of the same size. -/
theorem isTouchingMatching_image_of_comap {α : Type} {G : SimpleGraph V} {o : α → V}
    (ho : Function.Injective o) {M : Finset (Finset α)} (hM : IsTouchingMatching (G.comap o) M) :
    IsTouchingMatching G (M.image (Finset.image o)) ∧ (M.image (Finset.image o)).card = M.card := by
  have hinj : Function.Injective (Finset.image o) := fun e f h => by
    ext a
    constructor
    · intro ha
      obtain ⟨b, hb, hba⟩ := mem_image.1 (h ▸ mem_image_of_mem o ha)
      exact ho hba ▸ hb
    · intro ha
      obtain ⟨b, hb, hba⟩ := mem_image.1 (h.symm ▸ mem_image_of_mem o ha)
      exact ho hba ▸ hb
  obtain ⟨h1, h2, h3⟩ := hM
  refine ⟨⟨?_, ?_, ?_⟩, card_image_of_injective M hinj⟩
  · intro e' he'
    obtain ⟨e, he, rfl⟩ := mem_image.1 he'
    refine ⟨by rw [card_image_of_injective e ho, (h1 e he).1], ?_⟩
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨q, hq, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    have hpq : p ≠ q := fun h => hxy (h ▸ rfl)
    exact (SimpleGraph.comap_adj).1 ((h1 e he).2 (mem_coe.2 hp) (mem_coe.2 hq) hpq)
  · intro e' he' f' hf' hne
    obtain ⟨e, he, rfl⟩ := mem_image.1 he'
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hf'
    exact (disjoint_image ho).2 (h2 e he f hf fun h => hne (h ▸ rfl))
  · intro e' he' f' hf' hne
    obtain ⟨e, he, rfl⟩ := mem_image.1 he'
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hf'
    obtain ⟨v, hv, w, hw, hvw⟩ := h3 e he f hf fun h => hne (h ▸ rfl)
    exact ⟨o v, mem_image_of_mem o hv, o w, mem_image_of_mem o hw, hvw⟩

open scoped Classical in
/-- The exact first moment over the `m`-subsets: for `2k ≤ m`, the sum over the `m`-subsets `X`
of the number of touching matchings of size `k` of `G` inside `X` is
`N_k(G) C(|V| - 2k, m - 2k)`. -/
theorem sum_card_touching_subset_eq (G : SimpleGraph V) {k m : ℕ} (hkm : 2 * k ≤ m) :
    ∑ X ∈ (univ : Finset V).powersetCard m,
      (((univ : Finset (Finset V)).powersetCard k).filter
        fun M => IsTouchingMatching G M ∧ M.biUnion id ⊆ X).card =
      (((univ : Finset (Finset V)).powersetCard k).filter
        fun M => IsTouchingMatching G M).card *
        (Fintype.card V - 2 * k).choose (m - 2 * k) := by
  calc ∑ X ∈ (univ : Finset V).powersetCard m,
        (((univ : Finset (Finset V)).powersetCard k).filter
          fun M => IsTouchingMatching G M ∧ M.biUnion id ⊆ X).card
      = ∑ X ∈ (univ : Finset V).powersetCard m, ∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
          if IsTouchingMatching G M ∧ M.biUnion id ⊆ X then 1 else 0 := by
        simp only [card_filter]
    _ = ∑ M ∈ (univ : Finset (Finset V)).powersetCard k, ∑ X ∈ (univ : Finset V).powersetCard m,
          if IsTouchingMatching G M ∧ M.biUnion id ⊆ X then 1 else 0 := sum_comm
    _ = ∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
          if IsTouchingMatching G M then
            (((univ : Finset V).powersetCard m).filter (M.biUnion id ⊆ ·)).card else 0 := by
        refine sum_congr rfl fun M _ => ?_
        by_cases hP : IsTouchingMatching G M
        · simp only [hP, true_and, if_true, card_filter]
        · simp only [hP, false_and, if_false, sum_const_zero]
    _ = ∑ M ∈ ((univ : Finset (Finset V)).powersetCard k).filter
          (fun M => IsTouchingMatching G M),
          (((univ : Finset V).powersetCard m).filter (M.biUnion id ⊆ ·)).card :=
        (sum_filter _ _).symm
    _ = ∑ M ∈ ((univ : Finset (Finset V)).powersetCard k).filter
          (fun M => IsTouchingMatching G M), (Fintype.card V - 2 * k).choose (m - 2 * k) := by
        refine sum_congr rfl fun M hM => ?_
        obtain ⟨hMs, hP⟩ := mem_filter.1 hM
        have hc : (M.biUnion id).card = 2 * k := by
          rw [card_biUnion_of_isTouchingMatching hP, (mem_powersetCard.1 hMs).2]
        rw [card_filter_superset_powersetCard _ (hc ▸ hkm), hc]
    _ = _ := by rw [sum_const, smul_eq_mul]

omit [DecidableEq V] in
open scoped Classical in
/-- The first moment over injective lists: `N_k(G) C(|V| - 2k, m - 2k) < C(|V|, m)` with `2k ≤ m`
gives an injective list `o : Fin m → V` whose position graph has `cm < k`. -/
theorem exists_injective_cm_comap_lt_of_subset_count (G : SimpleGraph V) {k m : ℕ}
    (hkm : 2 * k ≤ m)
    (hcount : (((univ : Finset (Finset V)).powersetCard k).filter
        fun M => IsTouchingMatching G M).card *
        (Fintype.card V - 2 * k).choose (m - 2 * k) < (Fintype.card V).choose m) :
    ∃ o : Fin m → V, Function.Injective o ∧ connectedMatchingNumber (G.comap o) < k := by
  classical
  by_contra hne
  push Not at hne
  have hpos : ∀ X ∈ (univ : Finset V).powersetCard m, 1 ≤
      (((univ : Finset (Finset V)).powersetCard k).filter
        fun M => IsTouchingMatching G M ∧ M.biUnion id ⊆ X).card := by
    intro X hX
    have hXm : Fintype.card X = m := by rw [Fintype.card_coe, (mem_powersetCard.1 hX).2]
    let e : Fin m ≃ X := (Fintype.equivFinOfCardEq hXm).symm
    let o : Fin m → V := fun i => (e i : V)
    have ho : Function.Injective o := Subtype.val_injective.comp e.injective
    obtain ⟨M', hM', hM'k⟩ := exists_isTouchingMatching_card_eq (hne o ho)
    obtain ⟨hM, hcard⟩ := isTouchingMatching_image_of_comap ho hM'
    refine card_pos.2 ⟨M'.image (Finset.image o), mem_filter.2
      ⟨mem_powersetCard.2 ⟨subset_univ _, hcard.trans hM'k⟩, hM, ?_⟩⟩
    intro v hv
    obtain ⟨f, hf, hvf⟩ := mem_biUnion.1 hv
    obtain ⟨f', -, rfl⟩ := mem_image.1 hf
    obtain ⟨i, -, rfl⟩ := mem_image.1 hvf
    exact (e i).2
  have hle := card_nsmul_le_sum _ _ 1 hpos
  rw [sum_card_touching_subset_eq G hkm, card_powersetCard, card_univ, smul_eq_mul,
    mul_one] at hle
  omega

omit [DecidableEq V] in
open scoped Classical in
/-- At `m = |V|` the count condition is `cm(G) < k`: the bijective list is the whole graph. -/
theorem subset_count_card_iff (G : SimpleGraph V) (k : ℕ) :
    (((univ : Finset (Finset V)).powersetCard k).filter
        fun M => IsTouchingMatching G M).card *
        (Fintype.card V - 2 * k).choose (Fintype.card V - 2 * k) <
        (Fintype.card V).choose (Fintype.card V) ↔ connectedMatchingNumber G < k := by
  rw [Nat.choose_self, Nat.choose_self, mul_one, Nat.lt_one_iff]
  exact card_filter_touching_eq_zero_iff

end SubsetCount

open scoped Classical in
/-- A cap `S`, `8 k ≤ m + 3` and `N_k(capGraph S) C(|W| - 2k, m - 2k) < C(|W|, m)` refute
`HadwigerFromSeven`: an injective list of `m` points of the cap has `8 cm + 4 < m`. -/
theorem not_hadwigerFromSeven_of_cap_subset_count {W : Type} [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype W] {S : Finset W}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) {k m : ℕ} (h8 : 8 * k ≤ m + 3)
    (hcount : (((univ : Finset (Finset W)).powersetCard k).filter
        fun M => IsTouchingMatching (capGraph S) M).card *
        (Fintype.card W - 2 * k).choose (m - 2 * k) < (Fintype.card W).choose m) :
    ¬ HadwigerFromSeven := by
  classical
  obtain ⟨o, ho, hlt⟩ :=
    exists_injective_cm_comap_lt_of_subset_count (capGraph S) (by omega) hcount
  exact not_hadwigerFromSeven_of_cap_list hS ho (by omega)

end HadwigerAndPlane

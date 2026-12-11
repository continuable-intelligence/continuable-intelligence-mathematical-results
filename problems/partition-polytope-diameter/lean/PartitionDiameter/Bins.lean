import PartitionDiameter.Bounded

/-!
# Merging small clusters into bins
-/

set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace PartitionPolytope

open Finset

section Packing

variable {β : Type*} [DecidableEq β]

/-- Greedy packing: all bins `i < k` have total size in `(τ, 2τ]`, the open bin `k` at most `τ`. -/
theorem exists_packing (s : β → ℕ) (τ : ℕ) (A : Finset β) (hA : ∀ v ∈ A, s v ≤ τ) :
    ∃ (c : β → ℕ) (k : ℕ), (∀ v ∈ A, c v ≤ k) ∧
      (∀ i < k, τ < ∑ v ∈ A with c v = i, s v ∧ ∑ v ∈ A with c v = i, s v ≤ 2 * τ) ∧
      ∑ v ∈ A with c v = k, s v ≤ τ := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, 0, by simp, by simp, by simp⟩
  | insert a A ha ih =>
    obtain ⟨c, k, h1, h2, h3⟩ := ih fun v hv => hA v (Finset.mem_insert_of_mem hv)
    have hsa := hA a (Finset.mem_insert_self a A)
    let c' := Function.update c a k
    have hca : c' a = k := Function.update_self a k c
    have hc : ∀ v ∈ A, c' v = c v := fun v hv =>
      Function.update_of_ne (by rintro rfl; exact ha hv) _ _
    have hsum : ∀ i, ∑ v ∈ insert a A with c' v = i, s v =
        (if k = i then s a else 0) + ∑ v ∈ A with c v = i, s v := by
      intro i
      rw [Finset.sum_filter, Finset.sum_insert ha, hca, Finset.sum_filter]
      congr 1
      exact Finset.sum_congr rfl fun v hv => by rw [hc v hv]
    have hle : ∀ v ∈ insert a A, c' v ≤ k := by
      intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hca.le
      · rw [hc v hv]; exact h1 v hv
    by_cases hk : s a + ∑ v ∈ A with c v = k, s v ≤ τ
    · refine ⟨c', k, hle, fun i hi => ?_, ?_⟩
      · rw [hsum, if_neg (by omega), zero_add]
        exact h2 i hi
      · rw [hsum, if_pos rfl]
        exact hk
    · refine ⟨c', k + 1, fun v hv => (hle v hv).trans (Nat.le_succ k), fun i hi => ?_, ?_⟩
      · rw [hsum]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · rw [if_neg (by omega), zero_add]
          exact h2 i hi
        · rw [if_pos rfl]
          omega
      · rw [Finset.sum_eq_zero]
        · exact Nat.zero_le _
        · intro v hv
          obtain ⟨hv, hv'⟩ := Finset.mem_filter.1 hv
          have := hle v hv
          omega

/-- Bins: every bin has total size in `(τ, K + τ]`, and every cluster has size at most `τ` or
shares its bin with a total of at most `τ`. -/
theorem exists_bins [Fintype β] (s : β → ℕ) {τ K : ℕ} (hK : ∀ v, s v ≤ K) (hτ : 2 * τ ≤ K)
    (hex : ∃ v, τ < s v) : ∃ (n : ℕ) (c : β → Fin n),
    (∀ i, τ < ∑ v with c v = i, s v ∧ ∑ v with c v = i, s v ≤ K + τ) ∧
    ∀ v, s v ≤ τ ∨ ∑ w with c w = c v ∧ w ≠ v, s w ≤ τ := by
  obtain ⟨u₀, hu₀⟩ := hex
  obtain ⟨c, k, h1, h2, h3⟩ := exists_packing s τ {v | s v ≤ τ} fun v hv =>
    (Finset.mem_filter.1 hv).2
  let B := {v // τ < s v} ⊕ Fin k
  let u₁ : {v // τ < s v} := ⟨u₀, hu₀⟩
  let d : β → B := fun v => if h : τ < s v then Sum.inl ⟨v, h⟩ else
    if h' : c v < k then Sum.inr ⟨c v, h'⟩ else Sum.inl u₁
  have d1 : ∀ v (h : τ < s v), d v = Sum.inl ⟨v, h⟩ := fun v h => dif_pos h
  have d2 : ∀ v, ¬ τ < s v → ∀ h : c v < k, d v = Sum.inr ⟨c v, h⟩ := fun v h h' =>
    (dif_neg h).trans (dif_pos h')
  have d3 : ∀ v, ¬ τ < s v → ¬ c v < k → d v = Sum.inl u₁ := fun v h h' =>
    (dif_neg h).trans (dif_neg h')
  have hr : ∀ i : Fin k, ∑ v with d v = Sum.inr i, s v = ∑ v ∈ {v | s v ≤ τ} with c v = i, s v := by
    intro i
    rw [Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun v _ => ?_) fun _ _ => rfl
    by_cases h : τ < s v
    · rw [d1 v h]
      simp [Nat.not_le.2 h]
    · by_cases h' : c v < k
      · rw [d2 v h h']
        exact ⟨fun e => ⟨Nat.not_lt.1 h, congrArg Fin.val (Sum.inr.inj e)⟩,
          fun e => congrArg Sum.inr (Fin.ext e.2)⟩
      · rw [d3 v h h']
        have := i.2
        constructor
        · simp
        · rintro ⟨-, h''⟩
          omega
  have hl : ∀ u : {v // τ < s v}, ∑ v with d v = Sum.inl u, s v = s u +
      ∑ v with d v = Sum.inl u ∧ v ≠ u.1, s v := by
    intro u
    rw [← Finset.filter_filter, Finset.filter_ne', Finset.add_sum_erase]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, d1 u.1 u.2⟩
  have hopen : ∀ u : {v // τ < s v}, ∑ v with d v = Sum.inl u ∧ v ≠ u.1, s v ≤ τ := by
    intro u
    refine le_trans (Finset.sum_le_sum_of_subset ?_) h3
    intro v hv
    obtain ⟨-, hv1, hv2⟩ := Finset.mem_filter.1 hv
    by_cases h : τ < s v
    · rw [d1 v h] at hv1
      exact absurd (congrArg Subtype.val (Sum.inl.inj hv1)) hv2
    · have h5 := h1 v (Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.not_lt.1 h⟩)
      by_cases h' : c v < k
      · rw [d2 v h h'] at hv1
        exact absurd hv1 (by simp)
      · exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.not_lt.1 h⟩,
          by omega⟩
  let e : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  refine ⟨Fintype.card B, fun v => e (d v), fun i => ?_, fun v => ?_⟩
  · obtain ⟨i, rfl⟩ := e.surjective i
    simp only [e.injective.eq_iff]
    rcases i with u | i
    · rw [hl u]
      have := hopen u
      have := hK u
      have := u.2
      omega
    · rw [hr]
      have := h2 i i.2
      omega
  · by_cases h : τ < s v
    · right
      simp only [e.injective.eq_iff]
      rw [d1 v h]
      exact hopen ⟨v, h⟩
    · exact Or.inl (Nat.not_lt.1 h)

end Packing

variable {α β γ : Type*} [Fintype α] [DecidableEq β] [Fintype β] [DecidableEq γ]

theorem shape_comp (c : β → γ) (p : α → β) (i : γ) :
    shape (c ∘ p) i = ∑ v with c v = i, shape p v := by
  rw [shape, Finset.card_eq_sum_card_fiberwise (f := p) (t := {v | c v = i})]
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [shape, Finset.filter_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨(Finset.mem_filter.1 hv).2, rfl⟩
  · intro j hj
    simpa using hj

/-- Two partitions of the same shape with the same bins. -/
theorem outDegree_bins {c : β → γ} {q p' : α → β} {τ : ℕ} (hs : shape q = shape p')
    (hc : c ∘ q = c ∘ p') (h : ∀ v, shape q v ≤ τ ∨ ∑ w with c w = c v ∧ w ≠ v, shape q w ≤ τ)
    (v : β) : outDegree q p' v ≤ τ := by
  rcases h v with h | h
  · refine le_trans (Finset.card_le_card fun j hj => ?_) h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.1⟩
  · refine le_trans ?_ h
    rw [outDegree, Finset.card_eq_sum_card_fiberwise (f := p') (t := {w | c w = c v ∧ w ≠ v})]
    · refine Finset.sum_le_sum fun w _ => ?_
      rw [hs, shape]
      exact Finset.card_le_card fun j hj => Finset.mem_filter.2
        ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2⟩
    · intro j hj
      have hj' : q j = v ∧ p' j ≠ v := by simpa using hj
      have h1 : c (q j) = c (p' j) := congrFun hc j
      simpa [← h1, hj'.1] using hj'.2

omit [Fintype α] [Fintype β] in
/-- Restriction to the items that are moved. -/
theorem within_of_moved [DecidableEq α] {p p' : α → β} {t : ℕ}
    (h : Within (fun j : {j // p j ≠ p' j} => p j) (fun j => p' j) t) : Within p p' t := by
  have hι : Function.Injective (Subtype.val : {j // p j ≠ p' j} → α) := Subtype.val_injective
  have := Within.extend hι p h
  convert this using 1
  funext j
  by_cases hj : p j = p' j
  · rw [upd_of_not _ (by rintro ⟨e, rfl⟩; exact e.2 hj), hj]
  · exact (upd_apply hι (fun e : {j // p j ≠ p' j} => p' e) ⟨j, hj⟩).symm

omit [Fintype β] in
theorem shape_moved [DecidableEq α] (p p' : α → β) (v : β) :
    shape (fun j : {j // p j ≠ p' j} => p j) v = outDegree p p' v := by
  rw [shape, outDegree, ← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext j
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨h1, rfl⟩
    exact ⟨rfl, h1.symm⟩
  · rintro ⟨rfl, h⟩
    exact ⟨h.symm, rfl⟩

omit [Fintype β] in
theorem shape_moved' [DecidableEq α] {p p' : α → β} (hs : shape p = shape p') :
    shape (fun j : {j // p j ≠ p' j} => p j) = shape (fun j : {j // p j ≠ p' j} => p' j) := by
  funext v
  have key : ∀ f : α → β, shape (fun j : {j // p j ≠ p' j} => f j) v =
      #{j | p j ≠ p' j ∧ f j = v} := by
    intro f
    rw [shape, ← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h, h'⟩⟩
  have h1 : ∀ f : α → β, shape f v =
      #{j | p j ≠ p' j ∧ f j = v} + #{j | p j = p' j ∧ f j = v} := by
    intro f
    rw [shape, ← Finset.card_filter_add_card_filter_not (s := ({j | f j = v} : Finset α))
      (fun j => p j ≠ p' j), Finset.filter_filter, Finset.filter_filter]
    congr 2 <;> ext j <;> simp [and_comm]
  have h2 : #{j | p j = p' j ∧ p j = v} = #{j | p j = p' j ∧ p' j = v} := by
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun h => by rw [h]
  have h3 := h1 p
  have h4 := h1 p'
  have h5 := congrFun hs v
  rw [key, key]
  omega

end PartitionPolytope

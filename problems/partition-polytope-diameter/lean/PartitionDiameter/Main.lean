import PartitionDiameter.Layers
import PartitionDiameter.Peel

/-!
# The bound
-/

set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace PartitionPolytope

open Equiv Equiv.Perm Finset

variable {α β : Type*} [Fintype α] [DecidableEq β] [Fintype β]

omit [Fintype β] in
theorem eq_of_outDegree_le_zero {p p' : α → β} (h : ∀ v, outDegree p p' v ≤ 0) : p = p' := by
  funext j
  by_contra hc
  have h1 := h (p j)
  rw [outDegree, Nat.le_zero, Finset.card_eq_zero] at h1
  exact Finset.eq_empty_iff_forall_notMem.1 h1 j
    (Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl, fun h => hc h.symm⟩)

/-- The bound with any upper bound `κ` of the out-degrees. -/
theorem exists_walk [DecidableEq α] : ∀ (κ : ℕ) (p p' : α → β), shape p = shape p' →
    NoOppositeArcs p p' → (∀ v, outDegree p p' v ≤ κ) →
    ∃ w : (exchangeGraph α β).Walk p p', 3 * w.length ≤ 4 * κ + 2
  | 0, p, p', _, _, hκ => by
    obtain rfl := eq_of_outDegree_le_zero hκ
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | 1, p, p', hs, hn, hκ => by
    obtain ⟨π, hb, -, -, -, -, -, h0⟩ := exists_layer' hs hn hκ
    obtain rfl := eq_of_outDegree_le_zero h0
    obtain ⟨w, hw⟩ := reach_one_layer hb
    exact ⟨w, by omega⟩
  | 2, p, p', hs, hn, hκ => by
    obtain ⟨π₀, hb₀, -, hp₀, -, hs₁, hn₁, hκ₁⟩ := exists_layer' hs hn hκ
    obtain ⟨π₁, hb₁, hm₁, -, -, -, -, h0⟩ := exists_layer' hs₁ hn₁ hκ₁
    have hfix : ∀ j, π₁ j ≠ j → π₀ j = j := fun j hj => by
      by_contra hc
      exact hm₁ j hj (hp₀ j hc)
    have hd : π₀.Disjoint π₁ := fun j => by
      by_cases h : π₁ j = j
      exacts [Or.inr h, Or.inl (hfix j h)]
    have hb₁' : Balanced p π₁ := fun j hj k hk h =>
      hb₁ hj hk (by simpa [hfix j hj, hfix k hk] using h)
    obtain ⟨w, hw⟩ := reach_two_layers (p := p) (π := ![π₀, π₁])
      (by intro l; fin_cases l; exacts [hb₀, hb₁']) hd
    have he : p ∘ ((![π₀, π₁] 1 * ![π₀, π₁] 0 : Perm α)) = p' := by
      rw [← eq_of_outDegree_le_zero h0]
      change p ∘ ((π₁ * π₀ : Perm α)) = _
      rw [← hd.commute.eq]
      rfl
    rw [← he]
    exact ⟨w, by omega⟩
  | κ + 3, p, p', hs, hn, hκ => by
    obtain ⟨π₀, hb₀, -, hp₀, hl₀, hs₁, hn₁, hκ₁⟩ := exists_layer' hs hn hκ
    obtain ⟨π₁, hb₁, hm₁, hp₁, hl₁, hs₂, hn₂, hκ₂⟩ := exists_layer' hs₁ hn₁ hκ₁
    obtain ⟨π₂, hb₂, hm₂, -, hl₂, hs₃, hn₃, hκ₃⟩ := exists_layer' hs₂ hn₂ hκ₂
    have hfix01 : ∀ j, π₁ j ≠ j → π₀ j = j := fun j hj => by
      by_contra hc
      exact hm₁ j hj (hp₀ j hc)
    have hfix12 : ∀ j, π₂ j ≠ j → π₁ j = j := fun j hj => by
      by_contra hc
      exact hm₂ j hj (hp₁ j hc)
    have hfix02 : ∀ j, π₂ j ≠ j → π₀ j = j := fun j hj => by
      by_contra hc
      refine hm₂ j hj ?_
      rw [Function.comp_apply, hfix12 j hj]
      exact hp₀ j hc
    have hd01 : π₀.Disjoint π₁ := fun j => by
      by_cases h : π₁ j = j
      exacts [Or.inr h, Or.inl (hfix01 j h)]
    have hd12 : π₁.Disjoint π₂ := fun j => by
      by_cases h : π₂ j = j
      exacts [Or.inr h, Or.inl (hfix12 j h)]
    have hd02 : π₀.Disjoint π₂ := fun j => by
      by_cases h : π₂ j = j
      exacts [Or.inr h, Or.inl (hfix02 j h)]
    have hb₁' : Balanced p π₁ := fun j hj k hk h =>
      hb₁ hj hk (by simpa [hfix01 j hj, hfix01 k hk] using h)
    have hb₂' : Balanced p π₂ := fun j hj k hk h =>
      hb₂ hj hk (by simpa [hfix02 j hj, hfix02 k hk, hfix12 j hj, hfix12 k hk] using h)
    have hd : ∀ i j, i ≠ j → (![π₀, π₁, π₂] i).Disjoint (![π₀, π₁, π₂] j) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, hd01, hd02, hd01.symm, absurd rfl hij, hd12, hd02.symm,
        hd12.symm, absurd rfl hij]
    have hr := reach_three_layers (p := p) (π := ![π₀, π₁, π₂])
      (by intro l; fin_cases l; exacts [hb₀, hb₁', hb₂']) hd
      (by intro l; fin_cases l; exacts [hl₀, hl₁, hl₂])
    have he : p ∘ ((![π₀, π₁, π₂] 2 * (![π₀, π₁, π₂] 1 * ![π₀, π₁, π₂] 0) : Perm α)) =
        ((p ∘ π₀) ∘ π₁) ∘ π₂ := by
      rw [← prod_eq hd (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide)]
      rfl
    unfold Reach at hr
    rw [he] at hr
    obtain ⟨w, hw⟩ := hr
    obtain ⟨w', hw'⟩ := exists_walk κ _ p' hs₃ hn₃ hκ₃
    refine ⟨w.append w', ?_⟩
    rw [SimpleGraph.Walk.length_append]
    omega

/-- The bound with the largest out-degree. -/
theorem main_outDegree : StatementOutDegree := fun _ _ p p' hs hn =>
  exists_walk _ p p' hs hn fun v => Finset.le_sup (f := outDegree p p') (Finset.mem_univ v)

theorem maxOutDegree_le_maxSize (p p' : α → β) : maxOutDegree p p' ≤ maxSize p :=
  Finset.sup_mono_fun fun _ _ => Finset.card_le_card fun _ hj =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.1⟩

/-- The bound with the size of a largest cluster. -/
theorem main : Statement := fun m n p p' hs hn => by
  obtain ⟨w, hw⟩ := main_outDegree m n p p' hs hn
  have := maxOutDegree_le_maxSize p p'
  exact ⟨w, by omega⟩

end PartitionPolytope

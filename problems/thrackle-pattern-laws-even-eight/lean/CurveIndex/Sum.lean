import CurveIndex.Jump

/-!
# Finitely many transverse crossings: the jump is the signed count

`ind_sub_eq_sum`: if a path `σ`, continuous on `[a, b]`, meets the closed curve `γ` exactly at the
parameters of a finite set `S ⊆ (a, b)`, the parameter of `γ` at the crossing `s` being `τ s ∈ (0,
1)` (unique), with derivatives `v s` of `γ` and `w s` of `σ` there and `cross (v s) (w s) ≠ 0`, then
`ind γ (σ b) - ind γ (σ a) = ∑ s ∈ S, sign (cross (v s) (w s))`.

This is the form the consumer uses: the signed count of crossings of an arc with the closed curve
formed by two legs and a piece of `r` is the difference of two indices.
-/

namespace CurveIndex

open Set Complex
open scoped Real

noncomputable section

variable {γ : ℝ → ℂ}

theorem ind_sub_eq_sum (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1) {σ : ℝ → ℂ}
    {τ : ℝ → ℝ} {v w : ℝ → ℂ} (S : Finset ℝ) :
    ∀ {a b : ℝ}, a ≤ b → ContinuousOn σ (Icc a b) → (∀ s ∈ S, s ∈ Ioo a b) →
      (∀ s ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, σ s = γ t → s ∈ S ∧ t = τ s) →
      (∀ s ∈ S, τ s ∈ Ioo (0 : ℝ) 1 ∧ σ s = γ (τ s) ∧ HasDerivAt γ (v s) (τ s) ∧
        HasDerivAt σ (w s) s ∧ cross (v s) (w s) ≠ 0) →
      ind γ (σ b) - ind γ (σ a) = ∑ s ∈ S, if 0 < cross (v s) (w s) then (1 : ℤ) else -1 := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro a b hab hσ _ hmeet _
    rw [Finset.sum_empty, sub_eq_zero]
    exact (ind_eq_of_path hγ hcl hab hσ fun s hs t ht h =>
      absurd (hmeet s hs t ht h.symm).1 (Finset.notMem_empty s)).symm
  | insert s₁ S hlt ih =>
    intro a b hab hσ hS hmeet hτ
    have hs₁ : s₁ ∈ Ioo a b := hS s₁ (Finset.mem_insert_self _ _)
    have hnot : s₁ ∉ S := fun h => lt_irrefl _ (hlt s₁ h)
    obtain ⟨M, hM⟩ : ∃ M, M = (insert a S).max' (Finset.insert_nonempty a S) := ⟨_, rfl⟩
    have haM : a ≤ M := by rw [hM]; exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    have hSM : ∀ x ∈ S, x ≤ M := fun x hx => by
      rw [hM]; exact Finset.le_max' _ _ (Finset.mem_insert_of_mem hx)
    have hMs : M < s₁ := by
      have hmem : M ∈ insert a S := by rw [hM]; exact Finset.max'_mem _ _
      rcases Finset.mem_insert.1 hmem with h | h
      · rw [h]; exact hs₁.1
      · exact hlt _ h
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (M + s₁) / 2 := ⟨_, rfl⟩
    have hm1 : M < m := by rw [hm]; linarith
    have hm2 : m < s₁ := by rw [hm]; linarith
    have hleft := ih (a := a) (b := m) (by linarith)
      (hσ.mono (Icc_subset_Icc le_rfl (by linarith [hs₁.2])))
      (fun x hx => ⟨(hS x (Finset.mem_insert_of_mem hx)).1, by linarith [hSM x hx]⟩)
      (fun s hs t ht h => by
        obtain ⟨h1, h2⟩ := hmeet s ⟨hs.1, by linarith [hs.2, hs₁.2]⟩ t ht h
        rcases Finset.mem_insert.1 h1 with h3 | h3
        · exfalso; rw [h3] at hs; linarith [hs.2]
        · exact ⟨h3, h2⟩)
      (fun s hs => hτ s (Finset.mem_insert_of_mem hs))
    obtain ⟨hτ1, hτ2, hτ3, hτ4, hτ5⟩ := hτ s₁ (Finset.mem_insert_self _ _)
    have hright := ind_jump hγ hcl hτ1 (a := m) (b := b) ⟨hm2, hs₁.2⟩
      (hσ.mono (Icc_subset_Icc (by linarith) le_rfl)) hτ2
      (fun s hs t ht h => by
        obtain ⟨h1, h2⟩ := hmeet s ⟨by linarith [hs.1], hs.2⟩ t ht h
        rcases Finset.mem_insert.1 h1 with h3 | h3
        · exact ⟨h3, by rw [h2, h3]⟩
        · exfalso; linarith [hSM s h3, hs.1])
      hτ3 hτ4 hτ5
    rw [Finset.sum_insert hnot]
    linarith [hleft, hright]

end

end CurveIndex

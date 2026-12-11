import SwitchedMinimal.Sanity

/-!
# Comparison of the two dimensions: one switch, and Example 19
-/

set_option autoImplicit false

namespace SwitchedMinimal

namespace Switched

variable {X : ℕ → Type*} {V Y : Type*}
  [∀ k, NormedAddCommGroup (X k)] [∀ k, NormedSpace ℝ (X k)] [∀ k, FiniteDimensional ℝ (X k)]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (S : Switched X V Y)

/-- The minimal dimension for a signal is at most the dimension after the reduction of Hossain
and Trenn. -/
theorem minDim_le_uniformDim {m : ℕ} {s : ℕ → ℝ} (hs : ∀ k ≤ m, s k < s (k + 1)) {k : ℕ}
    (hk : k ≤ m) : S.minDim (dwell s) m k ≤ S.uniformDim m k := by
  obtain ⟨S', h⟩ := S.exists_uniform_realization m
  simpa using S.minDim_le S' hs (h s) hk

open MeasureTheory Set NormedSpace in
/-- If the output of a system is zero for all signals with dwell times in a box, the extended
reachable spaces lie in the restricted unobservable spaces. -/
theorem extendedReach_le_restrictedUnobs {m : ℕ} {t₀ : ℝ} {α β : ℕ → ℝ}
    (hbox : ∀ k ≤ m, 0 ≤ α k ∧ α k < β k)
    (h : ∀ s : ℕ → ℝ, s 0 = t₀ → (∀ k ≤ m, dwell s k ∈ Ioo (α k) (β k)) →
      ∀ u : ℝ → V, LocallyIntegrable u → ∀ k ≤ m, ∀ t ∈ Ico (s k) (s (k + 1)),
        S.output s u k t = 0) {k : ℕ} (hk : k ≤ m) :
    S.extendedReach k ≤ S.restrictedUnobs (m - k) k := by
  have hz := extendedReach_le_of_zero (S := S) hbox h
  intro x hx
  refine mem_restrictedUnobs (S := S) hbox (m - k) k (by omega) x fun τ hτ => ?_
  rw [mem_unobservable _ _ hk]
  exact ⟨(hz k hk τ hτ).1 hx, (hz k hk τ hτ).2
    (exp_mem (fun x hx => extendedReach_invariant _ k hx) _ hx)⟩

/-- The first mode, for any signal. -/
theorem minDim_first (τ : ℕ → ℝ) (m : ℕ) : S.minDim τ m 0 = Module.finrank ℝ ↥(S.localReach 0) -
    Module.finrank ℝ ↥(S.localReach 0 ⊓ S.localUnobs 0 ⊓ S.silent τ m 0) := by
  have hr : reach (S.A 0) ⊥ = ⊥ := by
    rw [eq_bot_iff]
    refine reach_le.2 fun x hx j => ?_
    rw [(Submodule.mem_bot ℝ).1 hx, map_zero]
    exact zero_mem _
  have hZ : S.entrySpace τ 0 = ⊥ := rfl
  have hle : (S.localReach 0 ⊓ S.localUnobs 0).map
      (NormedSpace.exp (τ 0 • S.A 0)).toLinearMap ≤ S.localReach 0 ⊓ S.localUnobs 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact exp_mem (V := S.localReach 0 ⊓ S.localUnobs 0)
      (fun y hy => ⟨reach_invariant hy.1, unobs_invariant hy.2⟩) _ hx
  rw [minDim, correction, extReach, hZ, hr, sup_bot_eq, bot_sup_eq,
    sup_eq_right.2 (hle.trans le_sup_left)]
  omega

/-- The last mode, for any signal. -/
theorem minDim_last (τ : ℕ → ℝ) (m : ℕ) : S.minDim τ m m = Module.finrank ℝ ↥(S.extReach τ m) -
    Module.finrank ℝ ↥(S.extReach τ m ⊓ S.localUnobs m) := by
  have hN : S.exitSpace τ m m = ⊤ := if_neg (lt_irrefl m)
  have hW : S.silent τ m m = ⊤ := by
    rw [eq_top_iff]
    exact fun x _ => mem_unobs.2 fun j => by simp [hN]
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq (S.extReach τ m) (S.localUnobs m)
  have e2 := Submodule.finrank_sup_add_finrank_inf_eq (S.localReach m) (S.localUnobs m)
  have e3 := Submodule.finrank_mono (sup_le_sup_right
    (show S.localReach m ≤ S.extReach τ m from le_sup_left) (S.localUnobs m))
  have e4 := Submodule.finrank_mono
    (inf_le_left : S.localReach m ⊓ S.localUnobs m ≤ S.localReach m)
  have e5 := Submodule.finrank_mono
    (inf_le_right : S.extReach τ m ⊓ S.localUnobs m ≤ S.localUnobs m)
  have e6 := Submodule.finrank_mono
    (inf_le_left : S.extReach τ m ⊓ S.localUnobs m ≤ S.extReach τ m)
  rw [minDim, correction, hW, hN, inf_top_eq, sup_top_eq, sup_top_eq]
  omega

/-- One switch: the two dimensions agree for all dwell times. -/
theorem minDim_one_switch (τ : ℕ → ℝ) {k : ℕ} (hk : k ≤ 1) :
    S.minDim τ 1 k = S.uniformDim 1 k := by
  interval_cases k
  · rw [minDim_first, inf_assoc]
    rfl
  · rw [minDim_last]
    rfl

end Switched

/-- For every signal of Example 19 some realization has a smaller total dimension than the
reduction of Hossain and Trenn. -/
theorem example19_not_minimal (s : ℕ → ℝ) (hs : ∀ k ≤ 2, s k < s (k + 1)) :
    ∃ (n' : ℕ → ℕ) (S' : System n' 1 1), SameIO 2 s example19 S' ∧
      ∑ k ∈ Finset.range 3, n' k < ∑ k ∈ Finset.range 3, example19.uniformDim 2 k := by
  obtain ⟨-, ⟨n', S', h, hn⟩, -⟩ := main 1 1 2 (fun _ => 3) example19 s hs
  refine ⟨n', S', h, Finset.sum_lt_sum (fun k hk => ?_) ⟨1, by simp, ?_⟩⟩
  · have hk' : k ≤ 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [hn k hk']
    exact example19.minDim_le_uniformDim hs hk'
  · rw [hn 1 (by omega)]
    exact example19_minDim_lt_uniformDim _

end SwitchedMinimal

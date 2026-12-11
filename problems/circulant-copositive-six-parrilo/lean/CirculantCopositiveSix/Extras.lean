import CirculantCopositiveSix.Main
import CirculantCopositiveSix.NoSide

/-!
# Two readings of `main` used by the note

* `circulant_mem_parrilo_two`: the level in `main` is `r = 2` for every matrix of `Statement`.
* `arcT_level_zero`: for `1/2 < t < 1` the matrix `T(t)` satisfies every hypothesis of `Statement`
  and lies outside `K_6^(0)`, so the level `r = 0` does not suffice on the circulant class
  (`not_forall_parrilo_zero`).

The lemmas `isSumSq_eval`, `eval_biquadratic`, `eval_sqNorm` and `parrilo_subset_copositive`
(`K_n^(r) ⊆ COP_n`) are copied verbatim from the package `copositive-hierarchy-strictness`
(`Sanity.lean`), namespace renamed.
-/

set_option autoImplicit false

namespace CirculantCopositiveSix

open MvPolynomial Matrix

namespace Extras

open YesK0 YesArc ArcSOS Decomp

theorem isSumSq_eval {σ : Type*} {F : MvPolynomial σ ℝ} (h : IsSumSq F) (x : σ → ℝ) :
    0 ≤ eval x F := by
  induction h with
  | zero => simp
  | sq_add a _ ih => simpa using add_nonneg (mul_self_nonneg (eval x a)) ih

theorem eval_biquadratic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    eval x (biquadratic M) = (fun i => x i ^ 2) ⬝ᵥ M *ᵥ (fun i => x i ^ 2) := by
  simp only [biquadratic, map_sum, map_mul, eval_C, map_pow, eval_X, dotProduct, mulVec,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem eval_sqNorm (n : ℕ) (x : Fin n → ℝ) : eval x (sqNorm n) = ∑ i, x i ^ 2 := by
  simp [sqNorm]

/-- `K_n^{(r)} ⊆ COP_n`. -/
theorem parrilo_subset_copositive (n r : ℕ) : parrilo n r ⊆ copositive n := by
  rintro M ⟨hs, hM⟩
  refine ⟨hs, fun x hx => ?_⟩
  have h := isSumSq_eval hM fun i => Real.sqrt (x i)
  rw [map_mul, map_pow, eval_biquadratic, eval_sqNorm] at h
  simp only [Real.sq_sqrt (hx _)] at h
  rcases (Finset.sum_nonneg fun i _ => hx i : 0 ≤ ∑ i, x i).eq_or_lt with h0 | h0
  · have : x = 0 := by
      funext i
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hx i).1 h0.symm i (Finset.mem_univ i)
    simp [this]
  · exact nonneg_of_mul_nonneg_right h (pow_pos h0 r)

/-- The level in `main` is `2`: every circulant `M ∈ COP_6` with an all-ones diagonal lies in
`K_6^(2)`. -/
theorem circulant_mem_parrilo_two (M : Matrix (Fin 6) (Fin 6) ℝ)
    (hc : ∃ v : Fin 6 → ℝ, M = Matrix.circulant v) (hM : M ∈ copositive 6)
    (hd : ∀ i, M i i = 1) : M ∈ parrilo 6 2 := by
  obtain ⟨v, rfl⟩ := hc
  have he := eq_family v hM.1 hd
  rw [he] at hM ⊢
  exact circ6_mem_parrilo_two _ _ _ hM

/-- The matrix of module `NoSide` is the T-arc. -/
theorem ttype_eq_arcT (t : ℝ) : NoSide.ttype t = arcT t := by
  unfold NoSide.ttype arcT
  congr 1
  ring

/-- For `1/2 < t < 1`, `T(t)` is a circulant copositive matrix with an all-ones diagonal outside
`K_6^(0)`. Copositivity comes from `T(t) ∈ K_6^(2)` (`arcT_mem_parrilo`). -/
theorem arcT_level_zero (t : ℝ) (h₁ : 1 / 2 < t) (h₂ : t < 1) :
    (∃ v : Fin 6 → ℝ, arcT t = Matrix.circulant v) ∧ arcT t ∈ copositive 6 ∧
      (∀ i, arcT t i i = 1) ∧ arcT t ∉ parrilo 6 0 := by
  refine ⟨⟨![1, -t, 2 * t ^ 2 - 1, 3 * t - 4 * t ^ 3, 2 * t ^ 2 - 1, -t], rfl⟩,
    parrilo_subset_copositive 6 2 (arcT_mem_parrilo t h₁ h₂), circ6_diag _ _ _, ?_⟩
  rw [← ttype_eq_arcT]
  exact NoSide.ttype_not_mem_parrilo_zero t (by linarith) h₁.ne' h₂.ne

/-- The level `r = 0` does not suffice on the circulant class. -/
theorem not_forall_parrilo_zero : ¬ ∀ M : Matrix (Fin 6) (Fin 6) ℝ,
    (∃ v : Fin 6 → ℝ, M = Matrix.circulant v) → M ∈ copositive 6 → (∀ i, M i i = 1) →
      M ∈ parrilo 6 0 := by
  intro h
  obtain ⟨hc, hM, hd, hn⟩ := arcT_level_zero (3 / 4) (by norm_num) (by norm_num)
  exact hn (h _ hc hM hd)

end Extras

end CirculantCopositiveSix

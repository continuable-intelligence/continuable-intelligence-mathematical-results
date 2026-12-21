import BorderedHornSix.Statement

/-!
# Elementary facts about the cones

Copied from the package `copositive-hierarchy-strictness` (`Sanity.lean`: `isSumSq_sq`, `isSumSq_C`,
`isSumSq_sqNorm`, `isSumSq_eval`, `eval_biquadratic`, `eval_sqNorm`, `parrilo_subset_copositive`),
with the namespace changed.
-/

set_option autoImplicit false

namespace BorderedHornSix

open MvPolynomial Matrix

theorem isSumSq_sq {R : Type*} [CommSemiring R] (a : R) : IsSumSq (a ^ 2) := by
  rw [pow_two]; exact IsSumSq.mul_self a

theorem isSumSq_C {σ : Type*} {c : ℝ} (hc : 0 ≤ c) : IsSumSq (C c : MvPolynomial σ ℝ) := by
  have h : (C c : MvPolynomial σ ℝ) = C (Real.sqrt c) * C (Real.sqrt c) := by
    rw [← C_mul, Real.mul_self_sqrt hc]
  rw [h]; exact IsSumSq.mul_self _

theorem isSumSq_sqNorm (n : ℕ) : IsSumSq (sqNorm n) := IsSumSq.sum_sq _ _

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

end BorderedHornSix

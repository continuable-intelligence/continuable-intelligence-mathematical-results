import BorceaDegreeFour.Sanity

set_option autoImplicit false

namespace BorceaDegreeFour

open Polynomial

/-- The equality object `z (z - 1)^3` of KPPSS Example 1 in degree four. -/
noncomputable def equalityPoly : ℂ[X] := X * (X - C 1) ^ 3

lemma equalityPoly_ne : (X - C (1 : ℂ)) ^ 3 ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero 1)

lemma equalityPoly_roots : equalityPoly.roots = 0 ::ₘ Multiset.replicate 3 1 := by
  unfold equalityPoly
  rw [roots_mul (mul_ne_zero X_ne_zero equalityPoly_ne), roots_X, roots_pow, roots_X_sub_C,
    Multiset.nsmul_singleton]
  rfl

lemma equalityPoly_natDegree : equalityPoly.natDegree = 4 := by
  unfold equalityPoly
  rw [natDegree_mul X_ne_zero equalityPoly_ne, natDegree_X, natDegree_pow, natDegree_X_sub_C]

lemma eval_derivative_equalityPoly : (derivative equalityPoly).eval (1 / 4) = 0 := by
  unfold equalityPoly
  simp [derivative_mul, derivative_pow]
  norm_num

lemma critical_quarter : (1 / 4 : ℂ) ∈ (derivative equalityPoly).roots := by
  have hd : derivative equalityPoly ≠ 0 :=
    derivative_ne_zero.mpr (by rw [equalityPoly_natDegree]; norm_num)
  exact (mem_roots hd).mpr eval_derivative_equalityPoly

lemma meanDist_equalityPoly (c : ℂ) :
    meanDist equalityPoly c = (‖0 - c‖ + 3 * ‖1 - c‖) / 4 := by
  unfold meanDist
  rw [equalityPoly_roots, equalityPoly_natDegree]
  simp
  ring

lemma pVariance_equalityPoly : pVariance 1 equalityPoly = 1 / 4 := by
  refine le_antisymm ((pVariance_one_le _ 1).trans (le_of_eq ?_)) (le_pVariance_one _ _ ?_)
  · rw [meanDist_equalityPoly]; norm_num
  · intro c
    rw [meanDist_equalityPoly]
    have h1 : ‖(1 : ℂ)‖ ≤ ‖0 - c‖ + ‖1 - c‖ := by
      calc ‖(1 : ℂ)‖ = ‖(1 - c) - (0 - c)‖ := by ring_nf
        _ ≤ ‖1 - c‖ + ‖0 - c‖ := norm_sub_le _ _
        _ = ‖0 - c‖ + ‖1 - c‖ := add_comm _ _
    have h2 : 0 ≤ ‖1 - c‖ := norm_nonneg _
    rw [norm_one] at h1
    linarith

/-- Equality in degree four (KPPSS Example 1 at `n = 4`): for `F = z (z - 1)^3` the simple zero
`0` has the critical point `1/4` at distance exactly `σ_1(F) = 1/4`; the hypotheses of `Statement`
reach a simple zero, and the inequality of `Statement` holds there with equality. -/
theorem equality_witness :
    equalityPoly.natDegree = 4 ∧ (0 : ℂ) ∈ equalityPoly.roots ∧
      equalityPoly.roots.count 0 = 1 ∧ (1 / 4 : ℂ) ∈ (derivative equalityPoly).roots ∧
      ‖(0 : ℂ) - 1 / 4‖ = pVariance 1 equalityPoly := by
  refine ⟨equalityPoly_natDegree, ?_, ?_, critical_quarter, ?_⟩
  · rw [equalityPoly_roots]; exact Multiset.mem_cons_self _ _
  · rw [equalityPoly_roots, Multiset.count_cons_self, Multiset.count_replicate]; simp
  · rw [pVariance_equalityPoly]; norm_num

end BorceaDegreeFour

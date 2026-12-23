import LiebThirringSum.Kinetic

set_option autoImplicit false

/-!
# The pointwise Legendre step

For `a, ρ ≥ 0`: `a ρ ≤ L^cl_{1,3} a^{5/2} + K₃^cl ρ^{5/3}`, with `L^cl_{1,3} = 1/(15π²)` (`Lcl13`)
and `K₃^cl = (3/5)(6π²)^{2/3}` (`Kcl3`). This is Young's inequality with exponents `5/2`, `5/3`
applied to `(t a)(ρ / t)`, `t = (6π²)^{-2/5}`: `(2/5) t^{5/2} = (2/5)(6π²)^{-1} = 1/(15π²)` and
`(3/5) t^{-5/3} = (3/5)(6π²)^{2/3}`. The two constants are read from their definitions, so the
step also checks the duality relation between them.
-/

namespace LiebThirringSum

/-- The Legendre step: `a ρ - K₃^cl ρ^{5/3} ≤ L^cl_{1,3} a^{5/2}` for `a, ρ ≥ 0`. -/
theorem young_pointwise {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ) :
    a * ρ ≤ Lcl13 * a ^ ((5 : ℝ) / 2) + Kcl3 * ρ ^ ((5 : ℝ) / 3) := by
  set c : ℝ := 6 * Real.pi ^ 2 with hc_def
  have hc : 0 < c := by positivity
  set t : ℝ := c ^ (-(2 / 5 : ℝ)) with ht_def
  have ht : 0 < t := Real.rpow_pos_of_pos hc _
  have hpq : (5 / 2 : ℝ).HolderConjugate (5 / 3) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hy := Real.young_inequality_of_nonneg (mul_nonneg ht.le ha) (div_nonneg hρ ht.le) hpq
  have e0 : t * a * (ρ / t) = a * ρ := by
    field_simp
  have e1 : (t * a) ^ ((5 : ℝ) / 2) / (5 / 2) = Lcl13 * a ^ ((5 : ℝ) / 2) := by
    rw [Real.mul_rpow ht.le ha, ht_def, ← Real.rpow_mul hc.le,
      show (-(2 / 5 : ℝ)) * (5 / 2) = -1 by norm_num, Real.rpow_neg_one, Lcl13, hc_def]
    field_simp
    ring
  have e2 : (ρ / t) ^ ((5 : ℝ) / 3) / (5 / 3) = Kcl3 * ρ ^ ((5 : ℝ) / 3) := by
    rw [Real.div_rpow hρ ht.le, ht_def, ← Real.rpow_mul hc.le,
      show (-(2 / 5 : ℝ)) * (5 / 3) = -(2 / 3) by norm_num, Real.rpow_neg hc.le, Kcl3, hc_def]
    field_simp
  rw [e0, e1, e2] at hy
  exact hy

end LiebThirringSum

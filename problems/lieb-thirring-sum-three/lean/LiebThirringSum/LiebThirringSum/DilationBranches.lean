import LiebThirringSum.TwoLevelDensity

/-!
# The three branches along a dilation ray

For `φ, φ' : ℝ → ℝ` and `0 < l` the density `l φ²` has `∫₀¹ l φ² = l N`,
`∫₀¹ (l φ²)² = l² Y`, `∫₀¹ (l φ²)^{5/3} = l^{5/3} X`, and `√l φ'`, the derivative of
`√(l φ²)` when `φ ≥ 0` has derivative `φ'`, has `∫₀¹ (√l φ')² = l V`; here `N = ∫₀¹ φ²`,
`Y = ∫₀¹ (φ²)²`, `X = ∫₀¹ (φ²)^{5/3}` and `V = ∫₀¹ φ'²`.

* `target_dilation`: `K₃^cl (∫₀¹ (l φ²)^{5/3})³ = l⁵ K₃^cl X³`;
* `threeHalves_dilation`: `9 (∫₀¹ (l φ²)²)² ∫₀¹ l φ² = l⁵ · 9 Y² N`;
* `localized_dilation`: `3 (∫₀¹ l φ²)² LB_w(l φ²) = l⁵ π² N² m³/A² - l³ · 3 N² ∫₀¹ φ² |w'|²`
  with `m = ∫₀¹ w₁² φ²`, `A = ∫₀¹ w₁²`;
* `vonWeizsaecker_dilation`: `3 (∫₀¹ l φ²)² ∫₀¹ (√l φ')² = l³ · 3 N² V`;
* `vonWeizsaecker_le_iff`: the von Weizsäcker branch reaches the target exactly when
  `l² K₃^cl X³ ≤ 3 N² V`, so it closes the small-amplitude half of every dilation ray.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- `K₃^cl (∫₀¹ (l φ²)^{5/3})³ = l⁵ K₃^cl (∫₀¹ (φ²)^{5/3})³` for `0 ≤ l`. -/
theorem target_dilation (φ : ℝ → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    Kcl3 * (∫ x in (0 : ℝ)..1, (l * φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
      = l ^ 5 * (Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3) := by
  have e : (fun x ↦ (l * φ x ^ 2) ^ ((5 : ℝ) / 3))
      = fun x ↦ l ^ ((5 : ℝ) / 3) * (φ x ^ 2) ^ ((5 : ℝ) / 3) := by
    funext x
    exact Real.mul_rpow hl (sq_nonneg _)
  have hc : (l ^ ((5 : ℝ) / 3)) ^ 3 = l ^ 5 := by
    rw [← Real.rpow_mul_natCast hl,
      show (5 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e, intervalIntegral.integral_const_mul, mul_pow, hc]
  ring

/-- `9 (∫₀¹ (l φ²)²)² ∫₀¹ l φ² = l⁵ · 9 (∫₀¹ (φ²)²)² ∫₀¹ φ²`. -/
theorem threeHalves_dilation (φ : ℝ → ℝ) (l : ℝ) :
    9 * (∫ x in (0 : ℝ)..1, (l * φ x ^ 2) ^ 2) ^ 2 * ∫ x in (0 : ℝ)..1, l * φ x ^ 2
      = l ^ 5 * (9 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ 2) ^ 2 * ∫ x in (0 : ℝ)..1, φ x ^ 2) := by
  have e : (fun x ↦ (l * φ x ^ 2) ^ 2) = fun x ↦ l ^ 2 * (φ x ^ 2) ^ 2 := by
    funext x
    ring
  rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- The localized branch along the ray: the gain scales as `l⁵`, the partition price as `l³`. -/
theorem localized_dilation (φ w₁ w₂ : ℝ → ℝ) (l : ℝ) :
    3 * (∫ x in (0 : ℝ)..1, l * φ x ^ 2) ^ 2
        * (π ^ 2 / 3 * ((∫ x in (0 : ℝ)..1, w₁ x ^ 2 * (l * φ x ^ 2)) ^ 3
            / (∫ x in (0 : ℝ)..1, w₁ x ^ 2) ^ 2)
          - ∫ x in (0 : ℝ)..1, l * φ x ^ 2 * (deriv w₁ x ^ 2 + deriv w₂ x ^ 2))
      = l ^ 5 * (π ^ 2 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2
            * ((∫ x in (0 : ℝ)..1, w₁ x ^ 2 * φ x ^ 2) ^ 3 / (∫ x in (0 : ℝ)..1, w₁ x ^ 2) ^ 2))
        - l ^ 3 * (3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2
            * ∫ x in (0 : ℝ)..1, φ x ^ 2 * (deriv w₁ x ^ 2 + deriv w₂ x ^ 2)) := by
  have e1 : (fun x ↦ w₁ x ^ 2 * (l * φ x ^ 2)) = fun x ↦ l * (w₁ x ^ 2 * φ x ^ 2) := by
    funext x
    ring
  have e2 : (fun x ↦ l * φ x ^ 2 * (deriv w₁ x ^ 2 + deriv w₂ x ^ 2))
      = fun x ↦ l * (φ x ^ 2 * (deriv w₁ x ^ 2 + deriv w₂ x ^ 2)) := by
    funext x
    ring
  rw [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

/-- The von Weizsäcker branch along the ray scales as `l³`. -/
theorem vonWeizsaecker_dilation (φ φ' : ℝ → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    3 * (∫ x in (0 : ℝ)..1, l * φ x ^ 2) ^ 2 * ∫ x in (0 : ℝ)..1, (Real.sqrt l * φ' x) ^ 2
      = l ^ 3 * (3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2 * ∫ x in (0 : ℝ)..1, φ' x ^ 2) := by
  have e : (fun x ↦ (Real.sqrt l * φ' x) ^ 2) = fun x ↦ l * φ' x ^ 2 := by
    funext x
    rw [mul_pow, Real.sq_sqrt hl]
  rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- The von Weizsäcker branch reaches the target `K₃^cl X³` at the density `l φ²` exactly when
`l² K₃^cl X³ ≤ 3 N² V`: the small-amplitude half of every dilation ray is closed by it. -/
theorem vonWeizsaecker_le_iff (φ φ' : ℝ → ℝ) {l : ℝ} (hl : 0 < l) :
    Kcl3 * (∫ x in (0 : ℝ)..1, (l * φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
        ≤ 3 * (∫ x in (0 : ℝ)..1, l * φ x ^ 2) ^ 2
          * ∫ x in (0 : ℝ)..1, (Real.sqrt l * φ' x) ^ 2
      ↔ l ^ 2 * (Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3)
        ≤ 3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2 * ∫ x in (0 : ℝ)..1, φ' x ^ 2 := by
  rw [target_dilation φ hl.le, vonWeizsaecker_dilation φ φ' hl.le]
  have h3 : 0 < l ^ 3 := pow_pos hl 3
  generalize Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3 = K
  generalize 3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2 * ∫ x in (0 : ℝ)..1, φ' x ^ 2 = W
  have e : l ^ 5 * K = l ^ 3 * (l ^ 2 * K) := by ring
  rw [e]
  constructor
  · intro h
    exact le_of_mul_le_mul_left h h3
  · intro h
    exact mul_le_mul_of_nonneg_left h h3.le

end LiebThirringSum

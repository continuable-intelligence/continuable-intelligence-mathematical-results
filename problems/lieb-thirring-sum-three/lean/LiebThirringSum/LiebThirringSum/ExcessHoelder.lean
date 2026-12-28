import Mathlib

/-!
# The Hölder factor of the Fermi-level excess on the line

For a density `ρ ≥ 0` on a period `[0, 1]` with `N = ∫₀¹ ρ` and `X = ∫₀¹ ρ^{5/3}`, the potential
`(5T/X) ρ^{2/3}` of the Euler-Lagrange law of `3 T N²/(K₃^cl X³)` exceeds its Fermi level `-2T/N`
by `T (5 ρ^{2/3}/X - 2/N)`. The `3/2`-moment of the positive part satisfies
`∫₀¹ (5 ρ^{2/3}/X - 2/N)₊^{3/2} ≤ 3√3 N / X^{3/2}`, so `J² X³/N² ≤ 27`, with equality exactly for
densities taking the values `0` and `(X/N)^{3/2}`. The pointwise step is `5σ - 2 ≤ 3σ^{5/3}` for
`σ = N ρ^{2/3}/X ≥ 0`: with `w = σ^{1/3}`, `3w⁵ - 5w³ + 2 = (w - 1)² (3w³ + 6w² + 4w + 2)`.

* `excess_rpow_le`: the pointwise bound;
* `excess_integral_le`: the bound of the `3/2`-moment on `[0, 1]`;
* `excess_factor_le`: `J² X³ / N² ≤ 27`.
-/

open Real

namespace LiebThirringSum

/-- Pointwise Hölder factor: for `t ≥ 0` and `a, b > 0`,
`(5 t^{2/3}/a - 2/b)₊^{3/2} ≤ 3√3 b t^{5/3}/a^{5/2}`. -/
theorem excess_rpow_le {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hb : 0 < b) :
    (max (5 * t ^ ((2 : ℝ) / 3) / a - 2 / b) 0) ^ ((3 : ℝ) / 2)
      ≤ 3 * √3 * b * t ^ ((5 : ℝ) / 3) / a ^ ((5 : ℝ) / 2) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, t ^ ((1 : ℝ) / 3) = s := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.rpow_nonneg ht _
  have ht2 : t ^ ((2 : ℝ) / 3) = s ^ 2 := by
    rw [← hs, ← Real.rpow_natCast, ← Real.rpow_mul ht]
    norm_num
  have ht5 : t ^ ((5 : ℝ) / 3) = s ^ 5 := by
    rw [← hs, ← Real.rpow_natCast, ← Real.rpow_mul ht]
    norm_num
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, b * s ^ 2 / a = σ := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := hσ ▸ by positivity
  obtain ⟨w, hw⟩ : ∃ w : ℝ, σ ^ ((1 : ℝ) / 3) = w := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := hw ▸ Real.rpow_nonneg hσ0 _
  have hw3 : w ^ 3 = σ := by
    rw [← hw, ← Real.rpow_natCast, ← Real.rpow_mul hσ0]
    norm_num
  have hpoly : 5 * w ^ 3 - 2 ≤ 3 * w ^ 5 := by
    have hq : (0 : ℝ) ≤ 3 * w ^ 3 + 6 * w ^ 2 + 4 * w + 2 := by positivity
    nlinarith [mul_nonneg (sq_nonneg (w - 1)) hq]
  have he : 5 * t ^ ((2 : ℝ) / 3) / a - 2 / b = (5 * σ - 2) / b := by
    rw [ht2, ← hσ]
    field_simp
  obtain ⟨m, hm⟩ : ∃ m : ℝ, max (5 * t ^ ((2 : ℝ) / 3) / a - 2 / b) 0 = m := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ le_max_right _ _
  have hmle : m ≤ 3 * w ^ 5 / b := by
    rw [← hm]
    refine max_le ?_ (by positivity)
    rw [he, ← hw3]
    exact div_le_div_of_nonneg_right hpoly hb.le
  have hcube : m ^ 3 ≤ 27 * b ^ 2 * s ^ 10 / a ^ 5 := by
    have h1 : m ^ 3 ≤ (3 * w ^ 5 / b) ^ 3 := pow_le_pow_left₀ hm0 hmle 3
    have h2 : (3 * w ^ 5 / b) ^ 3 = 27 * b ^ 2 * s ^ 10 / a ^ 5 := by
      have e1 : (3 * w ^ 5 / b) ^ 3 = 27 * (w ^ 3) ^ 5 / b ^ 3 := by ring
      rw [e1, hw3, ← hσ]
      field_simp
    linarith
  have hL : (m ^ ((3 : ℝ) / 2)) ^ 2 = m ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]
    norm_num
  have ha5 : (a ^ ((5 : ℝ) / 2)) ^ 2 = a ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num
  have hR : (3 * √3 * b * t ^ ((5 : ℝ) / 3) / a ^ ((5 : ℝ) / 2)) ^ 2
      = 27 * b ^ 2 * s ^ 10 / a ^ 5 := by
    rw [div_pow, ha5, ht5, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  rw [hm]
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
  rw [hL, hR]
  exact hcube

/-- The `3/2`-moment of the Fermi-level excess on `[0, 1]`:
`∫₀¹ (5 ρ^{2/3}/X - 2/N)₊^{3/2} ≤ 3√3 N/X^{3/2}` for a continuous density `ρ ≥ 0`
with `N > 0` and `X = ∫₀¹ ρ^{5/3} > 0`. -/
theorem excess_integral_le {ρ : ℝ → ℝ} (hρ : Continuous ρ) (h0 : ∀ x, 0 ≤ ρ x) {N X : ℝ}
    (hN0 : 0 < N) (hX : ∫ x in (0 : ℝ)..1, ρ x ^ ((5 : ℝ) / 3) = X) (hX0 : 0 < X) :
    ∫ x in (0 : ℝ)..1, (max (5 * ρ x ^ ((2 : ℝ) / 3) / X - 2 / N) 0) ^ ((3 : ℝ) / 2)
      ≤ 3 * √3 * N / X ^ ((3 : ℝ) / 2) := by
  have hc1 : Continuous fun x ↦
      (max (5 * ρ x ^ ((2 : ℝ) / 3) / X - 2 / N) 0) ^ ((3 : ℝ) / 2) := by
    refine Continuous.rpow_const ?_ fun _ ↦ Or.inr (by norm_num)
    refine Continuous.max ?_ continuous_const
    exact ((continuous_const.mul (hρ.rpow_const fun _ ↦ Or.inr (by norm_num))).div_const _).sub
      continuous_const
  have hc2 : Continuous fun x ↦ 3 * √3 * N * ρ x ^ ((5 : ℝ) / 3) / X ^ ((5 : ℝ) / 2) :=
    (continuous_const.mul (hρ.rpow_const fun _ ↦ Or.inr (by norm_num))).div_const _
  have hX5 : X ^ ((5 : ℝ) / 2) = X * X ^ ((3 : ℝ) / 2) := by
    rw [show (5 : ℝ) / 2 = 1 + 3 / 2 by norm_num, Real.rpow_add hX0, Real.rpow_one]
  have hX3 : 0 < X ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hX0 _
  calc ∫ x in (0 : ℝ)..1, (max (5 * ρ x ^ ((2 : ℝ) / 3) / X - 2 / N) 0) ^ ((3 : ℝ) / 2)
      ≤ ∫ x in (0 : ℝ)..1, 3 * √3 * N * ρ x ^ ((5 : ℝ) / 3) / X ^ ((5 : ℝ) / 2) :=
        intervalIntegral.integral_mono_on zero_le_one (hc1.intervalIntegrable _ _)
          (hc2.intervalIntegrable _ _) fun x _ ↦ excess_rpow_le (h0 x) hX0 hN0
    _ = 3 * √3 * N * X / X ^ ((5 : ℝ) / 2) := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, hX]
    _ = 3 * √3 * N / X ^ ((3 : ℝ) / 2) := by
        rw [hX5]
        field_simp

/-- The Hölder factor: `G = J² X³/N² ≤ 27` for the `3/2`-moment `J` of the Fermi-level excess
(`excess_integral_le`). -/
theorem excess_factor_le {ρ : ℝ → ℝ} (hρ : Continuous ρ) (h0 : ∀ x, 0 ≤ ρ x) {N X : ℝ}
    (hN0 : 0 < N) (hX : ∫ x in (0 : ℝ)..1, ρ x ^ ((5 : ℝ) / 3) = X) (hX0 : 0 < X) :
    (∫ x in (0 : ℝ)..1, (max (5 * ρ x ^ ((2 : ℝ) / 3) / X - 2 / N) 0) ^ ((3 : ℝ) / 2)) ^ 2
        * X ^ 3 / N ^ 2 ≤ 27 := by
  have hJ := excess_integral_le hρ h0 hN0 hX hX0
  obtain ⟨J, hJe⟩ : ∃ J : ℝ,
      ∫ x in (0 : ℝ)..1, (max (5 * ρ x ^ ((2 : ℝ) / 3) / X - 2 / N) 0) ^ ((3 : ℝ) / 2) = J :=
    ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := hJe ▸ intervalIntegral.integral_nonneg zero_le_one
    fun x _ ↦ Real.rpow_nonneg (le_max_right _ _) _
  rw [hJe] at hJ ⊢
  have hsq : J ^ 2 ≤ (3 * √3 * N / X ^ ((3 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ hJ0 hJ 2
  have hX3 : (X ^ ((3 : ℝ) / 2)) ^ 2 = X ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    norm_num
  have hrhs : (3 * √3 * N / X ^ ((3 : ℝ) / 2)) ^ 2 = 27 * N ^ 2 / X ^ 3 := by
    rw [div_pow, hX3, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  rw [hrhs] at hsq
  rw [div_le_iff₀ (by positivity)]
  have hX3p : 0 < X ^ 3 := by positivity
  calc J ^ 2 * X ^ 3 ≤ 27 * N ^ 2 / X ^ 3 * X ^ 3 := mul_le_mul_of_nonneg_right hsq hX3p.le
    _ = 27 * N ^ 2 := by field_simp

end LiebThirringSum

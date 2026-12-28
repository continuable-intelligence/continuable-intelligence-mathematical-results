import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false

/-!
# Normalisation and edge density of a square-well orbital

A level of the well of width `ℓ` and depth `v ^ 2` has wave number `k = v sin α` inside and decay
rate `q = v cos α` outside, `0 < α < π / 2`, and the level equation `k ℓ + 2 α = n π`. The orbital
is `sin (k x + α)` on `[0, ℓ]`, `sin α e^{-q t}` at distance `t` left of `0` and
`sin (k ℓ + α) e^{-q t}` at distance `t` right of `ℓ`.

* `sin_sq_wellLevel_edge`, `wellLevel_right_match`: the right edge has the value square `sin α ^ 2`
  and the log-derivative `-q` of the decaying tail;
* `integral_sin_sq_wellLevel`: `∫_0^ℓ sin (k x + α) ^ 2 = ℓ / 2 + sin α cos α / k`;
* `integral_tail_sq`: `∫_{t > 0} (a e^{-q t}) ^ 2 = a ^ 2 / (2 q)`;
* `wellOrbital_mass_eq`: the mass of the orbital is `ℓ / 2 + 1 / q`;
* `wellEdgeDensity_eq`: the edge density of the normalised orbital is
  `2 q k ^ 2 / (v ^ 2 (q ℓ + 2))`;
* `wellEdgeDensity_mul_len_eq`, `wellEdgeDensity_mul_len_ge`: times `ℓ` it is
  `2 sin α ^ 2 Q / (Q + 2)`, `Q = q ℓ`, and at least
  `2 sin α ^ 2 P / (P + 2 sin α)`, `P = (n - 1) π cos α`;
* `gapFactor_le_of_five_le`, `sq_mul_exp_le_peak`, `gapFactor_le_peak`: the factor
  `e^{-x/3} (1 + ε (1 + x) ^ 2)` decreases on `[5, ∞)` and is at most
  `e^{-x₀/3} + 36 e^{-5/3} ε` on `[x₀, ∞)` for `-1 ≤ x₀`.
-/

open Set Real MeasureTheory

namespace LiebThirringSum

/-- At a level `k ℓ + 2 α = n π` the right edge value `sin (k ℓ + α)` has the square of the left
edge value `sin α`. -/
theorem sin_sq_wellLevel_edge {k ℓ α : ℝ} {n : ℕ} (hlev : k * ℓ + 2 * α = n * π) :
    sin (k * ℓ + α) ^ 2 = sin α ^ 2 := by
  have h : k * ℓ + α = n * π - α := by linarith
  have hc : cos (n * π) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (n * π)
    rw [Real.sin_nat_mul_pi] at this
    linarith
  rw [h, Real.sin_sub, Real.sin_nat_mul_pi]
  linear_combination (sin α ^ 2) * hc

/-- The orbital matches the decaying tail at the right edge: `k cos (k ℓ + α) = -(q sin (k ℓ + α))`
for `k = v sin α`, `q = v cos α`. -/
theorem wellLevel_right_match {k q v ℓ α : ℝ} {n : ℕ} (hk : k = v * sin α) (hq : q = v * cos α)
    (hlev : k * ℓ + 2 * α = n * π) : k * cos (k * ℓ + α) = -(q * sin (k * ℓ + α)) := by
  have h : k * ℓ + α = n * π - α := by linarith
  rw [h, Real.cos_sub, Real.sin_sub, Real.sin_nat_mul_pi, hk, hq]
  ring

/-- `∫_0^ℓ sin (k x + α) ^ 2 = ℓ / 2 + sin α cos α / k` at a level `k ℓ + 2 α = n π`. -/
theorem integral_sin_sq_wellLevel {k ℓ α : ℝ} {n : ℕ} (hk : k ≠ 0)
    (hlev : k * ℓ + 2 * α = n * π) :
    ∫ x in (0 : ℝ)..ℓ, sin (k * x + α) ^ 2 = ℓ / 2 + sin α * cos α / k := by
  have h : k * ℓ + α = n * π - α := by linarith
  have hc : cos (n * π) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (n * π)
    rw [Real.sin_nat_mul_pi] at this
    linarith
  have hs : sin (k * ℓ + α) * cos (k * ℓ + α) = -(sin α * cos α) := by
    rw [h, Real.sin_sub, Real.cos_sub, Real.sin_nat_mul_pi]
    linear_combination (-(sin α * cos α)) * hc
  rw [intervalIntegral.integral_comp_mul_add (fun y => sin y ^ 2) hk α, integral_sin_sq,
    mul_zero, zero_add, hs, smul_eq_mul]
  field_simp
  ring

/-- `∫_{t > 0} (a e^{-q t}) ^ 2 = a ^ 2 / (2 q)` for `0 < q`. -/
theorem integral_tail_sq {q : ℝ} (hq : 0 < q) (a : ℝ) :
    ∫ t in Ioi (0 : ℝ), (a * exp (-q * t)) ^ 2 = a ^ 2 / (2 * q) := by
  have h : ∀ t : ℝ, (a * exp (-q * t)) ^ 2 = a ^ 2 * exp (-(2 * q) * t) := by
    intro t
    rw [mul_pow, sq (exp _), ← Real.exp_add, show -q * t + -q * t = -(2 * q) * t by ring]
  simp_rw [h]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero,
    neg_div_neg_eq, mul_one_div]

/-- The mass of the orbital, two tails and the well, is `ℓ / 2 + 1 / q`. -/
theorem wellOrbital_mass_eq {k q v ℓ α : ℝ} {n : ℕ} (hv : 0 < v) (hα0 : 0 < α)
    (hα1 : α < π / 2) (hk : k = v * sin α) (hq : q = v * cos α)
    (hlev : k * ℓ + 2 * α = n * π) :
    (∫ t in Ioi (0 : ℝ), (sin α * exp (-q * t)) ^ 2) +
        (∫ x in (0 : ℝ)..ℓ, sin (k * x + α) ^ 2) +
        (∫ t in Ioi (0 : ℝ), (sin (k * ℓ + α) * exp (-q * t)) ^ 2) = ℓ / 2 + 1 / q := by
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi hα0 (by linarith [pi_pos])
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hα1⟩
  have hk0 : 0 < k := by rw [hk]; exact mul_pos hv hs
  have hq0 : 0 < q := by rw [hq]; exact mul_pos hv hc
  rw [integral_tail_sq hq0, integral_tail_sq hq0, integral_sin_sq_wellLevel hk0.ne' hlev,
    sin_sq_wellLevel_edge hlev]
  have e1 : sin α * cos α / k = cos α / v := by
    rw [hk, div_eq_div_iff (mul_pos hv hs).ne' hv.ne']
    ring
  rw [e1, Real.sin_sq α, hq]
  field_simp
  ring

/-- The edge density of the normalised orbital: `sin α ^ 2 / (ℓ / 2 + 1 / q)` equals
`2 q k ^ 2 / (v ^ 2 (q ℓ + 2))`. -/
theorem wellEdgeDensity_eq {k q v ℓ α : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hℓ : 0 ≤ ℓ)
    (hk : k = v * sin α) :
    sin α ^ 2 / (ℓ / 2 + 1 / q) = 2 * q * k ^ 2 / (v ^ 2 * (q * ℓ + 2)) := by
  have h1 : ℓ / 2 + 1 / q ≠ 0 := by positivity
  have h2 : v ^ 2 * (q * ℓ + 2) ≠ 0 := by positivity
  rw [div_eq_div_iff h1 h2, hk]
  field_simp

/-- Edge density times width: `sin α ^ 2 / (ℓ / 2 + 1 / q) * ℓ = 2 sin α ^ 2 Q / (Q + 2)`,
`Q = q ℓ`. -/
theorem wellEdgeDensity_mul_len_eq {q ℓ α : ℝ} (hq0 : 0 < q) (hℓ : 0 ≤ ℓ) :
    sin α ^ 2 / (ℓ / 2 + 1 / q) * ℓ = 2 * sin α ^ 2 * (q * ℓ) / (q * ℓ + 2) := by
  have h1 : ℓ / 2 + 1 / q ≠ 0 := by positivity
  have h2 : q * ℓ + 2 ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, div_eq_div_iff h1 h2]
  field_simp

/-- The law in `n`: at the level `k ℓ + 2 α = n π`, `1 ≤ n`, the edge density times the width is
at least `2 sin α ^ 2 P / (P + 2 sin α)`, `P = (n - 1) π cos α`. -/
theorem wellEdgeDensity_mul_len_ge {k q v ℓ α : ℝ} {n : ℕ} (hn : 1 ≤ n) (hv : 0 < v)
    (hα0 : 0 < α) (hα1 : α < π / 2) (hk : k = v * sin α) (hq : q = v * cos α)
    (hlev : k * ℓ + 2 * α = n * π) :
    2 * sin α ^ 2 * ((n - 1) * π * cos α) / ((n - 1) * π * cos α + 2 * sin α) ≤
      sin α ^ 2 / (ℓ / 2 + 1 / q) * ℓ := by
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi hα0 (by linarith [pi_pos])
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hα1⟩
  have hk0 : 0 < k := by rw [hk]; exact mul_pos hv hs
  have hq0 : 0 < q := by rw [hq]; exact mul_pos hv hc
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hkl : (n - 1) * π ≤ k * ℓ := by nlinarith [pi_pos]
  have hℓ : 0 ≤ ℓ := by
    by_contra h
    nlinarith [mul_neg_of_pos_of_neg hk0 (not_le.mp h), pi_pos]
  have key : (n - 1) * π * cos α ≤ sin α * (q * ℓ) := by
    have e : sin α * (q * ℓ) = cos α * (k * ℓ) := by rw [hk, hq]; ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hkl hc.le]
  have hP : 0 ≤ (n - 1) * π * cos α := by
    have : (0 : ℝ) ≤ n - 1 := by linarith
    positivity
  rw [wellEdgeDensity_mul_len_eq hq0 hℓ, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left key (sq_nonneg (sin α)), sq_nonneg (sin α)]

/-- For `0 ≤ ε` and `5 ≤ x ≤ y`: `e^{-y/3} (1 + ε (1 + y) ^ 2) ≤ e^{-x/3} (1 + ε (1 + x) ^ 2)`. -/
theorem gapFactor_le_of_five_le {ε x y : ℝ} (hε : 0 ≤ ε) (hx : 5 ≤ x) (hxy : x ≤ y) :
    exp (-y / 3) * (1 + ε * (1 + y) ^ 2) ≤ exp (-x / 3) * (1 + ε * (1 + x) ^ 2) := by
  have h1 : 1 + y ≤ (1 + x) * exp ((y - x) / 6) := by
    have he := Real.add_one_le_exp ((y - x) / 6)
    nlinarith [mul_le_mul_of_nonneg_left he (by linarith : (0 : ℝ) ≤ 1 + x),
      mul_nonneg (by linarith : (0 : ℝ) ≤ x - 5) (by linarith : (0 : ℝ) ≤ y - x)]
  have h0 : 0 ≤ 1 + y := by linarith
  have h2 := mul_le_mul h1 h1 h0 (h0.trans h1)
  have h3 : exp (-y / 3) * (1 + y) ^ 2 ≤ exp (-x / 3) * (1 + x) ^ 2 := by
    calc exp (-y / 3) * (1 + y) ^ 2
        ≤ exp (-y / 3) * ((1 + x) * exp ((y - x) / 6) * ((1 + x) * exp ((y - x) / 6))) := by
          rw [sq]; exact mul_le_mul_of_nonneg_left h2 (exp_pos _).le
      _ = exp (-x / 3) * (1 + x) ^ 2 := by
          rw [show -x / 3 = -y / 3 + (y - x) / 6 + (y - x) / 6 by ring, Real.exp_add,
            Real.exp_add]
          ring
  have h4 : exp (-y / 3) ≤ exp (-x / 3) := Real.exp_le_exp.mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h3 hε]

/-- For `-1 ≤ x`: `e^{-x/3} (1 + x) ^ 2 ≤ 36 e^{-5/3}`, the value at `x = 5`. -/
theorem sq_mul_exp_le_peak {x : ℝ} (hx : -1 ≤ x) :
    exp (-x / 3) * (1 + x) ^ 2 ≤ 36 * exp (-5 / 3) := by
  have h1 : 1 + x ≤ 6 * exp ((x - 5) / 6) := by
    have he := Real.add_one_le_exp ((x - 5) / 6)
    linarith
  have h0 : 0 ≤ 1 + x := by linarith
  have h2 := mul_le_mul h1 h1 h0 (h0.trans h1)
  calc exp (-x / 3) * (1 + x) ^ 2
      ≤ exp (-x / 3) * (6 * exp ((x - 5) / 6) * (6 * exp ((x - 5) / 6))) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left h2 (exp_pos _).le
    _ = 36 * exp (-5 / 3) := by
        rw [show (-5 : ℝ) / 3 = -x / 3 + (x - 5) / 6 + (x - 5) / 6 by ring, Real.exp_add,
          Real.exp_add]
        ring

/-- For `0 ≤ ε`, `-1 ≤ x₀ ≤ x`: `e^{-x/3} (1 + ε (1 + x) ^ 2) ≤ e^{-x₀/3} + 36 e^{-5/3} ε`. -/
theorem gapFactor_le_peak {ε x₀ x : ℝ} (hε : 0 ≤ ε) (hx₀ : -1 ≤ x₀) (hx : x₀ ≤ x) :
    exp (-x / 3) * (1 + ε * (1 + x) ^ 2) ≤ exp (-x₀ / 3) + 36 * exp (-5 / 3) * ε := by
  have h1 := sq_mul_exp_le_peak (hx₀.trans hx)
  have h2 : exp (-x / 3) ≤ exp (-x₀ / 3) := Real.exp_le_exp.mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h1 hε]

end LiebThirringSum

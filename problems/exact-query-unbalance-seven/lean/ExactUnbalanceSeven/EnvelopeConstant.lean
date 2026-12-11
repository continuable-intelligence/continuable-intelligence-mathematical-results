import ExactUnbalanceSeven.Family

/-! # The constant of the envelope `γ_m ≤ 2 / (m + a)` for `d = 7`

For `d = 7` and `γ_{m-2} = 2 / (m + a - 2)` the difference `2 / (m + a) - γ_m`, with `γ_m` given by
the recursion `next`, is `N_a(m) / D_a(m)` with the denominator
`D_a(m) = (m + a) (m + a - 4) (m² - 49)²`, positive for `m > 7` and `m + a > 4`, and the numerator
`N_a`, a polynomial of degree at most three in `m` whose coefficient of `m³` is `1 · (8 a - 204)`.
So `26` is the least integer `a` with a positive coefficient of `m³`, and the least integer
above `25`. The chain (`Chain.lean`) uses `a = 32`, where the coefficient is `52`. -/

set_option autoImplicit false

namespace ExactUnbalanceSeven

open Polynomial

/-- The numerator `N_a(m)` of `2 / (m + a) - γ_m` for `γ_{m-2} = 2 / (m + a - 2)` and `d = 7`. -/
noncomputable def envNum (a : ℝ) : ℝ[X] :=
  C (8 * a - 204) * X ^ 3 + C (-204 * a - 1617) * X ^ 2 + C (14406 - 4802 * a) * X +
    C (2401 * (a - 4) * (2 - a))

/-- Clearing the denominators of `2 / (m + a) - γ_m`, where all of them are nonzero. -/
theorem envelope_numerator (a m : ℝ) (h0 : m + a ≠ 0) (h2 : m + a - 2 ≠ 0)
    (h4 : m + a - 4 ≠ 0) (h7 : m ^ 2 - 7 ^ 2 ≠ 0) :
    2 / (m + a) - next 7 m (2 / (m + a - 2)) =
      (envNum a).eval m / ((m + a) * (m + a - 4) * (m ^ 2 - 7 ^ 2) ^ 2) := by
  have e : 2 / (m + a - 2) / (1 - 2 / (m + a - 2)) = 2 / (m + a - 4) := by
    rw [show (1 : ℝ) - 2 / (m + a - 2) = (m + a - 4) / (m + a - 2) by field_simp; ring,
      div_div_div_cancel_right₀ h2]
  rw [next, e]
  simp only [envNum, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  field_simp
  ring

/-- The side conditions of `envelope_numerator` hold at `a = 0`, `m = 10`. -/
theorem envelope_numerator_witness :
    ∃ a m : ℝ, ∃ (_ : m + a ≠ 0) (_ : m + a - 2 ≠ 0) (_ : m + a - 4 ≠ 0)
      (_ : m ^ 2 - 7 ^ 2 ≠ 0), True :=
  ⟨0, 10, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

/-- The cleared denominator is positive for `m > 7` and `m + a > 4`. -/
theorem envelope_denominator_pos (a m : ℝ) (h7 : 7 < m) (h4 : 4 < m + a) :
    0 < (m + a) * (m + a - 4) * (m ^ 2 - 7 ^ 2) ^ 2 := by
  have : 0 < m ^ 2 - 7 ^ 2 := by nlinarith
  have : 0 < m + a - 4 := by linarith
  positivity

/-- The side conditions of `envelope_denominator_pos` hold at `a = 0`, `m = 10`. -/
theorem envelope_denominator_pos_witness :
    ∃ a m : ℝ, ∃ (_ : 7 < m) (_ : 4 < m + a), True :=
  ⟨0, 10, by norm_num, by norm_num, trivial⟩

/-- The numerator has degree at most three in `m`. -/
theorem envNum_natDegree (a : ℝ) : (envNum a).natDegree ≤ 3 := by
  unfold envNum
  compute_degree

/-- The coefficient of `m³` is the multiple `1 · (8 a - 204)`. -/
theorem envNum_coeff_three (a : ℝ) : (envNum a).coeff 3 = 1 * (8 * a - 204) := by
  simp only [envNum, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

/-- `26` is the least integer `a` with a positive coefficient of `m³`, and the least integer
above `25`. -/
theorem envelope_constant :
    IsLeast {k : ℤ | 0 < (envNum k).coeff 3} 26 ∧ IsLeast {k : ℤ | (25 : ℝ) < k} 26 := by
  refine ⟨⟨?_, fun k hk => ?_⟩, ⟨by norm_num, fun k hk => ?_⟩⟩
  · simp only [Set.mem_ofPred_eq, envNum_coeff_three]
    norm_num
  · simp only [Set.mem_ofPred_eq, envNum_coeff_three] at hk
    have : (51 / 2 : ℝ) < k := by linarith
    have : (25 : ℤ) < k := by
      have h : (25 : ℝ) < k := by linarith
      exact_mod_cast h
    omega
  · simp only [Set.mem_ofPred_eq] at hk
    have : (25 : ℤ) < k := by exact_mod_cast hk
    omega

end ExactUnbalanceSeven

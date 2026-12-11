import Mathlib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-!
# A Haagerup tensor factorisation of the bipyramid multiplier

The points `0, 1, -1, i√3, -i√3`, written with `ω = (-1 + i√3) / 2` as `0, 1, -1, 2ω + 1,
-(2ω + 1)`. With `t = (1 + √33) / 4` (so `2t² = t + 4`), the weights
`d = (1, 1, (t - 1) / 3, (5 - 2t) / 12, (5 - 2t) / 12)` and the vectors `u i`, `v j` below,
`∑ k, d k * u i k * v j k = conj (a i - a j) / (a i - a j)` for `i ≠ j`,
`∑ k, d k ‖u i k‖² = t²` and `∑ k, d k ‖v j k‖² = 1`. All identities are polynomial identities in
`t` and `ω` modulo `2t² - t - 4` and `ω² + ω + 1`.
-/

namespace BipyramidFuglede

open ComplexConjugate Complex

/-- `t = (1 + √33) / 4`. -/
noncomputable def t : ℝ := (1 + √33) / 4

/-- `ω = (-1 + i√3) / 2`, a primitive cube root of unity. -/
noncomputable def ω : ℂ := (-1 + √3 * I) / 2

theorem t_rel : 2 * t ^ 2 = t + 4 := by
  have h : √33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  unfold t
  linear_combination h / 8

theorem t_relC : 2 * (t : ℂ) ^ 2 = t + 4 := by
  exact_mod_cast t_rel

theorem one_le_t : 1 ≤ t := by
  have h : (3 : ℝ) ≤ √33 := by
    rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  unfold t
  linarith

theorem t_le : t ≤ 5 / 2 := by
  have h : √33 ≤ 9 := by
    rw [show (9 : ℝ) = √81 by rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  unfold t
  linarith

theorem sqrt3_sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem ω_rel : ω ^ 2 + ω + 1 = 0 := by
  have h := sqrt3_sq
  unfold ω
  linear_combination (I ^ 2 / 4) * h + (3 / 4 : ℂ) * I_sq

theorem conj_ω : conj ω = -1 - ω := by
  unfold ω
  rw [map_div₀, map_add, map_neg, map_one, map_mul, conj_ofReal, conj_I, map_ofNat]
  ring

theorem sqrt3_I : (√3 : ℂ) * I = 2 * ω + 1 := by
  unfold ω
  ring

/-- The points `0, 1, -1, i√3, -i√3`. -/
noncomputable def pts : Fin 5 → ℂ := ![0, 1, -1, 2 * ω + 1, -(2 * ω + 1)]

/-- Their complex conjugates. -/
noncomputable def cpts : Fin 5 → ℂ := ![0, 1, -1, -(2 * ω + 1), 2 * ω + 1]

/-- The weights. -/
noncomputable def dR : Fin 5 → ℝ := ![1, 1, (t - 1) / 3, (5 - 2 * t) / 12, (5 - 2 * t) / 12]

/-- The left vectors (rows). -/
noncomputable def uC : Fin 5 → Fin 5 → ℂ :=
  ![![1, 1, -t, t / 2, t / 2],
    ![0, 1, 0, 0, t + 2],
    ![1, 0, 0, t + 2, 0],
    ![ω, ω ^ 2, -t, t * ω / 2, t * ω ^ 2 / 2],
    ![ω ^ 2, ω, -t, t * ω ^ 2 / 2, t * ω / 2]]

/-- The right vectors (rows), the complex conjugates of `w j` with
`w = (1/2, 1/2, 1, 1, 1), e₀, e₁, (ω/2, ω²/2, 1, ω, ω²), (ω²/2, ω/2, 1, ω², ω)`. -/
noncomputable def vC : Fin 5 → Fin 5 → ℂ :=
  ![![1 / 2, 1 / 2, 1, 1, 1],
    ![1, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0],
    ![(-1 - ω) / 2, (-1 - ω) ^ 2 / 2, 1, -1 - ω, (-1 - ω) ^ 2],
    ![(-1 - ω) ^ 2 / 2, (-1 - ω) / 2, 1, (-1 - ω) ^ 2, -1 - ω]]

theorem dR_nonneg (k : Fin 5) : 0 ≤ dR k := by
  have h₁ := one_le_t
  have h₂ := t_le
  fin_cases k <;> simp [dR] <;> linarith

theorem mult_0_0 : (∑ k, (dR k : ℂ) * uC 0 k * vC 0 k) * (pts 0 - pts 0) = cpts 0 - cpts 0 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (0) * ht + (0) * hω

theorem mult_0_1 : (∑ k, (dR k : ℂ) * uC 0 k * vC 1 k) * (pts 0 - pts 1) = cpts 0 - cpts 1 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (0) * ht + (0) * hω

theorem mult_0_2 : (∑ k, (dR k : ℂ) * uC 0 k * vC 2 k) * (pts 0 - pts 2) = cpts 0 - cpts 2 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (0) * ht + (0) * hω

theorem mult_0_3 : (∑ k, (dR k : ℂ) * uC 0 k * vC 3 k) * (pts 0 - pts 3) = cpts 0 - cpts 3 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (ω^3/12 + ω^2/8 + 3*ω/8 + 1/6) * ht + (-(t : ℂ)*ω/3 - (t : ℂ)/6 - 2*ω/3
      - 1/3) * hω

theorem mult_0_4 : (∑ k, (dR k : ℂ) * uC 0 k * vC 4 k) * (pts 0 - pts 4) = cpts 0 - cpts 4 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (-ω^3/12 - ω^2/8 - 3*ω/8 - 1/6) * ht + ((t : ℂ)*ω/3 + (t : ℂ)/6 + 2*ω/3
      + 1/3) * hω

theorem mult_1_0 : (∑ k, (dR k : ℂ) * uC 1 k * vC 0 k) * (pts 1 - pts 0) = cpts 1 - cpts 0 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (-1/12) * ht + (0) * hω

theorem mult_1_1 : (∑ k, (dR k : ℂ) * uC 1 k * vC 1 k) * (pts 1 - pts 1) = cpts 1 - cpts 1 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (0) * ht + (0) * hω

theorem mult_1_2 : (∑ k, (dR k : ℂ) * uC 1 k * vC 2 k) * (pts 1 - pts 2) = cpts 1 - cpts 2 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (0) * ht + (0) * hω

theorem mult_1_3 : (∑ k, (dR k : ℂ) * uC 1 k * vC 3 k) * (pts 1 - pts 3) = cpts 1 - cpts 3 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (ω^3/6 + ω^2/3 + ω/6) * ht + (-2*ω - 2) * hω

theorem mult_1_4 : (∑ k, (dR k : ℂ) * uC 1 k * vC 4 k) * (pts 1 - pts 4) = cpts 1 - cpts 4 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (ω^2/6 + ω/3 + 1/6) * ht + (-2) * hω

theorem mult_2_0 : (∑ k, (dR k : ℂ) * uC 2 k * vC 0 k) * (pts 2 - pts 0) = cpts 2 - cpts 0 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (1/12) * ht + (0) * hω

theorem mult_2_1 : (∑ k, (dR k : ℂ) * uC 2 k * vC 1 k) * (pts 2 - pts 1) = cpts 2 - cpts 1 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (0) * ht + (0) * hω

theorem mult_2_2 : (∑ k, (dR k : ℂ) * uC 2 k * vC 2 k) * (pts 2 - pts 2) = cpts 2 - cpts 2 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (0) * ht + (0) * hω

theorem mult_2_3 : (∑ k, (dR k : ℂ) * uC 2 k * vC 3 k) * (pts 2 - pts 3) = cpts 2 - cpts 3 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (-ω^2/6 - ω/3 - 1/6) * ht + (2) * hω

theorem mult_2_4 : (∑ k, (dR k : ℂ) * uC 2 k * vC 4 k) * (pts 2 - pts 4) = cpts 2 - cpts 4 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (-ω^3/6 - ω^2/3 - ω/6) * ht + (2*ω + 2) * hω

theorem mult_3_0 : (∑ k, (dR k : ℂ) * uC 3 k * vC 0 k) * (pts 3 - pts 0) = cpts 3 - cpts 0 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (-ω^3/12 - ω^2/8 - 3*ω/8 - 1/6) * ht + ((t : ℂ)*ω/3 + (t : ℂ)/6 + 2*ω/3
      + 1/3) * hω

theorem mult_3_1 : (∑ k, (dR k : ℂ) * uC 3 k * vC 1 k) * (pts 3 - pts 1) = cpts 3 - cpts 1 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (0) * ht + (2) * hω

theorem mult_3_2 : (∑ k, (dR k : ℂ) * uC 3 k * vC 2 k) * (pts 3 - pts 2) = cpts 3 - cpts 2 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (0) * ht + (2*ω) * hω

theorem mult_3_3 : (∑ k, (dR k : ℂ) * uC 3 k * vC 3 k) * (pts 3 - pts 3) = cpts 3 - cpts 3 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (0) * ht + (0) * hω

theorem mult_3_4 : (∑ k, (dR k : ℂ) * uC 3 k * vC 4 k) * (pts 3 - pts 4) = cpts 3 - cpts 4 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (-ω^3/6 - ω^2/4 - 3*ω/4 - 1/3) * ht + (2*(t : ℂ)*ω/3 + (t : ℂ)/3 + 4*ω/3
      + 2/3) * hω

theorem mult_4_0 : (∑ k, (dR k : ℂ) * uC 4 k * vC 0 k) * (pts 4 - pts 0) = cpts 4 - cpts 0 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (ω^3/12 + ω^2/8 + 3*ω/8 + 1/6) * ht + (-(t : ℂ)*ω/3 - (t : ℂ)/6 - 2*ω/3
      - 1/3) * hω

theorem mult_4_1 : (∑ k, (dR k : ℂ) * uC 4 k * vC 1 k) * (pts 4 - pts 1) = cpts 4 - cpts 1 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (0) * ht + (-2*ω) * hω

theorem mult_4_2 : (∑ k, (dR k : ℂ) * uC 4 k * vC 2 k) * (pts 4 - pts 2) = cpts 4 - cpts 2 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (0) * ht + (-2) * hω

theorem mult_4_3 : (∑ k, (dR k : ℂ) * uC 4 k * vC 3 k) * (pts 4 - pts 3) = cpts 4 - cpts 3 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (ω^3/6 + ω^2/4 + 3*ω/4 + 1/3) * ht + (-2*(t : ℂ)*ω/3 - (t : ℂ)/3 - 4*ω/3
      - 2/3) * hω

theorem mult_4_4 : (∑ k, (dR k : ℂ) * uC 4 k * vC 4 k) * (pts 4 - pts 4) = cpts 4 - cpts 4 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (0) * ht + (0) * hω

theorem unorm_0 : ∑ k, (dR k : ℂ) * (uC 0 k * conj (uC 0 k)) = (t : ℂ) ^ 2 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one, 
    map_add, map_sub, map_mul, map_neg, map_one, map_zero, map_div₀, map_pow, map_ofNat, conj_ω,
    Complex.conj_ofReal]
  push_cast
  linear_combination ((t : ℂ)/8 - 1/2) * ht + (0) * hω

theorem unorm_1 : ∑ k, (dR k : ℂ) * (uC 1 k * conj (uC 1 k)) = (t : ℂ) ^ 2 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one, 
    map_add, map_sub, map_mul, map_neg, map_one, map_zero, map_div₀, map_pow, map_ofNat, conj_ω,
    Complex.conj_ofReal]
  push_cast
  linear_combination (-(t : ℂ)/12 - 2/3) * ht + (0) * hω

theorem unorm_2 : ∑ k, (dR k : ℂ) * (uC 2 k * conj (uC 2 k)) = (t : ℂ) ^ 2 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one, 
    map_add, map_sub, map_mul, map_neg, map_one, map_zero, map_div₀, map_pow, map_ofNat, conj_ω,
    Complex.conj_ofReal]
  push_cast
  linear_combination (-(t : ℂ)/12 - 2/3) * ht + (0) * hω

theorem unorm_3 : ∑ k, (dR k : ℂ) * (uC 3 k * conj (uC 3 k)) = (t : ℂ) ^ 2 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one, 
    map_add, map_sub, map_mul, map_neg, map_one, map_zero, map_div₀, map_pow, map_ofNat, conj_ω,
    Complex.conj_ofReal]
  push_cast
  linear_combination (-(t : ℂ)*ω^4/48 - (t : ℂ)*ω^3/24 + (t : ℂ)*ω/48 + (t : ℂ)/6 + ω^4/24
      + ω^3/12 - ω/24 - 7/12) * ht + (-(t : ℂ)*ω^2/24 - (t : ℂ)*ω/24 + (t : ℂ)/12 + 7*ω^2/6
      + 7*ω/6 - 7/3) * hω

theorem unorm_4 : ∑ k, (dR k : ℂ) * (uC 4 k * conj (uC 4 k)) = (t : ℂ) ^ 2 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one, 
    map_add, map_sub, map_mul, map_neg, map_one, map_zero, map_div₀, map_pow, map_ofNat, conj_ω,
    Complex.conj_ofReal]
  push_cast
  linear_combination (-(t : ℂ)*ω^4/48 - (t : ℂ)*ω^3/24 + (t : ℂ)*ω/48 + (t : ℂ)/6 + ω^4/24
      + ω^3/12 - ω/24 - 7/12) * ht + (-(t : ℂ)*ω^2/24 - (t : ℂ)*ω/24 + (t : ℂ)/12 + 7*ω^2/6
      + 7*ω/6 - 7/3) * hω

theorem vnorm_0 : ∑ k, (dR k : ℂ) * (vC 0 k * conj (vC 0 k)) = 1 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one, 
    map_add, map_sub, map_mul, map_neg, map_one, map_zero, map_div₀, map_pow, map_ofNat, conj_ω,
    Complex.conj_ofReal]
  push_cast
  linear_combination (0) * ht + (0) * hω

theorem vnorm_1 : ∑ k, (dR k : ℂ) * (vC 1 k * conj (vC 1 k)) = 1 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one, 
    map_add, map_sub, map_mul, map_neg, map_one, map_zero, map_div₀, map_pow, map_ofNat, conj_ω,
    Complex.conj_ofReal]
  push_cast
  linear_combination (0) * ht + (0) * hω

theorem vnorm_2 : ∑ k, (dR k : ℂ) * (vC 2 k * conj (vC 2 k)) = 1 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one, 
    map_add, map_sub, map_mul, map_neg, map_one, map_zero, map_div₀, map_pow, map_ofNat, conj_ω,
    Complex.conj_ofReal]
  push_cast
  linear_combination (0) * ht + (0) * hω

theorem vnorm_3 : ∑ k, (dR k : ℂ) * (vC 3 k * conj (vC 3 k)) = 1 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one, 
    map_add, map_sub, map_mul, map_neg, map_one, map_zero, map_div₀, map_pow, map_ofNat, conj_ω,
    Complex.conj_ofReal]
  push_cast
  linear_combination (0) * ht + (-(t : ℂ)*ω^2/6 - (t : ℂ)*ω/6 + (t : ℂ)/3 + 2*ω^2/3 + 2*ω/3
      - 4/3) * hω

theorem vnorm_4 : ∑ k, (dR k : ℂ) * (vC 4 k * conj (vC 4 k)) = 1 := by
  have ht := t_relC
  have hω := ω_rel
  simp only [Fin.sum_univ_five, uC, vC, dR, pts, cpts, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one, 
    map_add, map_sub, map_mul, map_neg, map_one, map_zero, map_div₀, map_pow, map_ofNat, conj_ω,
    Complex.conj_ofReal]
  push_cast
  linear_combination (0) * ht + (-(t : ℂ)*ω^2/6 - (t : ℂ)*ω/6 + (t : ℂ)/3 + 2*ω^2/3 + 2*ω/3
      - 4/3) * hω


end BipyramidFuglede

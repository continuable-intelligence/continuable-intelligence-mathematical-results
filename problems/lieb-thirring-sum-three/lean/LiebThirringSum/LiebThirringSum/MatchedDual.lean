import LiebThirringSum.Bridge

set_option autoImplicit false

/-!
# The matched dual of the kinetic ratio in three dimensions

For a periodic state with kinetic energy `T > 0` and `X = ∫ ρ^{5/3} > 0` per cell put
`Φ = T/(K₃^cl X)` and `U = W ρ^{2/3}`, `W = 5T/(3X)`. Pointwise `U^{5/2} = W^{5/2} ρ^{5/3}`, so
`∫ U^{5/2} = W^{5/2} X`, and the constants are matched:
`L^cl_{1,3} (5/3)^{5/2} (K₃^cl)^{3/2} = 2/3`, hence `L^cl_{1,3} W^{5/2} X = (2/3) T Φ^{3/2}`.
The state itself is a competitor for the trace `S = Tr(-Δ - U)_-`, which gives
`S ≥ ∫ U ρ - T = (2/3) T`; then `L^cl_{1,3} ∫ U^{5/2} ≤ S Φ^{3/2}`, and `Φ < 1` forces
`L^cl_{1,3} ∫ U^{5/2} < S`: the potential of any state with `Φ < 1` violates the periodic
inequality with the semiclassical constant.

For the vertex, a state with kinetic energy `T'`, `X' = ∫ ρ'^{5/3}` and
`S = ∫ U ρ' - T' > 0`, Hölder's inequality `∫ U ρ' ≤ (∫ U^{5/2})^{2/5} X'^{3/5}` and the
pointwise Legendre step (`young_pointwise`) at a scale fixed by `S` give
`T' ≤ K₃^cl X' (L^cl_{1,3} ∫ U^{5/2} / S)^{2/3}`; with `S ≥ (2/3) T` the right side is at most
`K₃^cl X' Φ`. So the self-consistent step does not raise the ratio.

* `pot_rpow`, `Kcl3_rpow`, `matched_constant`, `matched_dual`;
* `dual_le`, `dual_lt_of_ratio_lt_one`;
* `young_scale`, `vertex_le`, `holder_five`, `vertex_ratio_le`.
-/

open MeasureTheory

namespace LiebThirringSum

/-- `(W t^{2/3})^{5/2} = W^{5/2} t^{5/3}` for `W, t ≥ 0`. -/
theorem pot_rpow {W t : ℝ} (hW : 0 ≤ W) (ht : 0 ≤ t) :
    (W * t ^ ((2 : ℝ) / 3)) ^ ((5 : ℝ) / 2) = W ^ ((5 : ℝ) / 2) * t ^ ((5 : ℝ) / 3) := by
  rw [Real.mul_rpow hW (Real.rpow_nonneg ht _), ← Real.rpow_mul ht,
    show (2 : ℝ) / 3 * (5 / 2) = 5 / 3 by norm_num]

/-- `(K₃^cl)^{3/2} = (3/5)^{3/2} · 6π²`. -/
theorem Kcl3_rpow : Kcl3 ^ ((3 : ℝ) / 2) = (3 / 5 : ℝ) ^ ((3 : ℝ) / 2) * (6 * Real.pi ^ 2) := by
  have hc : (0 : ℝ) ≤ 6 * Real.pi ^ 2 := by positivity
  rw [Kcl3, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hc _), ← Real.rpow_mul hc,
    show (2 : ℝ) / 3 * (3 / 2) = 1 by norm_num, Real.rpow_one]

/-- The matched constants: `L^cl_{1,3} (5/3)^{5/2} (K₃^cl)^{3/2} = 2/3`. -/
theorem matched_constant :
    Lcl13 * (5 / 3 : ℝ) ^ ((5 : ℝ) / 2) * Kcl3 ^ ((3 : ℝ) / 2) = 2 / 3 := by
  have h1 : (5 / 3 : ℝ) ^ ((5 : ℝ) / 2) = 5 / 3 * (5 / 3 : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [show (5 : ℝ) / 2 = 1 + 3 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  have h2 : (5 / 3 : ℝ) ^ ((3 : ℝ) / 2) * (3 / 5 : ℝ) ^ ((3 : ℝ) / 2) = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num),
      show (5 / 3 : ℝ) * (3 / 5) = 1 by norm_num, Real.one_rpow]
  have hpi : (0 : ℝ) < Real.pi ^ 2 := by positivity
  rw [Kcl3_rpow, h1, Lcl13]
  calc 1 / (15 * Real.pi ^ 2) * (5 / 3 * (5 / 3 : ℝ) ^ ((3 : ℝ) / 2))
        * ((3 / 5 : ℝ) ^ ((3 : ℝ) / 2) * (6 * Real.pi ^ 2))
      = 1 / (15 * Real.pi ^ 2) * (5 / 3) * (6 * Real.pi ^ 2)
        * ((5 / 3 : ℝ) ^ ((3 : ℝ) / 2) * (3 / 5 : ℝ) ^ ((3 : ℝ) / 2)) := by ring
    _ = 2 / 3 := by
      rw [h2, mul_one]
      field_simp
      ring

/-- `L^cl_{1,3} ∫ U^{5/2} = (2/3) T Φ^{3/2}` for `U = W ρ^{2/3}`, `W = 5T/(3X)`. -/
theorem matched_dual {T X : ℝ} (hT : 0 < T) (hX : 0 < X) :
    Lcl13 * ((5 * T / (3 * X)) ^ ((5 : ℝ) / 2) * X)
      = 2 / 3 * T * (T / (Kcl3 * X)) ^ ((3 : ℝ) / 2) := by
  have hK : 0 < Kcl3 := Kcl3_pos
  have hX0 : X ≠ 0 := hX.ne'
  have hr0 : 0 < T / X := div_pos hT hX
  have e1 : 5 * T / (3 * X) = 5 / 3 * (T / X) := by ring
  have e2 : T / (Kcl3 * X) = T / X / Kcl3 := by ring
  have e3 : (T / X) ^ ((5 : ℝ) / 2) = T / X * (T / X) ^ ((3 : ℝ) / 2) := by
    rw [show (5 : ℝ) / 2 = 1 + 3 / 2 by norm_num, Real.rpow_add hr0, Real.rpow_one]
  have hk : Kcl3 ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hK _).ne'
  have hc : Lcl13 * (5 / 3 : ℝ) ^ ((5 : ℝ) / 2) = 2 / 3 / Kcl3 ^ ((3 : ℝ) / 2) := by
    rw [eq_div_iff hk]
    exact matched_constant
  have hTX : T / X * X = T := div_mul_cancel₀ T hX0
  rw [e1, e2, Real.mul_rpow (by norm_num) hr0.le, Real.div_rpow hr0.le hK.le, e3]
  calc Lcl13 * ((5 / 3 : ℝ) ^ ((5 : ℝ) / 2) * (T / X * (T / X) ^ ((3 : ℝ) / 2)) * X)
      = Lcl13 * (5 / 3 : ℝ) ^ ((5 : ℝ) / 2) * (T / X * X) * (T / X) ^ ((3 : ℝ) / 2) := by ring
    _ = 2 / 3 * T * ((T / X) ^ ((3 : ℝ) / 2) / Kcl3 ^ ((3 : ℝ) / 2)) := by
      rw [hc, hTX]
      ring

/-- With `S ≥ (2/3) T` (the state as a competitor): `L^cl_{1,3} ∫ U^{5/2} ≤ S Φ^{3/2}`. -/
theorem dual_le {T X S : ℝ} (hT : 0 < T) (hX : 0 < X) (hS : 2 / 3 * T ≤ S) :
    Lcl13 * ((5 * T / (3 * X)) ^ ((5 : ℝ) / 2) * X) ≤ S * (T / (Kcl3 * X)) ^ ((3 : ℝ) / 2) := by
  rw [matched_dual hT hX]
  have hΦ : 0 ≤ (T / (Kcl3 * X)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_nonneg (div_pos hT (mul_pos Kcl3_pos hX)).le _
  nlinarith

/-- A state with `Φ < 1` and `S ≥ (2/3) T` gives `L^cl_{1,3} ∫ U^{5/2} < S`. -/
theorem dual_lt_of_ratio_lt_one {T X S : ℝ} (hT : 0 < T) (hX : 0 < X) (hS : 2 / 3 * T ≤ S)
    (hΦ : T < Kcl3 * X) :
    Lcl13 * ((5 * T / (3 * X)) ^ ((5 : ℝ) / 2) * X) < S := by
  rw [matched_dual hT hX]
  have hKX : 0 < Kcl3 * X := mul_pos Kcl3_pos hX
  have h0 : 0 ≤ T / (Kcl3 * X) := (div_pos hT hKX).le
  have h1 : T / (Kcl3 * X) < 1 := (div_lt_one hKX).2 hΦ
  have h2 : (T / (Kcl3 * X)) ^ ((3 : ℝ) / 2) < 1 := Real.rpow_lt_one h0 h1 (by norm_num)
  nlinarith

/-- The Legendre step at the scale fixed by `S > 0`:
`A z ≤ S + K₃^cl z^{5/3} (L^cl_{1,3} A^{5/2} / S)^{2/3}`. -/
theorem young_scale {A z S : ℝ} (hA : 0 < A) (hz : 0 ≤ z) (hS : 0 < S) :
    A * z ≤ S + Kcl3 * z ^ ((5 : ℝ) / 3) * (Lcl13 * A ^ ((5 : ℝ) / 2) / S) ^ ((2 : ℝ) / 3) := by
  have hA5 : 0 < A ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hA _
  have hQ0 : 0 < Lcl13 * A ^ ((5 : ℝ) / 2) := mul_pos Lcl13_pos hA5
  have hq0 : 0 < S / (Lcl13 * A ^ ((5 : ℝ) / 2)) := div_pos hS hQ0
  have hκ0 : 0 < (S / (Lcl13 * A ^ ((5 : ℝ) / 2))) ^ ((2 : ℝ) / 5) := Real.rpow_pos_of_pos hq0 _
  have hy := young_pointwise (mul_nonneg hκ0.le hA.le) (div_nonneg hz hκ0.le)
  have e0 : (S / (Lcl13 * A ^ ((5 : ℝ) / 2))) ^ ((2 : ℝ) / 5) * A
      * (z / (S / (Lcl13 * A ^ ((5 : ℝ) / 2))) ^ ((2 : ℝ) / 5)) = A * z := by
    field_simp
  have e1 : Lcl13 * ((S / (Lcl13 * A ^ ((5 : ℝ) / 2))) ^ ((2 : ℝ) / 5) * A) ^ ((5 : ℝ) / 2)
      = S := by
    rw [Real.mul_rpow hκ0.le hA.le, ← Real.rpow_mul hq0.le,
      show (2 : ℝ) / 5 * (5 / 2) = 1 by norm_num, Real.rpow_one]
    have hL : Lcl13 ≠ 0 := Lcl13_pos.ne'
    have hA5' : A ^ ((5 : ℝ) / 2) ≠ 0 := hA5.ne'
    field_simp
  have e2 : Kcl3 * (z / (S / (Lcl13 * A ^ ((5 : ℝ) / 2))) ^ ((2 : ℝ) / 5)) ^ ((5 : ℝ) / 3)
      = Kcl3 * z ^ ((5 : ℝ) / 3) * (Lcl13 * A ^ ((5 : ℝ) / 2) / S) ^ ((2 : ℝ) / 3) := by
    have hQS : Lcl13 * A ^ ((5 : ℝ) / 2) / S = (S / (Lcl13 * A ^ ((5 : ℝ) / 2)))⁻¹ :=
      (inv_div _ _).symm
    rw [Real.div_rpow hz hκ0.le, ← Real.rpow_mul hq0.le,
      show (2 : ℝ) / 5 * (5 / 3) = 2 / 3 by norm_num, hQS, Real.inv_rpow hq0.le]
    ring
  rw [e0, e1, e2] at hy
  exact hy

/-- The vertex bound: `T' + S ≤ I^{2/5} X'^{3/5}` (Hölder with `S = ∫ U ρ' - T'`) gives
`T' ≤ K₃^cl X' (L^cl_{1,3} I / S)^{2/3}`. -/
theorem vertex_le {Tv Xv I S : ℝ} (hXv : 0 ≤ Xv) (hI : 0 < I) (hS : 0 < S)
    (hH : Tv + S ≤ I ^ ((2 : ℝ) / 5) * Xv ^ ((3 : ℝ) / 5)) :
    Tv ≤ Kcl3 * Xv * (Lcl13 * I / S) ^ ((2 : ℝ) / 3) := by
  have hA : 0 < I ^ ((2 : ℝ) / 5) := Real.rpow_pos_of_pos hI _
  have hy := young_scale hA (Real.rpow_nonneg hXv ((3 : ℝ) / 5)) hS
  rw [← Real.rpow_mul hI.le, ← Real.rpow_mul hXv,
    show (2 : ℝ) / 5 * (5 / 2) = 1 by norm_num, show (3 : ℝ) / 5 * (5 / 3) = 1 by norm_num,
    Real.rpow_one, Real.rpow_one] at hy
  linarith

/-- Hölder's inequality with the exponents `5/2` and `5/3`. -/
theorem holder_five {α : Type*} [MeasurableSpace α] {μ : Measure α} {U ρ : α → ℝ}
    (hU : 0 ≤ᵐ[μ] U) (hρ : 0 ≤ᵐ[μ] ρ) (hUm : MemLp U (ENNReal.ofReal (5 / 2)) μ)
    (hρm : MemLp ρ (ENNReal.ofReal (5 / 3)) μ) :
    ∫ x, U x * ρ x ∂μ
      ≤ (∫ x, U x ^ ((5 : ℝ) / 2) ∂μ) ^ ((2 : ℝ) / 5)
        * (∫ x, ρ x ^ ((5 : ℝ) / 3) ∂μ) ^ ((3 : ℝ) / 5) := by
  have hpq : (5 / 2 : ℝ).HolderConjugate (5 / 3) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hU hρ hUm hρm
  rwa [show (1 : ℝ) / (5 / 2) = 2 / 5 by norm_num,
    show (1 : ℝ) / (5 / 3) = 3 / 5 by norm_num] at h

/-- The self-consistent step does not raise the ratio: for the potential `U = W ρ^{2/3}`,
`W = 5T/(3X)`, of a state with `S ≥ (2/3) T`, every state with
`T' + S ≤ (∫ U^{5/2})^{2/5} X'^{3/5}` has `T' ≤ K₃^cl X' (L^cl_{1,3} ∫ U^{5/2}/S)^{2/3}`
and `(L^cl_{1,3} ∫ U^{5/2}/S)^{2/3} ≤ Φ`. -/
theorem vertex_ratio_le {T X S Tv Xv : ℝ} (hT : 0 < T) (hX : 0 < X) (hS : 2 / 3 * T ≤ S)
    (hXv : 0 ≤ Xv)
    (hH : Tv + S ≤ ((5 * T / (3 * X)) ^ ((5 : ℝ) / 2) * X) ^ ((2 : ℝ) / 5)
      * Xv ^ ((3 : ℝ) / 5)) :
    Tv ≤ Kcl3 * Xv * (Lcl13 * ((5 * T / (3 * X)) ^ ((5 : ℝ) / 2) * X) / S) ^ ((2 : ℝ) / 3)
      ∧ (Lcl13 * ((5 * T / (3 * X)) ^ ((5 : ℝ) / 2) * X) / S) ^ ((2 : ℝ) / 3)
        ≤ T / (Kcl3 * X) := by
  have hS0 : 0 < S := by linarith
  have hW : 0 < 5 * T / (3 * X) := by positivity
  have hI : 0 < (5 * T / (3 * X)) ^ ((5 : ℝ) / 2) * X :=
    mul_pos (Real.rpow_pos_of_pos hW _) hX
  refine ⟨vertex_le hXv hI hS0 hH, ?_⟩
  have hΦ : 0 ≤ T / (Kcl3 * X) := (div_pos hT (mul_pos Kcl3_pos hX)).le
  have h1 := dual_le hT hX hS
  have h0 : 0 ≤ Lcl13 * ((5 * T / (3 * X)) ^ ((5 : ℝ) / 2) * X) / S :=
    div_nonneg (mul_nonneg Lcl13_pos.le hI.le) hS0.le
  have h2 : Lcl13 * ((5 * T / (3 * X)) ^ ((5 : ℝ) / 2) * X) / S
      ≤ (T / (Kcl3 * X)) ^ ((3 : ℝ) / 2) := by
    rw [div_le_iff₀ hS0]
    linarith
  calc (Lcl13 * ((5 * T / (3 * X)) ^ ((5 : ℝ) / 2) * X) / S) ^ ((2 : ℝ) / 3)
      ≤ ((T / (Kcl3 * X)) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow h0 h2 (by norm_num)
    _ = T / (Kcl3 * X) := by
      rw [← Real.rpow_mul hΦ, show (3 : ℝ) / 2 * (2 / 3) = 1 by norm_num, Real.rpow_one]

end LiebThirringSum

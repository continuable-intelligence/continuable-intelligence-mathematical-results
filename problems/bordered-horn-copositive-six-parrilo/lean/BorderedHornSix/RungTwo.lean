import BorderedHornSix.Cone

/-!
# `diag(H, 1) ∈ K_6^{(1)}`

The case `b = 0` of the family. With `zᵢ = xᵢ²`, `w = y²` and the rows
`ρᵢ = ∑ⱼ Hᵢⱼ zⱼ` of the Horn matrix, Parrilo's level-one identity for `H`
`(∑ zᵢ) zᵀHz = ∑ zᵢ ρᵢ² + 4 ∑ zᵢ₋₁ zᵢ zᵢ₊₁` and `∑ zᵢ ρᵢ = zᵀHz` give
`4 (∑ zᵢ + w)(zᵀHz + w²) = 3 ∑ zᵢ ρᵢ² + 16 ∑ zᵢ₋₁ zᵢ zᵢ₊₁ + ∑ zᵢ (ρᵢ + 2w)² + 4w³`,
a sum of squares in `(x, y)`.
-/

set_option autoImplicit false

namespace BorderedHornSix

open MvPolynomial Matrix

/-- The row form `ρᵢ = ∑ⱼ Hᵢⱼ xⱼ²` in the six variables. -/
noncomputable def hornRow (i : Fin 5) : MvPolynomial (Fin 6) ℝ :=
  ∑ j : Fin 5, C (horn i j) * X (Fin.castSucc j) ^ 2

theorem borderedHorn_isSymm (b : Fin 5 → ℝ) : (borderedHorn b).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [borderedHorn]

/-- The level-one certificate of `diag(H, 1)`, multiplied by `4`. -/
theorem four_mul_sqNorm_mul_biquadratic_zero :
    4 * (sqNorm 6 ^ 1 * biquadratic (borderedHorn 0)) =
      ∑ i : Fin 5, (X (Fin.castSucc i) * hornRow i) ^ 2 +
      ∑ i : Fin 5, (X (Fin.castSucc i) * hornRow i) ^ 2 +
      ∑ i : Fin 5, (X (Fin.castSucc i) * hornRow i) ^ 2 +
      ∑ i : Fin 5, (4 * X (Fin.castSucc (i - 1)) * X (Fin.castSucc i) *
        X (Fin.castSucc (i + 1))) ^ 2 +
      ∑ i : Fin 5, (X (Fin.castSucc i) * (hornRow i + 2 * X 5 ^ 2)) ^ 2 +
      (2 * X 5 ^ 3) ^ 2 := by
  -- `decide` reads the fixed five-entry tables of `i + 1` and `i - 1` on `Fin 5` (a regression
  -- table of constant size, not a family growing with a parameter).
  have h1 : ∀ i : Fin 5, i + 1 = ![1, 2, 3, 4, 0] i := by decide
  have h2 : ∀ i : Fin 5, i - 1 = ![4, 0, 1, 2, 3] i := by decide
  simp only [h1, h2, sqNorm, biquadratic, hornRow, Fin.sum_univ_five, Fin.sum_univ_six, horn,
    borderedHorn, of_apply, cons_val', cons_val, cons_val_fin_one, cons_val_zero, cons_val_one,
    Pi.zero_apply, map_one, map_neg, map_zero]
  simp only [Fin.isValue, Fin.reduceCastSucc]
  ring

/-- `diag(H, 1) ∈ K_6^{(1)}`. -/
theorem borderedHorn_zero_mem : borderedHorn 0 ∈ parrilo 6 1 := by
  refine ⟨borderedHorn_isSymm 0, ?_⟩
  have h4 : (C (1 / 4 : ℝ) : MvPolynomial (Fin 6) ℝ) * 4 = 1 := by
    rw [← map_ofNat (C : ℝ →+* MvPolynomial (Fin 6) ℝ) 4, ← C_mul]
    norm_num
  rw [← one_mul (sqNorm 6 ^ 1 * _), ← h4, mul_assoc, four_mul_sqNorm_mul_biquadratic_zero]
  exact (isSumSq_C (by norm_num)).mul ((((((IsSumSq.sum_sq _ _).add (IsSumSq.sum_sq _ _)).add
    (IsSumSq.sum_sq _ _)).add (IsSumSq.sum_sq _ _)).add (IsSumSq.sum_sq _ _)).add (isSumSq_sq _))

end BorderedHornSix

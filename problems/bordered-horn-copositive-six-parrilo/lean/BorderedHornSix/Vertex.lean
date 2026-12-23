import BorderedHornSix.RungTwo

/-!
# The bordered Horn matrix of the border `vtx` lies in `K_6^{(1)}`

The border `vtx = (-1, 1, 1, 1, -1)` (entries `-1` at the cycle neighbours `4, 0`) is a copositive
border (`vtx_copositive`). With `zᵢ = xᵢ²`, `w = y²`, `ρᵢ = ∑ⱼ Hᵢⱼ zⱼ` and
`β = vtxᵀ z = ρ₂`:
`(∑ zᵢ + w)(zᵀHz + 2wβ + w²) = ∑ zᵢ (ρᵢ + vtxᵢ w)² + w (β + w)² + 4 ∑ zᵢ₋₁ zᵢ zᵢ₊₁
  + 4 w (z₀ z₁ + z₁ z₃ + z₃ z₄)`.
The Gram matrices were read off a numerical solve; the identity is checked by `ring`.
-/

set_option autoImplicit false

namespace BorderedHornSix

open MvPolynomial Matrix

/-- The border `vtx = (-1, 1, 1, 1, -1)`. -/
def vtx : Fin 5 → ℝ := ![-1, 1, 1, 1, -1]

/-- The level-one certificate of `borderedHorn vtx`. -/
theorem sqNorm_mul_biquadratic_vtx :
    sqNorm 6 ^ 1 * biquadratic (borderedHorn vtx) =
      ∑ i : Fin 5, (X (Fin.castSucc i) * (hornRow i + C (vtx i) * X 5 ^ 2)) ^ 2 +
      (X 5 * (hornRow 2 + X 5 ^ 2)) ^ 2 +
      ∑ i : Fin 5, (2 * X (Fin.castSucc (i - 1)) * X (Fin.castSucc i) *
        X (Fin.castSucc (i + 1))) ^ 2 +
      ((2 * X 5 * X 0 * X 1) ^ 2 + (2 * X 5 * X 1 * X 3) ^ 2 + (2 * X 5 * X 3 * X 4) ^ 2) := by
  -- `decide` reads the fixed five-entry tables of `i + 1` and `i - 1` on `Fin 5` (a regression
  -- table of constant size, not a family growing with a parameter).
  have h1 : ∀ i : Fin 5, i + 1 = ![1, 2, 3, 4, 0] i := by decide
  have h2 : ∀ i : Fin 5, i - 1 = ![4, 0, 1, 2, 3] i := by decide
  simp only [h1, h2, sqNorm, biquadratic, hornRow, Fin.sum_univ_five, Fin.sum_univ_six, horn,
    borderedHorn, vtx, of_apply, cons_val', cons_val, cons_val_fin_one, cons_val_zero,
    cons_val_one, map_one, map_neg]
  simp only [Fin.isValue, Fin.reduceCastSucc]
  ring

/-- VTX: `borderedHorn vtx ∈ K_6^{(1)}`. -/
theorem borderedHorn_vtx_mem : borderedHorn vtx ∈ parrilo 6 1 := by
  refine ⟨borderedHorn_isSymm vtx, ?_⟩
  rw [sqNorm_mul_biquadratic_vtx]
  exact (((IsSumSq.sum_sq _ _).add (isSumSq_sq _)).add (IsSumSq.sum_sq _ _)).add
    (((isSumSq_sq _).add (isSumSq_sq _)).add (isSumSq_sq _))

end BorderedHornSix

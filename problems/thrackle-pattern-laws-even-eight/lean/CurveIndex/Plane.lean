import CurveIndex.Jump

/-!
# From the Euclidean plane `ℝ² = EuclideanSpace ℝ (Fin 2)` to `ℂ`

The consumer (No. 160) draws arcs in `EuclideanSpace ℝ (Fin 2)` and states transversality as
`LinearIndependent ℝ ![v, w]`. This file moves both to the language of `ind_jump`:

* `toC : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ`, `x ↦ x 0 + x 1 · i` (`toC_apply`);
* `linearIndependent_pair_iff_cross_ne_zero`: `LinearIndependent ℝ ![a, b] ↔ cross a b ≠ 0` in `ℂ`;
* `linearIndependent_pair_iff_toC`: the same for `x, y` in the plane, through `toC`;
* `hasDerivAt_toC`: derivatives of plane-valued maps pass through `toC`.
-/

namespace CurveIndex

open Set Complex

noncomputable section

/-- The isometry `ℝ² ≃ ℂ`, `x ↦ x 0 + x 1 · i`. -/
def toC : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

theorem toC_apply (x : EuclideanSpace ℝ (Fin 2)) : toC x = x 0 + x 1 * I :=
  Complex.orthonormalBasisOneI_repr_symm_apply x

/-- Two vectors of `ℂ` are linearly independent over `ℝ` iff their cross product is nonzero. -/
theorem linearIndependent_pair_iff_cross_ne_zero (a b : ℂ) :
    LinearIndependent ℝ ![a, b] ↔ cross a b ≠ 0 := by
  rw [LinearIndependent.pair_iff]
  constructor
  · intro h hc
    unfold cross at hc
    by_cases hb : b = 0
    · exact one_ne_zero (h 0 1 (by simp [hb])).2
    · refine hb (normSq_eq_zero.1 (h (normSq b) (-(a.re * b.re + a.im * b.im)) ?_).1)
      apply Complex.ext
      · simp only [add_re, smul_re, smul_eq_mul, normSq_apply, zero_re]
        linear_combination b.im * hc
      · simp only [add_im, smul_im, smul_eq_mul, normSq_apply, zero_im]
        linear_combination -b.re * hc
  · intro hc s t hst
    have h1 := congrArg re hst
    have h2 := congrArg im hst
    simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul, zero_re, zero_im] at h1 h2
    constructor
    · have : s * cross a b = 0 := by unfold cross; linear_combination b.im * h1 - b.re * h2
      exact (mul_eq_zero.1 this).resolve_right hc
    · have : t * cross a b = 0 := by unfold cross; linear_combination a.re * h2 - a.im * h1
      exact (mul_eq_zero.1 this).resolve_right hc

/-- Transversality in the plane, read in `ℂ`. -/
theorem linearIndependent_pair_iff_toC (x y : EuclideanSpace ℝ (Fin 2)) :
    LinearIndependent ℝ ![x, y] ↔ cross (toC x) (toC y) ≠ 0 := by
  have hker : LinearMap.ker (toC.toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ) = ⊥ :=
    LinearEquiv.ker _
  have hcomp : (toC.toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ) ∘ ![x, y] =
      ![toC x, toC y] := by
    ext i; fin_cases i <;> rfl
  rw [← LinearMap.linearIndependent_iff _ hker, hcomp, linearIndependent_pair_iff_cross_ne_zero]

/-- Derivatives of plane-valued maps, read in `ℂ`. -/
theorem hasDerivAt_toC {f : ℝ → EuclideanSpace ℝ (Fin 2)} {f' : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} (h : HasDerivAt f f' t) : HasDerivAt (fun s => toC (f s)) (toC f') t :=
  toC.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t h

end

end CurveIndex

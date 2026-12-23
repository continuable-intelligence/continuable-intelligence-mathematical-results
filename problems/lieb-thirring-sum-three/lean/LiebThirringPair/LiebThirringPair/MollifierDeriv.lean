import LiebThirringPair.Statement
import LiebThirringPair.MollifierL2

/-!
# Derivative of a mollification of a weakly differentiable function

For `u` locally integrable on `ℝ³` with weak partial derivative `g` in the `i`-th coordinate
(`IsWeakPartialDeriv u g i`) and a normed bump `ρ`, the mollification `ρ ⋆ u` is smooth and
its classical partial derivative is the mollification of the weak one:
`∂ᵢ (ρ ⋆ u) = ρ ⋆ g`. The proof differentiates under the integral
(`HasCompactSupport.hasFDerivAt_convolution_left`) and tests the weak derivative against
`y ↦ ρ (x - y)`.
-/

open MeasureTheory Filter Set Function ContinuousLinearMap
open scoped Topology ENNReal Convolution ContDiff

namespace LiebThirringPair

/-- The mollification of a locally integrable function by a normed bump is smooth. -/
theorem contDiff_mollify {u : E3 → ℂ} (hu : LocallyIntegrable u volume)
    (φ : ContDiffBump (0 : E3)) :
    ContDiff ℝ ∞ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hu

/-- Classical partial derivative of a mollification: `∂ᵢ (ρ ⋆ u) = ρ ⋆ g` when `g` is the
weak partial derivative of `u` in the `i`-th coordinate. -/
theorem fderiv_mollify_apply {u g : E3 → ℂ} {i : Fin 3} (hu : LocallyIntegrable u volume)
    (h : IsWeakPartialDeriv u g i) (φ : ContDiffBump (0 : E3)) (x : E3) :
    fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) x (EuclideanSpace.single i 1) =
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] g) x := by
  set ρ : E3 → ℝ := φ.normed volume with hρ_def
  have hρc : HasCompactSupport ρ := φ.hasCompactSupport_normed
  have hρd : ContDiff ℝ ∞ ρ := φ.contDiff_normed
  have hρ1 : ContDiff ℝ 1 ρ := hρd.of_le (by exact_mod_cast le_top)
  rw [(hρc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hρ1 hu x).fderiv]
  have hex : ConvolutionExistsAt (fderiv ℝ ρ) u x ((lsmul ℝ ℝ).precompL E3) volume :=
    (hρc.fderiv ℝ).convolutionExists_left _ (hρ1.continuous_fderiv one_ne_zero) hu x
  rw [convolution_eq_swap, ContinuousLinearMap.integral_apply hex.integrable_swap,
    convolution_lsmul_swap]
  simp only [precompL_apply, lsmul_apply]
  -- the test function `ψ y = ρ (x - y)`
  set ψ : E3 → ℂ := fun y => ((ρ (x - y) : ℝ) : ℂ) with hψ_def
  have hsub : ∀ y : E3, HasFDerivAt (fun y : E3 => x - y) (-ContinuousLinearMap.id ℝ E3) y :=
    fun y => (hasFDerivAt_id y).const_sub x
  have hψd : ContDiff ℝ ∞ ψ :=
    Complex.ofRealCLM.contDiff.comp (hρd.comp (contDiff_const.sub contDiff_id))
  have hψc : HasCompactSupport ψ := by
    have h1 : HasCompactSupport (fun y : E3 => ρ (x - y)) := by
      simpa [Function.comp_def] using hρc.comp_homeomorph (Homeomorph.subLeft x)
    exact h1.comp_left Complex.ofReal_zero
  have hψ' : ∀ y, fderiv ℝ ψ y (EuclideanSpace.single i 1) =
      -((fderiv ℝ ρ (x - y) (EuclideanSpace.single i 1) : ℝ) : ℂ) := by
    intro y
    have hρy : HasFDerivAt ρ (fderiv ℝ ρ (x - y)) (x - y) :=
      (hρd.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hc : HasFDerivAt ψ (Complex.ofRealCLM.comp ((fderiv ℝ ρ (x - y)).comp
        (-ContinuousLinearMap.id ℝ E3))) y :=
      (Complex.ofRealCLM.hasFDerivAt).comp y (hρy.comp y (hsub y))
    rw [hc.fderiv]
    simp
  have hw := h ψ hψd hψc
  simp only [hψ', mul_neg, integral_neg, neg_inj] at hw
  refine Eq.trans ?_ (hw.trans ?_)
  · congr 1
    ext t
    rw [Complex.real_smul, mul_comm]
  · congr 1
    ext t
    rw [Complex.real_smul, mul_comm]

end LiebThirringPair

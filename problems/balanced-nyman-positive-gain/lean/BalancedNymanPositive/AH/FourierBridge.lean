import Mathlib

/-! Fourier integral and Plancherel on L¹ ∩ L², from an earlier formalization by the authors. -/
namespace ArithmeticHeight.FourierBridge
open MeasureTheory FourierTransform Complex Set Filter SchwartzMap
open scoped ComplexConjugate ENNReal ContDiff

/-- `‖f‖² = ∫ ‖f x‖²` on `L²`. -/
theorem L2_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖(f : α → ℂ) x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  congr 1
  funext x
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- The two Fourier transforms agree as tempered distributions, tested on a Schwartz `G`. -/
theorem integral_fourier_smul_Lp (H : Lp ℂ 2 (volume : Measure ℝ)) (G : 𝓢(ℝ, ℂ)) :
    ∫ x, (𝓕 G) x • (H : ℝ → ℂ) x =
      ∫ x, G x • ((𝓕 H : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x := by
  have e1 := congrArg (fun T : 𝓢'(ℝ, ℂ) => T G) (Lp.fourier_toTemperedDistribution_eq H)
  have l1 : (𝓕 (H : 𝓢'(ℝ, ℂ))) G = ∫ x, (𝓕 G) x • (H : ℝ → ℂ) x := by
    rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  have l2 : ((𝓕 H : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) G =
      ∫ x, G x • ((𝓕 H : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x :=
    Lp.toTemperedDistribution_apply _ _
  rw [← l1, ← l2]
  exact e1

set_option maxHeartbeats 1000000 in
-- The distributional identity expands both Fourier transforms through the Schwartz pairing.
/-- **The Fourier integral of an `L¹ ∩ L²` function is its `L²` Fourier transform.** -/
theorem fourier_ae_eq_toLp {h : ℝ → ℂ} (hi : Integrable h) (h2 : MemLp h 2) :
    (𝓕 h : ℝ → ℂ) =ᵐ[volume]
      ((𝓕 (h2.toLp h) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) := by
  set H : Lp ℂ 2 (volume : Measure ℝ) := h2.toLp h with hH
  have hcont : Continuous (𝓕 h : ℝ → ℂ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hi
  have hloc1 : LocallyIntegrable (𝓕 h : ℝ → ℂ) volume := hcont.locallyIntegrable
  have hloc2 : LocallyIntegrable ((𝓕 H : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) volume :=
    (Lp.memLp _).locallyIntegrable (by norm_num)
  refine ae_eq_of_integral_contDiff_smul_eq hloc1 hloc2 (fun g hg hgc => ?_)
  -- the complex Schwartz test function `G = g`
  have hGc : HasCompactSupport (fun x => (g x : ℂ)) := hgc.comp_left Complex.ofReal_zero
  have hGd : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
  set G : 𝓢(ℝ, ℂ) := hGc.toSchwartzMap hGd with hGdef
  have hGapp : ∀ x, G x = (g x : ℂ) := fun x => rfl
  -- distribution identity
  have e1 := integral_fourier_smul_Lp H G
  have e2 : ∫ x, (𝓕 G) x • (H : ℝ → ℂ) x = ∫ x, (𝓕 (G : ℝ → ℂ)) x • h x := by
    apply integral_congr_ae
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]; rfl
  have e3 : ∫ x, (𝓕 (G : ℝ → ℂ)) x • h x = ∫ x, G x • (𝓕 h) x := by
    have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner (G.integrable (μ := volume)) hi
    simp only [smul_eq_mul, flip_innerₗ] at this
    simp only [smul_eq_mul]
    exact this
  calc ∫ x, g x • (𝓕 h) x = ∫ x, G x • (𝓕 h) x := by
        congr 1
    _ = ∫ x, (𝓕 (G : ℝ → ℂ)) x • h x := e3.symm
    _ = ∫ x, (𝓕 G) x • (H : ℝ → ℂ) x := e2.symm
    _ = ∫ x, G x • ((𝓕 H : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x := e1
    _ = ∫ x, g x • ((𝓕 H : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x := by
        congr 1

/-- **Plancherel for the Fourier integral**: `∫ ‖𝓕 h‖² = ∫ ‖h‖²` for `h ∈ L¹ ∩ L²(ℝ)`. -/
theorem integral_norm_sq_fourier {h : ℝ → ℂ} (hi : Integrable h) (h2 : MemLp h 2) :
    ∫ ξ, ‖𝓕 h ξ‖ ^ 2 = ∫ x, ‖h x‖ ^ 2 := by
  have hae := fourier_ae_eq_toLp hi h2
  set H : Lp ℂ 2 (volume : Measure ℝ) := h2.toLp h
  have e1 : ∫ ξ, ‖𝓕 h ξ‖ ^ 2 = ‖(𝓕 H : Lp ℂ 2 (volume : Measure ℝ))‖ ^ 2 := by
    rw [L2_norm_sq_eq_integral]
    exact integral_congr_ae (hae.fun_comp (fun z => ‖z‖ ^ 2))
  have e2 : ∫ x, ‖h x‖ ^ 2 = ‖H‖ ^ 2 := by
    rw [L2_norm_sq_eq_integral]
    exact integral_congr_ae ((h2.coeFn_toLp).symm.fun_comp (fun z => ‖z‖ ^ 2))
  rw [e1, e2, Lp.norm_fourier_eq]

/-- The Fourier integral of an `L¹ ∩ L²` function is in `L²`. -/
theorem memLp_fourier {h : ℝ → ℂ} (hi : Integrable h) (h2 : MemLp h 2) :
    MemLp (𝓕 h : ℝ → ℂ) 2 :=
  (Lp.memLp _).ae_eq (fourier_ae_eq_toLp hi h2).symm


end ArithmeticHeight.FourierBridge

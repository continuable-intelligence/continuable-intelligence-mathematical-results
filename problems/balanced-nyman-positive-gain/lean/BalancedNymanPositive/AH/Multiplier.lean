import BalancedNymanPositive.AH.PacketLocalization

/-! Physical L² version of packet localization, with the multiplier defined
by conjugating multiplication by the L² Fourier transform. -/
namespace ArithmeticHeight.PacketLocalization
open MeasureTheory Set Filter Complex FourierTransform Topology
noncomputable section

abbrev LogSpace := Lp ℂ 2 (volume : Measure ℝ)

theorem wave_integrable (ν T : ℝ) (hT : 0 < T) (q : ℝ → ℂ) (hi : Integrable q) :
    Integrable (wave ν T q) := by
  have h := hi.comp_div hT.ne'
  have hm : Continuous (fun y : ℝ => Complex.exp (((2 * Real.pi * y * ν : ℝ):ℂ) * Complex.I)) := by
    fun_prop
  refine h.norm.mono' (hm.aestronglyMeasurable.mul h.1) (ae_of_all _ (fun y => ?_))
  simp only [wave, norm_mul, norm_exp_ofReal_mul_I, one_mul]; rfl

theorem wave_memLp (ν T : ℝ) (hT : 0 < T) (q : ℝ → ℂ) (hi : Integrable q) (h₂ : MemLp q 2) :
    MemLp (wave ν T q) 2 := by
  apply (memLp_two_iff_integrable_sq_norm (wave_integrable ν T hT q hi).1).mpr
  have h := ((memLp_two_iff_integrable_sq_norm h₂.1).mp h₂).comp_div hT.ne'
  simpa only [wave, norm_mul, norm_exp_ofReal_mul_I, one_mul] using h

private theorem prod_memLp (a : ℝ → ℂ) (ha : Measurable a) (C : ℝ) (hC : ∀ x, ‖a x‖ ≤ C)
    (g : LogSpace) : MemLp (fun ξ => a ξ * g ξ) 2 := by
  refine ((Lp.memLp g).norm.const_mul C).mono' (ha.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable g)) ?_
  apply ae_of_all; intro ξ; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _)

def multiplier (a : ℝ → ℂ) (ha : Measurable a) (C : ℝ) (hC : ∀ x, ‖a x‖ ≤ C)
    (g : LogSpace) : LogSpace :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm ((prod_memLp a ha C hC (𝓕 g)).toLp _)

private theorem error_energy (a : ℝ → ℂ) (ha : Measurable a) (C : ℝ) (hC : ∀ x, ‖a x‖ ≤ C)
    (b : ℂ) {f : ℝ → ℂ} (hi : Integrable f volume) (h₂ : MemLp f 2 volume) :
    ‖multiplier a ha C hC (h₂.toLp f) - b • (h₂.toLp f)‖^2 =
      ∫ ξ, ‖(a ξ-b) * 𝓕 f ξ‖^2 := by
  let FT := Lp.fourierTransformₗᵢ ℝ ℂ
  let g : LogSpace := h₂.toLp f
  let h : LogSpace := (prod_memLp a ha C hC (𝓕 g)).toLp _
  have fe : (𝓕 f : ℝ → ℂ) =ᵐ[volume] ⇑(FT g) := FourierBridge.fourier_ae_eq_toLp hi h₂
  change ‖FT.symm h - b • g‖ ^ 2 = _
  rw [← FT.norm_map (FT.symm h - b • g), FT.map_sub, FT.apply_symm_apply, FT.map_smul]
  rw [FourierBridge.L2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub h (b • FT g), Lp.coeFn_smul b (FT g),
      (prod_memLp a ha C hC (𝓕 g)).coeFn_toLp, fe] with ξ hsub hsm hprod hF
  change (h - b • FT g) ξ = _ at hsub
  rw [hsub]; change ‖h ξ - (b • FT g) ξ‖ ^ 2 = _
  rw [hsm]; change ‖h ξ - b * FT g ξ‖ ^ 2 = _
  change h ξ = a ξ * FT g ξ at hprod
  rw [hprod, hF, sub_mul]

/-- Physical-space NBS22 in its squared little-o formulation, for every
L¹ ∩ L² profile (hence every compactly supported L² window). -/
theorem physical_packet_localizes (q : ℝ → ℂ) (hi : Integrable q) (h₂ : MemLp q 2)
    (a : ℝ → ℂ) (ha : Measurable a) (ν : ℝ) (hν : ContinuousAt a ν)
    (C : ℝ) (hC : ∀ x, ‖a x‖ ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ hT : 0 < T,
      let g := (wave_memLp ν T hT q hi h₂).toLp (wave ν T q)
      ‖multiplier a ha C hC g - a ν • g‖^2 < ε * T := by
  have h := (fourier_multiplier_localizes q hi h₂ a ha ν hν C hC).eventually (Iio_mem_nhds hε)
  filter_upwards [h] with T hlim hT
  exact (error_energy a ha C hC (a ν) (wave_integrable ν T hT q hi)
    (wave_memLp ν T hT q hi h₂)).trans_lt ((div_lt_iff₀ hT).mp hlim)

end
end ArithmeticHeight.PacketLocalization

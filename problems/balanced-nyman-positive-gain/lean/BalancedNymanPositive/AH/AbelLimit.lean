import BalancedNymanPositive.AH.AbelPacket

/-! The simple-pole Abel construction in the actual logarithmic Hilbert space. -/
namespace ArithmeticHeight.AbelPacket
open MeasureTheory Complex Set Filter FourierTransform Topology CriticalSymbols
open PacketLocalization (LogSpace)
noncomputable section

theorem initial_meas (ν δ : ℝ) : Measurable (initial ν δ) := by
  unfold initial
  apply Measurable.indicator _ measurableSet_Ioi
  fun_prop

theorem initial_memLp (ν δ : ℝ) (hδ : 0 < δ) : MemLp (initial ν δ) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (initial_meas ν δ).aestronglyMeasurable).mpr
  have h : Integrable ((Ioi (0:ℝ)).indicator (fun y : ℝ => Real.exp ((-2*δ)*y))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_mul_Ioi (by linarith) 0)
  apply h.congr; apply ae_of_all; intro y
  by_cases hy : y ∈ Ioi (0:ℝ)
  · simp only [initial,indicator_of_mem hy,norm_exp,← Real.exp_nat_mul]
    congr 1; simp [mul_re]; ring
  · simp [initial,hy]

private def centered (ν : ℝ) (x : ℝ) : ℂ := v (ν+x/(2*Real.pi))

private theorem centered_meas (ν : ℝ) : Measurable (centered ν) :=
  v_continuous.measurable.comp (measurable_const.add (measurable_id.div_const _))

private theorem centered_diff (ν : ℝ) : DifferentiableAt ℝ (centered ν) 0 := by
  apply v_differentiable.differentiableAt.comp
  fun_prop

def regularFn (ν δ : ℝ) (ξ : ℝ) : ℂ := BoundaryRemainder.quotient (centered ν) δ (2*Real.pi*(ξ-ν))

theorem regular_memLp (ν δ : ℝ) : MemLp (regularFn ν δ) 2 volume := by
  let b := centered ν
  let q := BoundaryRemainder.quotient b δ
  have hm : Measurable q := (centered_meas ν |>.sub measurable_const).div
    (measurable_const.add (Complex.measurable_ofReal.mul_const _))
  have hq : Integrable (fun x => ‖q x‖ ^ 2) := by
    obtain ⟨B, hB, h⟩ := BoundaryRemainder.common_majorant b (centered_diff ν) 1 (fun x =>
        (v_norm _).le)
    exact hB.mono' (hm.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa using h δ x)
  apply (memLp_two_iff_integrable_sq_norm
    (hm.comp (measurable_const.mul (measurable_id.sub measurable_const))).aestronglyMeasurable).mpr
  exact (hq.comp_mul_left' (R:=2*Real.pi) (by positivity)).comp_sub_right ν

def regular (ν δ : ℝ) : LogSpace := (Lp.fourierTransformₗᵢ ℝ ℂ).symm ((regular_memLp ν δ).toLp _)

def initialL2 (ν δ : ℝ) (hδ : 0 < δ) : LogSpace := (initial_memLp ν δ hδ).toLp _

theorem regular_limit (ν : ℝ) : Tendsto (regular ν) (𝓝 0) (𝓝 (regular ν 0)) := by
  let r := fun δ => (regular_memLp ν δ).toLp _
  change Tendsto (fun δ => (Lp.fourierTransformₗᵢ ℝ ℂ).symm (r δ)) _ _
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous.continuousAt.tendsto.comp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let f := fun δ x => ‖BoundaryRemainder.quotient (centered ν) δ x -
    BoundaryRemainder.quotient (centered ν) 0 x‖^2
  have he (δ : ℝ) : ‖r δ-r 0‖^2 = |(2*Real.pi)⁻¹| * ∫ x, f δ x := by
    rw [FourierBridge.L2_norm_sq_eq_integral]
    calc _ = ∫ ξ : ℝ, f δ (2*Real.pi*(ξ-ν)) := by
           apply integral_congr_ae
           filter_upwards [Lp.coeFn_sub (r δ) (r 0), (regular_memLp ν δ).coeFn_toLp,
             (regular_memLp ν 0).coeFn_toLp] with ξ h a b₀
           change (r δ) ξ = _ at a; change (r 0) ξ = _ at b₀
           rw [h]; change ‖r δ ξ-r 0 ξ‖^2 = _; rw [a,b₀]; rfl
         _ = ∫ ξ : ℝ, f δ (2*Real.pi*ξ) := integral_sub_right_eq_self (fun ξ : ℝ => f δ (2*Real.pi
             *ξ)) ν
         _ = _ := Measure.integral_comp_mul_left _ _
  have hbase := (gamma_remainder_converges ν).const_mul |(2*Real.pi)⁻¹|
  have hsq : Tendsto (fun δ => ‖r δ-r 0‖^2) (𝓝 0) (𝓝 0) := by
    simp only [he]
    simp only [mul_zero] at hbase
    exact hbase
  change Tendsto (fun δ => ‖r δ - r 0‖) _ _
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)

theorem V_initialL2 (ν δ : ℝ) (hδ : 0 < δ) :
    V (initialL2 ν δ hδ) = v ν • initialL2 ν δ hδ + regular ν δ := by
  let FT := Lp.fourierTransformₗᵢ ℝ ℂ
  apply FT.injective
  rw [map_add,map_smul]
  have hF := (FourierBridge.fourier_ae_eq_toLp (initial_integrable ν δ hδ) (initial_memLp ν δ
      hδ)).symm
  change ⇑(FT (initialL2 ν δ hδ)) =ᵐ[volume] _ at hF
  have hr : FT (regular ν δ) = (regular_memLp ν δ).toLp _ := FT.apply_symm_apply _
  rw [hr]
  apply Lp.ext
  filter_upwards [fourier_unitaryMultiplier v v_continuous.measurable v_norm (initialL2 ν δ hδ),
    hF, Lp.coeFn_add (v ν • FT (initialL2 ν δ hδ)) ((regular_memLp ν δ).toLp _),
    Lp.coeFn_smul (v ν) (FT (initialL2 ν δ hδ)), (regular_memLp ν δ).coeFn_toLp] with ξ hv hf ha
        hs hr'
  change FT (V (initialL2 ν δ hδ)) ξ = _ at hv
  rw [hv,ha]
  change v ξ * FT (initialL2 ν δ hδ) ξ = (v ν • FT (initialL2 ν δ hδ)) ξ + ((regular_memLp ν
      δ).toLp _) ξ
  rw [hs,hr']; change v ξ * FT (initialL2 ν δ hδ) ξ = v ν * FT (initialL2 ν δ hδ) ξ + _
  rw [hf]; exact transform_split ν δ hδ ξ

end
end ArithmeticHeight.AbelPacket

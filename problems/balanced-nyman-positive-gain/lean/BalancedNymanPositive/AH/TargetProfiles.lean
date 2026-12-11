import BalancedNymanPositive.AH.TargetFourier
import BalancedNymanPositive.AH.AbelGrid
import BalancedNymanPositive.AH.JetL2

/-! Concrete log-space profiles of χ, χ₁ and η. Here the complex inner product
conjugates the first slot, so the theorem states the χ observation as ⟪Z,χ⟫. -/
namespace ArithmeticHeight.TargetProfiles
open Complex Filter Set MeasureTheory FourierTransform Topology CriticalSymbols TargetFourier
    AbelPacket
open scoped ComplexConjugate ComplexInnerProductSpace
open PacketLocalization (LogSpace)
noncomputable section

/-- Logarithmic transform of χ=1_(0,1). -/
def chi : LogSpace := initialL2 0 (1/2) (by norm_num)

/-- Logarithmic transform of (1+log t)χ, which equals (1−y)χ in logarithmic time. -/
def chiOne : LogSpace := chi - jetL2 1 0 (1/2) (by norm_num)

private def etaFn (y : ℝ) : ℂ := initial 0 (1/2) (-y)

private theorem etaMem : MemLp etaFn 2 volume :=
  (initial_memLp 0 (1/2) (by norm_num)).comp_measurePreserving (Measure.measurePreserving_neg _)

/-- Logarithmic transform of η=t⁻¹1_(1,∞), the reflected half exponential. -/
def eta : LogSpace := etaMem.toLp _

theorem chi_rep : ⇑chi =ᵐ[volume] initial 0 (1/2) := (initial_memLp 0 (1/2)
    (by norm_num)).coeFn_toLp

theorem chiOne_rep : ⇑chiOne =ᵐ[volume] fun y : ℝ ↦ (1-y)*initial 0 (1/2) y := by
  filter_upwards [Lp.coeFn_sub chi (jetL2 1 0 (1/2) (by norm_num)),chi_rep,
    (jet_memLp 1 0 (1/2) (by norm_num)).coeFn_toLp] with y hs h₀ h₁
  change jetL2 1 0 (1/2) (by norm_num) y = _ at h₁
  change (chi - jetL2 1 0 (1/2) (by norm_num)) y = _
  rw [hs]; change chi y-jetL2 1 0 (1/2) (by norm_num) y = _
  rw [h₀,h₁]; simp [jet]; ring

theorem eta_rep : ⇑eta =ᵐ[volume] fun y : ℝ ↦ initial 0 (1/2) (-y) := etaMem.coeFn_toLp

private theorem ft_chi : ⇑(𝓕 chi : LogSpace) =ᵐ[volume] fun ν ↦ (coordinate ν)⁻¹ := by
  have hf := (FourierBridge.fourier_ae_eq_toLp (initial_integrable 0 (1/2)
      (by norm_num)) (initial_memLp 0 (1/2) (by norm_num))).symm
  apply hf.trans; apply ae_of_all; intro ν; rw [fourier_initial 0 (1/2)
      (by norm_num)]; simp [coordinate]

private theorem ft_chiOne : ⇑(𝓕 chiOne : LogSpace) =ᵐ[volume] fun ν ↦ (coordinate
    ν-1)/(coordinate ν)^2 := by
  let FT := Lp.fourierTransformₗᵢ ℝ ℂ
  change ⇑(FT (chi-jetL2 1 0 (1/2) _)) =ᵐ[volume] _
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (FT chi) (FT (jetL2 1 0 (1/2)
      (by norm_num))),ft_chi,jet_fourier_rep 1 0 (1/2) (by norm_num)] with ν h h₀ h₁
  change FT chi ν = _ at h₀
  rw [h]; change FT chi ν-FT (jetL2 1 0 (1/2) _) ν = _
  rw [h₀,h₁]; simp only [Nat.factorial_one,Nat.cast_one,sub_zero]
  norm_num only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at *
  change (coordinate ν)⁻¹-1/coordinate ν^2 = _
  have hs : coordinate ν ≠ 0 := by intro e; have := congrArg Complex.re e; norm_num at this
  field_simp

private theorem ft_eta : ⇑(𝓕 eta : LogSpace) =ᵐ[volume] fun ν ↦ (1-coordinate ν)⁻¹ := by
  have hi : Integrable etaFn := (initial_integrable 0 (1/2) (by norm_num)).comp_neg
  apply (FourierBridge.fourier_ae_eq_toLp hi etaMem).symm.trans
  apply ae_of_all; intro ν
  have h : 𝓕 etaFn ν = 𝓕 (initial 0 (1/2)) (-ν) :=
    Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ) (initial 0 (1/2)) ν
  rw [h,fourier_initial 0 (1/2) (by norm_num)]; norm_num [coordinate]; ring_nf

/-- Wχ₁=χ and Wχ=−η on the actual Hilbert vectors, using the rational Fourier multiplier. -/
theorem hardy_targets : W chiOne = chi ∧ W chi = -eta := by
  let FT := Lp.fourierTransformₗᵢ ℝ ℂ
  constructor
  · apply FT.injective; apply Lp.ext
    filter_upwards [fourier_unitaryMultiplier w w_continuous.measurable w_norm chiOne,ft_chiOne,
        ft_chi] with ν h h₁ h₀
    change FT (W chiOne) ν = _ at h
    change FT chiOne ν = _ at h₁; change FT chi ν = _ at h₀
    rw [h,h₁,h₀,w]
    have hn : coordinate ν ≠ 0 := by intro e; have := congrArg Complex.re e; norm_num at this
    have h1 : coordinate ν - 1 ≠ 0 := by intro e; have := congrArg Complex.re e; norm_num at this
    field_simp
  · apply FT.injective; rw [map_neg]; apply Lp.ext
    filter_upwards [fourier_unitaryMultiplier w w_continuous.measurable w_norm chi,ft_chi,ft_eta,
        Lp.coeFn_neg (FT eta)] with ν h h₀ he hn
    change FT (W chi) ν = _ at h
    change FT chi ν = _ at h₀; change FT eta ν = _ at he
    rw [h,h₀,hn]; change w ν * (coordinate ν)⁻¹ = -FT eta ν
    rw [he,w]
    have hn : coordinate ν ≠ 0 := by intro e; have := congrArg Complex.re e; norm_num at this
    have h1 : coordinate ν - 1 ≠ 0 := by intro e; have := congrArg Complex.re e; norm_num at this
    have h1' : 1-coordinate ν ≠ 0 := by simpa only [sub_ne_zero] using (sub_ne_zero.mp h1).symm
    field_simp; ring

private theorem causal_jet (ν : ℝ) (k : ℕ) :
    Tendsto (fun T ↦ ⟪sharp ν T,jetL2 k 0 (1/2) (by norm_num)⟫) atTop
      (𝓝 ((k.factorial:ℂ)/(coordinate ν)^(k+1))) := by
  have hn : (-(coordinate ν)).re < 0 := by simp
  have hh := intervalIntegral_tendsto_integral_Ioi 0 (pexp_integrable k (-coordinate ν) hn)
    (tendsto_id : Tendsto (fun T : ℝ ↦ T) atTop atTop)
  change Tendsto (fun T : ℝ ↦ ∫ y in 0..T, pexp k (-coordinate ν) y) atTop _ at hh
  have he := laplace_jet k (-coordinate ν) hn
  change (∫ y in Ioi (0:ℝ), pexp k (-coordinate ν) y) = _ at he
  rw [neg_neg] at he
  rw [he] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [pairing_sharp_time ν T hT]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(jet_memLp k 0 (1/2) (by norm_num)).coeFn_toLp] with y hy hys
  change jetL2 k 0 (1/2) (by norm_num) y = _ at hy
  rw [hy]; have hypos : y ∈ Ioi (0:ℝ) := by rw [uIoc_of_le hT.le] at hys; exact hys.1
  simp only [pexp,jet,initial,indicator_of_mem hypos]
  rw [mul_left_comm,←exp_add]
  congr 2; unfold coordinate; push_cast; ring

theorem chi_sharp (ν : ℝ) :
    Tendsto (fun T ↦ ⟪sharp ν T,chi⟫) atTop (𝓝 (coordinate ν)⁻¹) := by
  have he : jetL2 0 0 (1/2) (by norm_num) = chi := by
    apply Lp.ext
    filter_upwards [(jet_memLp 0 0 (1/2) (by norm_num)).coeFn_toLp,chi_rep] with y h₁ h₀
    exact h₁.trans (by simpa [jet] using h₀.symm)
  have h := causal_jet ν 0
  rw [he] at h
  simpa only [Nat.factorial_zero,Nat.cast_one,zero_add,pow_one,one_div] using h

theorem chiOne_sharp (ν : ℝ) :
    Tendsto (fun T ↦ ⟪sharp ν T,chiOne⟫) atTop (𝓝 ((coordinate ν-1)/(coordinate ν)^2)) := by
  have h := (chi_sharp ν).sub (causal_jet ν 1)
  have hn : coordinate ν ≠ 0 := by intro e; have := congrArg Complex.re e; norm_num at this
  have he : (coordinate ν)⁻¹ - (1:ℂ)/(coordinate ν)^2 = (coordinate ν-1)/(coordinate ν)^2 := by
    field_simp
  simpa only [chiOne,inner_sub_right,Nat.factorial_one,Nat.cast_one,he] using h

/-- The two NBS18 target limits for the genuine phase-normalized simple-pole test. -/
theorem constant_targets (ν : ℝ) :
    Tendsto (fun T ↦ ⟪test T ν,chi⟫) atTop (𝓝 (coordinate ν)⁻¹) ∧
    Tendsto (fun T ↦ ⟪test T ν,eta⟫) atTop (𝓝 (1-coordinate ν)⁻¹) := by
  have hc := (limitPacket_target ν chiOne (chiOne_sharp ν)).const_mul (w ν)
  have he := (limitPacket_target ν chi (chi_sharp ν)).const_mul (-w ν)
  obtain ⟨h₀,h₁⟩ := hardy_targets
  have hn : coordinate ν ≠ 0 := by intro e; have := congrArg Complex.re e; norm_num at this
  have h1 : coordinate ν-1 ≠ 0 := by intro e; have := congrArg Complex.re e; norm_num at this
  have h1' : 1-coordinate ν ≠ 0 := by simpa only [sub_ne_zero] using (sub_ne_zero.mp h1).symm
  have hc' : w ν *((coordinate ν-1)/coordinate ν^2) = (coordinate ν)⁻¹ := by unfold w; field_simp
  have he' : (-w ν)*(coordinate ν)⁻¹ = (1-coordinate ν)⁻¹ := by unfold w; field_simp; ring
  rw [hc'] at hc; rw [he'] at he
  constructor
  · apply hc.congr; intro T
    rw [test,inner_smul_left,←h₀,W.inner_map_map]; simp
  · apply he.congr; intro T
    have hη : eta = -(W chi) := by rw [h₁,neg_neg]
    rw [test,inner_smul_left,hη,inner_neg_right,W.inner_map_map]; simp

end
end ArithmeticHeight.TargetProfiles

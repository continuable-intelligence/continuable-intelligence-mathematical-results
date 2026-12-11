import BalancedNymanPositive.AH.GeneratorReflection

/-! The exact support statement for the unitary image of all dilated
arithmetic generators, including every reciprocal integer. -/
namespace ArithmeticHeight.CompactGenerator
open MeasureTheory Complex Filter FourierTransform Set LogCoordinate CriticalSymbols
open scoped Topology
open PacketLocalization (LogSpace)
noncomputable section

private theorem measure_shift (h : ℝ) :
    MeasurePreserving (fun x : ℝ => x+h) volume volume := measurePreserving_add_right _ _

/-- Translation of logarithmic time by log θ equals normalized dilation in
the half-line coordinate (in the convention of §19). -/
def shift (h : ℝ) (g : LogSpace) : LogSpace :=
  Lp.compMeasurePreserving (fun x : ℝ => x+h) (measure_shift h) g

private theorem shiftFn (h : ℝ) (f : ℝ → ℂ) (h₂ : MemLp f 2 volume) :
    ((h₂.comp_measurePreserving (measure_shift h)).toLp (f ∘ (fun x => x+h))) = shift h (h₂.toLp
        f) :=
  Lp.toLp_compMeasurePreserving h₂ (measure_shift h)

private theorem fourier_shift_raw (h : ℝ) (f : ℝ → ℂ) (ν : ℝ) :
    𝓕 (f ∘ fun x : ℝ => x+h) ν = Real.fourierChar (h*ν) • 𝓕 f ν := by
  have he := congrFun (Fourier.fourierIntegral_comp_add_right Real.fourierChar volume f h) ν
  simpa only [Real.fourier_real_eq, Fourier.fourierIntegral_def] using he

theorem fourier_shift (h : ℝ) (f : ℝ → ℂ) (hi : Integrable f) (h₂ : MemLp f 2 volume) :
    ⇑(Lp.fourierTransformₗᵢ ℝ ℂ (shift h (h₂.toLp f))) =ᵐ[volume]
      fun ν => Real.fourierChar (h*ν) • 𝓕 f ν := by
  rw [← shiftFn]
  apply (FourierBridge.fourier_ae_eq_toLp (hi.comp_add_right _) (h₂.comp_measurePreserving
      (measure_shift h))).symm.trans
  exact .of_forall (fourier_shift_raw h f)

private theorem reflected_FT (ν : ℝ) : 𝓕 reflectedFn ν = 𝓕 (lg rawA) (-ν) :=
  Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ) (lg rawA) ν

private theorem point_reflection (ν : ℝ) : v ν * 𝓕 (lg rawA) ν = 𝓕 reflectedFn ν := by
  rw [reflected_FT,fourier_lg,fourier_lg]
  have e (x : ℝ) : mellin rawA (coordinate x) =
      (coordinate x - 1) * riemannZeta (coordinate x) / coordinate x ^ 2 :=
    (mellin_generator (by norm_num) (by norm_num)).2
  rw [e,e,reflection_symbol]
  have hn : coordinate (-ν) = 1-coordinate ν := by apply Complex.ext <;> norm_num [coordinate]
  rw [hn]

theorem V_shift_logA (h : ℝ) : V (shift h logA) = shift h reflectedA := by
  let FT := Lp.fourierTransformₗᵢ ℝ ℂ
  apply FT.injective; apply Lp.ext
  have hi : Integrable (lg rawA) := integrable_lg_of_mellinConvergent
    (mellin_generator (s := 1/2) (by norm_num) (by norm_num)).1
  have hi' : Integrable reflectedFn := hi.comp_neg
  filter_upwards [fourier_unitaryMultiplier v v_continuous.measurable v_norm (shift h logA),
    fourier_shift h (lg rawA) hi (memLp_lg rawA_memLp),
    fourier_shift h reflectedFn hi' reflected_mem] with ν hv ha hj
  change FT (V (shift h logA)) ν = v ν * FT (shift h logA) ν at hv
  change FT (shift h logA) ν = _ at ha
  change FT (shift h reflectedA) ν = _ at hj
  rw [hv,ha,hj,← point_reflection]
  simp only [Circle.smul_def,smul_eq_mul]
  ring

/-- Taking h = log θ, V of the normalized θ-dilation vanishes for
logarithmic time y > −log θ, precisely the physical region 0 < t < θ. -/
theorem V_dilated_support (θ : ℝ) :
    ∀ᵐ y ∂volume, -Real.log θ < y → (V (shift (Real.log θ) logA)) y = 0 := by
  rw [V_shift_logA]
  have hi := (measure_shift (Real.log θ)).quasiMeasurePreserving.ae reflected_A_support
  filter_upwards [Lp.coeFn_compMeasurePreserving reflectedA (measure_shift (Real.log θ)),
      hi] with y hy hu
  change shift (Real.log θ) reflectedA y = _ at hy
  intro ht
  rw [hy]; exact hu (by linarith)

end
end ArithmeticHeight.CompactGenerator

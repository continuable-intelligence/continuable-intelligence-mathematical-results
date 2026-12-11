import BalancedNymanPositive.AH.FourierBridge
import BalancedNymanPositive.AH.CriticalSymbols

/-! The logarithmic isometry and Mellin/Fourier coordinate, from an earlier formalization by the
authors. -/
namespace ArithmeticHeight.LogCoordinate
open MeasureTheory FourierTransform Complex Set Filter SchwartzMap
open scoped ComplexConjugate ENNReal ContDiff

/-- The unitary `L : L²((0,∞), dt) → L²(ℝ)`, `(L f)(u) = e^{-u/2} f(e^{-u})`. -/
noncomputable def lg (f : ℝ → ℂ) (u : ℝ) : ℂ := Real.exp (-(1 / 2 : ℝ) * u) • f (Real.exp (-u))

theorem hasDerivWithinAt_expNeg (u : ℝ) :
    HasDerivWithinAt (fun u => Real.exp (-u)) (-Real.exp (-u)) univ u := by
  have := ((hasDerivAt_neg u).exp).hasDerivWithinAt (s := univ)
  simpa using this

theorem image_expNeg : (fun u : ℝ => Real.exp (-u)) '' univ = Ioi 0 := by
  ext t
  simp only [mem_image, mem_univ, true_and, mem_Ioi]
  constructor
  · rintro ⟨u, rfl⟩; exact Real.exp_pos _
  · intro ht; exact ⟨-Real.log t, by rw [neg_neg, Real.exp_log ht]⟩

theorem injOn_expNeg : InjOn (fun u : ℝ => Real.exp (-u)) univ := fun a _ b _ h => by
  simpa using h

theorem lintegral_Ioi_eq (F : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi 0, F t = ∫⁻ u, ENNReal.ofReal (Real.exp (-u)) * F (Real.exp (-u)) := by
  rw [← image_expNeg, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun u _ => hasDerivWithinAt_expNeg u) injOn_expNeg, Measure.restrict_univ]
  simp only [abs_neg, abs_of_pos (Real.exp_pos _)]

theorem integral_Ioi_eq (F : ℝ → ℂ) :
    ∫ t in Ioi 0, F t = ∫ u, Real.exp (-u) • F (Real.exp (-u)) := by
  rw [← image_expNeg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ => hasDerivWithinAt_expNeg u) injOn_expNeg, Measure.restrict_univ]
  simp only [abs_neg, abs_of_pos (Real.exp_pos _)]

theorem quasiMeasurePreserving_expNeg :
    Measure.QuasiMeasurePreserving (fun u : ℝ => Real.exp (-u)) volume
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hm : Measurable fun u : ℝ => Real.exp (-u) := Real.measurable_exp.comp measurable_neg
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply hm hs]
  have h1 := lintegral_Ioi_eq (s.indicator fun t => ENNReal.ofReal t⁻¹)
  rw [lintegral_indicator hs, Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure] at h1
  have h2 : (fun u => ENNReal.ofReal (Real.exp (-u)) *
      s.indicator (fun t => ENNReal.ofReal t⁻¹) (Real.exp (-u))) =
      ((fun u : ℝ => Real.exp (-u)) ⁻¹' s).indicator 1 := by
    funext u
    by_cases hu : Real.exp (-u) ∈ s
    · rw [indicator_of_mem hu, indicator_of_mem (show u ∈ (fun u : ℝ => Real.exp (-u)) ⁻¹' s from
        hu),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_inv_cancel₀ (Real.exp_pos _).ne']
      simp
    · rw [indicator_of_notMem hu,
        indicator_of_notMem (show u ∉ (fun u : ℝ => Real.exp (-u)) ⁻¹' s from hu), mul_zero]
  rw [h2, lintegral_indicator_one (hm hs)] at h1
  exact h1.symm

theorem norm_lg_sq (f : ℝ → ℂ) (u : ℝ) :
    ‖lg f u‖ ^ 2 = Real.exp (-u) * ‖f (Real.exp (-u))‖ ^ 2 := by
  rw [lg, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem memLp_lg {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ)))) :
    MemLp (lg g) 2 volume := by
  have hmeas : AEStronglyMeasurable (lg g) volume := by
    have h1 : AEStronglyMeasurable (fun u => g (Real.exp (-u))) volume :=
      hg.1.comp_quasiMeasurePreserving quasiMeasurePreserving_expNeg
    exact ((by fun_prop : Continuous fun u : ℝ => Real.exp (-(1 / 2 : ℝ) *
        u)).aestronglyMeasurable).smul h1
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hint : IntegrableOn (fun t => ‖g t‖ ^ 2) (Ioi 0) :=
    (memLp_two_iff_integrable_sq_norm hg.1).1 hg
  rw [← image_expNeg, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun u _ => hasDerivWithinAt_expNeg u) injOn_expNeg, integrableOn_univ] at hint
  refine hint.congr (Eventually.of_forall fun u => ?_)
  simp only [abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul]
  rw [norm_lg_sq]


/-- `MellinConvergent f (1/2)` makes `L f` integrable on `ℝ`. -/
theorem integrable_lg_of_mellinConvergent {f : ℝ → ℂ} (hf : MellinConvergent f (1 / 2)) :
    Integrable (lg f) := by
  have h : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((1 / 2 : ℂ) - 1) • f t) (Ioi 0) := hf
  rw [← image_expNeg, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun u _ => hasDerivWithinAt_expNeg u) injOn_expNeg, integrableOn_univ] at h
  refine h.congr (Eventually.of_forall fun u => ?_)
  simp only [abs_neg, abs_of_pos (Real.exp_pos _), lg, Complex.real_smul, smul_eq_mul]
  have e : ((Real.exp (-u) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1) =
      ((Real.exp (-u * ((1 / 2 : ℝ) - 1)) : ℝ) : ℂ) := by
    rw [Real.exp_mul, Complex.ofReal_cpow (Real.exp_pos _).le]
    push_cast
    ring_nf
  rw [e, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring



/-! End of the copies. -/

/-- `∫_ℝ |L f|² = ∫_0^∞ |f|²` (change of variables `t = e^{-u}`). -/
theorem integral_norm_sq_lg (f : ℝ → ℂ) :
    ∫ u, ‖lg f u‖ ^ 2 = ∫ t in Ioi 0, ‖f t‖ ^ 2 := by
  rw [← image_expNeg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ => hasDerivWithinAt_expNeg u) injOn_expNeg, Measure.restrict_univ]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul]
  rw [norm_lg_sq]


/-- Agreement of the pointwise Mellin transform with the ordinary Fourier
transform in normalized cyclic frequency. No integral convergence hypothesis
is needed for this extensional identity between Bochner integrals. -/
theorem fourier_lg (f : ℝ → ℂ) (ν : ℝ) :
    𝓕 (lg f) ν = mellin f (CriticalSymbols.coordinate ν) := by
  rw [mellin_eq_fourier]
  have him : (CriticalSymbols.coordinate ν).im = 2*Real.pi*ν := by simp [CriticalSymbols.coordinate]
  rw [CriticalSymbols.coordinate_re,him,mul_div_cancel_left₀ _ (by positivity : 2*Real.pi ≠ 0)]
  rfl

noncomputable def logarithmic {f : ℝ → ℂ} (h : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) :
    PacketLocalization.LogSpace := (memLp_lg h).toLp (lg f)

theorem fourier_logarithmic {f : ℝ → ℂ} (h : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hconv : MellinConvergent f (1 / 2)) :
    ⇑(Lp.fourierTransformₗᵢ ℝ ℂ (logarithmic h)) =ᵐ[volume] fun ν => mellin f
        (CriticalSymbols.coordinate ν) := by
  apply (FourierBridge.fourier_ae_eq_toLp (integrable_lg_of_mellinConvergent hconv) (memLp_lg
      h)).symm.trans
  exact .of_forall (fourier_lg f)

end ArithmeticHeight.LogCoordinate

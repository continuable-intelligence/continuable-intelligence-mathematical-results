import BalancedNymanPositive.AH.DilatedSupport
import BalancedNymanPositive.AH.BoundaryRemainder

/-! The transformed Abel packet and the regular part of V at the first pole. -/
namespace ArithmeticHeight.AbelPacket
open MeasureTheory Complex Set Filter FourierTransform Topology CriticalSymbols
open scoped ComplexConjugate
noncomputable section

/-- For δ>0 this is the square-integrable one-sided exponential at carrier ν. -/
def initial (ν δ : ℝ) (y : ℝ) : ℂ :=
  (Ioi (0:ℝ)).indicator (fun y : ℝ => exp ((-(δ:ℂ) + ↑(2*Real.pi*ν)*I) * ↑y)) y

theorem initial_integrable (ν δ : ℝ) (hδ : 0 < δ) : Integrable (initial ν δ) := by
  apply (integrable_indicator_iff measurableSet_Ioi).mpr
  apply integrableOn_exp_mul_complex_Ioi
  simpa

theorem fourier_initial (ν δ : ℝ) (hδ : 0 < δ) (ξ : ℝ) :
    𝓕 (initial ν δ) ξ = ((δ:ℂ) + ↑(2*Real.pi*(ξ-ν))*I)⁻¹ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let z : ℂ := -((δ:ℂ) + ↑(2*Real.pi*(ξ-ν))*I)
  have he : (fun y : ℝ => exp (↑(-2*Real.pi*y*ξ)*I) • initial ν δ y) =
      (Ioi (0:ℝ)).indicator (fun y : ℝ => exp (z * y)) := by
    funext y
    by_cases hy : y ∈ Ioi (0:ℝ)
    · simp only [initial,indicator_of_mem hy,smul_eq_mul,← exp_add]
      congr 1
      dsimp [z]; push_cast; ring
    · simp [initial,hy]
  rw [he, integral_indicator measurableSet_Ioi, integral_exp_mul_complex_Ioi]
  · simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    dsimp only [z]; rw [div_neg, neg_div, neg_neg, one_div]
  · simpa [z]

theorem v_differentiable : Differentiable ℝ v := by
  have hc : Differentiable ℝ coordinate := by unfold coordinate; fun_prop
  have hr : Differentiable ℝ (fun x => 1-coordinate x) := by apply Differentiable.sub _ hc; fun_prop
  have hn (x : ℝ) : 1-coordinate x ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hgn (x : ℝ) : Gammaℝ (coordinate x) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp)
  have hgr (x : ℝ) : Gammaℝ (1-coordinate x) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; norm_num)
  have d : Differentiable ℝ (fun s => (Gammaℝ s)⁻¹) := differentiable_Gammaℝ_inv.restrictScalars ℝ
  have hd : Differentiable ℝ (fun x => Gammaℝ (coordinate x)) := by
    have hi : Differentiable ℝ (fun x => ((Gammaℝ (coordinate x))⁻¹)⁻¹) :=
      (d.comp hc).inv (fun x => inv_ne_zero (hgn x))
    simpa only [inv_inv] using hi
  have hd' : Differentiable ℝ (fun x => Gammaℝ (1-coordinate x)) := by
    have hi : Differentiable ℝ (fun x => ((Gammaℝ (1-coordinate x))⁻¹)⁻¹) :=
      (d.comp hr).inv (fun x => inv_ne_zero (hgr x))
    simpa only [inv_inv] using hi
  exact ((hc.div hr hn).pow 3).mul (hd.div hd' hgr)

/-- The actual Γ-symbol divided difference converges in squared L² energy;
the coordinate x = 2π(ξ−ν) centers the pole at zero. -/
theorem gamma_remainder_converges (ν : ℝ) :
    let b := fun x : ℝ => v (ν + x/(2*Real.pi))
    Tendsto (fun δ : ℝ => ∫ x : ℝ,
      ‖BoundaryRemainder.quotient b δ x - BoundaryRemainder.quotient b 0 x‖^2)
      (𝓝 0) (𝓝 0) := by
  dsimp only
  apply BoundaryRemainder.squared_error_tends_to_zero _ _ _ 1 (fun x => (v_norm _).le)
  · exact v_continuous.measurable.comp (measurable_const.add (measurable_id.div_const _))
  · apply v_differentiable.differentiableAt.comp
    fun_prop

theorem transform_split (ν δ : ℝ) (hδ : 0 < δ) (ξ : ℝ) :
    v ξ * 𝓕 (initial ν δ) ξ =
      v ν * 𝓕 (initial ν δ) ξ + BoundaryRemainder.quotient
        (fun x => v (ν+x/(2*Real.pi))) δ (2*Real.pi*(ξ-ν)) := by
  have hpi : 2*Real.pi ≠ 0 := by positivity
  have he : ν+(2*Real.pi*(ξ-ν))/(2*Real.pi)=ξ := by field_simp; ring
  rw [fourier_initial ν δ hδ, BoundaryRemainder.quotient, he]
  simp only [zero_div,add_zero]
  ring

end
end ArithmeticHeight.AbelPacket

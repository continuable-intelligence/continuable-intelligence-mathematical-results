import BalancedNymanPositive.AH.CompactGenerator

/-! Mellin transform of the compact generator from NBS10 by Fubini. -/
namespace ArithmeticHeight.CompactGenerator
open MeasureTheory Set Filter Complex
open scoped Topology
noncomputable section
private abbrev μ := Cutoff.μ

private def ker (s : ℂ) (t u : ℝ) : ℂ :=
  if t ≤ u then (t:ℂ) ^ (s-1) * ((Cutoff.fr u : ℂ) / (u:ℂ)) else 0

private theorem ker_measurable (s : ℂ) : Measurable (Function.uncurry (ker s)) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    (((Complex.measurable_ofReal.comp measurable_fst).pow_const _).mul
      ((Complex.measurable_ofReal.comp (Cutoff.measurable_fr.comp measurable_snd)).div
        (Complex.measurable_ofReal.comp measurable_snd))) measurable_const

private theorem ker_in_t (s : ℂ) (u t : ℝ) : ker s t u =
    (Iic u).indicator (fun t : ℝ => (t:ℂ)^(s-1) * ((Cutoff.fr u:ℂ)/(u:ℂ))) t := rfl

private theorem Iic_restrict (u : ℝ) : μ.restrict (Iic u) = volume.restrict (Ioc 0 u) := by
  change (volume.restrict (Ioi (0:ℝ))).restrict (Iic u) = _
  rw [Measure.restrict_restrict measurableSet_Iic]
  congr 1
  ext; simp [and_comm]

private theorem moment (s : ℂ) (hs : 0 < s.re) {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioc 0 u, (t:ℂ) ^ (s-1) = (u:ℂ)^s / s := by
  have hs' : s ≠ 0 := by rintro rfl; simp at hs
  rw [← intervalIntegral.integral_of_le hu.le, integral_cpow (Or.inl (by simp; linarith)),
    sub_add_cancel, ofReal_zero, zero_cpow hs', sub_zero]

private theorem row_integral (s : ℂ) (hs : 0 < s.re) {u : ℝ} (hu : 0 < u) :
    ∫ t, ker s t u ∂μ = s⁻¹ * ((u:ℂ)^(s-1) * (Cutoff.fr u:ℂ)) := by
  simp_rw [ker_in_t]
  rw [integral_indicator measurableSet_Iic]
  change (∫ t, _ ∂μ.restrict (Iic u)) = _
  rw [Iic_restrict, integral_mul_const, moment s hs hu, Complex.cpow_sub _ _ (ofReal_ne_zero.mpr
      hu.ne'), cpow_one]
  ring

private theorem row_integrable (s : ℂ) (hs : 0 < s.re) {u : ℝ} (hu : 0 < u) :
    Integrable (fun t => ker s t u) μ := by
  simp_rw [ker_in_t]
  rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn, Iic_restrict]
  have hp : IntegrableOn (fun t:ℝ => (t:ℂ)^(s-1)) (Ioc 0 u) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).mp
      (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith))
  exact hp.mul_const _

private theorem norm_row (s : ℂ) (hs : 0 < s.re) {u : ℝ} (hu : 0 < u) :
    ∫ t, ‖ker s t u‖ ∂μ = s.re⁻¹ * ‖(u:ℂ)^(s-1) * (Cutoff.fr u:ℂ)‖ := by
  simp_rw [ker_in_t]
  have he : (fun t => ‖(Iic u).indicator (fun t : ℝ => (t:ℂ)^(s-1) * ((Cutoff.fr u:ℂ)/(u:ℂ))) t‖) =
      (Iic u).indicator (fun t : ℝ => ‖(t:ℂ)^(s-1)‖ * (‖(Cutoff.fr u:ℂ)‖ / u)) := by
    funext t; by_cases ht : t ∈ Iic u <;> simp [ht,Real.norm_eq_abs,abs_of_pos hu]
  rw [he, integral_indicator measurableSet_Iic]
  change (∫ t, _ ∂μ.restrict (Iic u)) = _
  rw [Iic_restrict, integral_mul_const]
  have hc : EqOn (fun t : ℝ => ‖(t:ℂ)^(s-1)‖) (fun t : ℝ => t ^ (s.re-1)) (Ioc 0 u) := by
    intro t ht; simp [Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
  rw [setIntegral_congr_fun measurableSet_Ioc hc, ← intervalIntegral.integral_of_le hu.le,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hs.ne', sub_zero, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hu, sub_re, one_re, Real.rpow_sub hu, Real.rpow_one]
  ring

private theorem ker_integrable (s : ℂ) (hs : 0 < s.re) (h₁ : s.re < 1) :
    Integrable (Function.uncurry (ker s)) (μ.prod μ) := by
  rw [integrable_prod_iff' (ker_measurable s).aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with u hu
    exact row_integrable s hs hu
  · have h := (Cutoff.mellinConvergent_fr hs h₁).norm.const_mul s.re⁻¹
    refine h.congr ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with u hu
    exact (norm_row s hs hu).symm

private theorem col_integral (s : ℂ) {t : ℝ} (ht : 0 < t) :
    ∫ u, ker s t u ∂μ =
      (t:ℂ)^(s-1) * ((∫ u in Ioi t, Cutoff.fr u / u : ℝ):ℂ) := by
  have he : ker s t = (Ici t).indicator (fun u : ℝ => (t:ℂ)^(s-1) * ((Cutoff.fr u:ℂ) / (u:ℂ)))
      := rfl
  rw [he, integral_indicator measurableSet_Ici]
  change (∫ u, _ ∂μ.restrict (Ici t)) = _
  have hr : μ.restrict (Ici t) = volume.restrict (Ioi t) := by
    change (volume.restrict (Ioi (0:ℝ))).restrict (Ici t) = _
    have hsub : Ici t ⊆ Ioi (0:ℝ) := fun u hu => ht.trans_le hu
    rw [Measure.restrict_restrict_of_subset hsub]
    exact Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
  rw [hr, integral_const_mul, ← integral_complex_ofReal]
  simp only [Complex.ofReal_div]

/-- The co-Hardy component of the compact generator has the exact Mellin
multiplier 1/s. This is proved directly by an absolutely integrable
two-variable kernel. -/
theorem hardy_tail_mellin {s : ℂ} (hs : 0 < s.re) (h₁ : s.re < 1) :
    HasMellin (fun t : ℝ => ((∫ u in Ioi t, Cutoff.fr u / u : ℝ):ℂ)) s
      (s⁻¹ * (-(riemannZeta s / s))) := by
  have hi := ker_integrable s hs h₁
  have hcol : (fun t => ∫ u, ker s t u ∂μ) =ᵐ[μ]
      fun t : ℝ => (t:ℂ)^(s-1) * ((∫ u in Ioi t, Cutoff.fr u / u : ℝ):ℂ) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    exact col_integral s ht
  refine ⟨hi.integral_prod_left.congr hcol, ?_⟩
  change (∫ t, (t:ℂ)^(s-1) * _ ∂μ) = _
  rw [← integral_congr_ae hcol, integral_integral_swap hi]
  have hrow : (fun u => ∫ t, ker s t u ∂μ) =ᵐ[μ] fun u : ℝ => s⁻¹ * ((u:ℂ)^(s-1) * (Cutoff.fr
      u:ℂ)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with u hu
    exact row_integral s hs hu
  rw [integral_congr_ae hrow, integral_const_mul]
  exact congrArg (s⁻¹ * ·) (Cutoff.mellin_fr hs h₁)

theorem mellin_generator {s : ℂ} (hs : 0 < s.re) (h₁ : s.re < 1) :
    HasMellin (fun t => (generator t:ℂ)) s ((s-1) * riemannZeta s / s^2) := by
  have hh := hardy_tail_mellin hs h₁
  have h := hasMellin_sub hh.1 (Cutoff.mellinConvergent_fr hs h₁)
  have e : (fun t => (generator t:ℂ)) = (fun t : ℝ => ((∫ u in Ioi t, Cutoff.fr u / u : ℝ):ℂ) -
      (Cutoff.fr t:ℂ)) :=
    funext fun _ => Complex.ofReal_sub _ _
  rw [e]
  refine ⟨h.1, ?_⟩
  rw [h.2, hh.2, Cutoff.mellin_fr hs h₁]
  have hne : s ≠ 0 := by rintro rfl; simp at hs
  field_simp
  ring

end
end ArithmeticHeight.CompactGenerator

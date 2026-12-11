import BalancedNymanPositive.AH.Mellin

/-! The reciprocal-integer Mellin transform carries each zeta multiplicity
exactly. This statement concerns ordinary Mellin jets, before truncation. -/

namespace ArithmeticHeight.Cutoff
open Complex Filter MeasureTheory Set Topology

private theorem local_factor (n : ℕ) {ρ : ℂ} (h₀ : 0 < ρ.re) (h₁ : ρ.re < 1) :
    mellin (fun t => (generatorFn n t : ℂ)) =ᶠ[𝓝 ρ]
      (fun z : ℂ => -(Complex.exp (Complex.log ((n:ℂ) + 1) * (-z))) / z) * riemannZeta := by
  have hb : ((n:ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : ((n:ℝ) + 1) ≠ 0)
  filter_upwards [Complex.continuous_re.continuousAt.eventually (Ioo_mem_nhds h₀ h₁)] with z hz
  rw [mellin_generator n hz.1 hz.2, Complex.cpow_def_of_ne_zero hb, Pi.mul_apply]
  ring

theorem analyticOrderAt_mellin_generator (n : ℕ) {ρ : ℂ} (h₀ : 0 < ρ.re) (h₁ : ρ.re < 1) :
    analyticOrderAt (mellin (fun t => (generatorFn n t : ℂ))) ρ = analyticOrderAt riemannZeta ρ
        := by
  have hρ : ρ ≠ 0 := by rintro rfl; norm_num at h₀
  have hρ' : ρ ≠ 1 := by rintro rfl; norm_num at h₁
  let u := fun z : ℂ => -(Complex.exp (Complex.log ((n : ℂ) + 1) * -z)) / z
  have hu : AnalyticAt ℂ u ρ := by unfold u; fun_prop (disch := exact hρ)
  have hnon : u ρ ≠ 0 := div_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) hρ
  rw [analyticOrderAt_congr (local_factor n h₀ h₁), analyticOrderAt_mul hu
      (analyticOn_riemannZeta ρ hρ'),
    hu.analyticOrderAt_eq_zero.mpr hnon, zero_add]

theorem generator_jets (n : ℕ) {ρ : ℂ} (h₀ : 0 < ρ.re) (h₁ : ρ.re < 1)
    {k m : ℕ} (hm : (m : ℕ∞) ≤ analyticOrderAt riemannZeta ρ) (hk : k < m) :
    iteratedDeriv k (mellin (fun t => (generatorFn n t : ℂ))) ρ = 0 := by
  have hρ : ρ ≠ 0 := by rintro rfl; norm_num at h₀
  have hρ' : ρ ≠ 1 := by rintro rfl; norm_num at h₁
  have hA : AnalyticAt ℂ (mellin (fun t => (generatorFn n t : ℂ))) ρ := by
    rw [analyticAt_congr (local_factor n h₀ h₁)]
    apply AnalyticAt.mul _ (analyticOn_riemannZeta ρ hρ')
    fun_prop (disch := exact hρ)
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hA).mp _ _ hk
  rwa [analyticOrderAt_mellin_generator n h₀ h₁]

end ArithmeticHeight.Cutoff

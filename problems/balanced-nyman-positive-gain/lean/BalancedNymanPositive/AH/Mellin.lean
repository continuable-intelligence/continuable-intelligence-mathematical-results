import BalancedNymanPositive.AH.Cutoff
import BalancedNymanPositive.AH.ZetaContinuation

/-! The fractional-part Mellin identity on the actual reciprocal grid.
The unscaled transform proof is adapted from an earlier formalization by the authors. -/

namespace ArithmeticHeight.Cutoff
open MeasureTheory Set Filter Topology Asymptotics
open ArithmeticHeight.ZetaContinuation (fracInt fracCut)
open ArithmeticHeight.Jensen (zeta1_eq zeta1_eq_of_ne)

/-- `{1/x}`. -/
noncomputable def fr (x : ℝ) : ℝ := Int.fract x⁻¹

lemma fr_nonneg (x : ℝ) : 0 ≤ fr x := Int.fract_nonneg _

lemma fr_le_one (x : ℝ) : fr x ≤ 1 := (Int.fract_lt_one _).le

lemma fr_le_inv {x : ℝ} (hx : 0 < x) : fr x ≤ x⁻¹ := by
  unfold fr
  have h : (0 : ℝ) ≤ ⌊x⁻¹⌋ := by exact_mod_cast Int.floor_nonneg.mpr (inv_pos.mpr hx).le
  have := Int.self_sub_floor x⁻¹
  linarith

lemma measurable_fr : Measurable fr := measurable_fract.comp measurable_inv

/-- A measurable function bounded by `min(1, 1/x)` has a Mellin transform on `0 < Re s < 1`. -/
lemma mellinConvergent_of_le {f : ℝ → ℂ} (hm : Measurable f) (h1 : ∀ x, ‖f x‖ ≤ 1)
    (h2 : ∀ x, 0 < x → ‖f x‖ ≤ x⁻¹) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    MellinConvergent f s := by
  refine mellinConvergent_of_isBigO_rpow (a := 1) (b := 0) ?_ ?_ hs1 ?_ hs0
  · refine ((locallyIntegrable_const (1 : ℂ)).mono hm.aestronglyMeasurable
      (ae_of_all _ fun t => ?_)).locallyIntegrableOn _
    simpa using h1 t
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.rpow_neg_one, one_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx)]
    exact h2 x hx
  · refine IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    simpa using h1 t

lemma mellinConvergent_fr {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    MellinConvergent (fun x => ((fr x : ℝ) : ℂ)) s := by
  have hn : ∀ x, ‖((fr x : ℝ) : ℂ)‖ = fr x := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fr_nonneg x)]
  refine mellinConvergent_of_le (f := fun x => ((fr x : ℝ) : ℂ))
    (Complex.measurable_ofReal.comp measurable_fr) (fun x => ?_)
    (fun x hx => ?_) hs0 hs1
  · rw [hn]; exact fr_le_one x
  · rw [hn]; exact fr_le_inv hx

/-- `∫_0^∞ {1/x} x^{s-1} dx = -ζ(s)/s` on `0 < Re s < 1`. -/
theorem mellin_fr {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    mellin (fun x => ((fr x : ℝ) : ℂ)) s = -(riemannZeta s / s) := by
  have hs : s ≠ 0 := by rintro rfl; simp at hs0
  have hs1' : s ≠ 1 := by rintro rfl; simp at hs1
  have hcut : MellinConvergent fracCut (-s) := by
    refine mellinConvergent_of_isBigO_rpow (a := 0) (b := -s.re - 1) ?_ ?_ ?_ ?_ ?_
    · refine ((locallyIntegrable_const (1 : ℂ)).mono
        ArithmeticHeight.ZetaContinuation.measurable_fracCut.aestronglyMeasurable
        (ae_of_all _ fun t => ?_)).locallyIntegrableOn _
      simpa using ArithmeticHeight.ZetaContinuation.norm_fracCut_le t
    · refine IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
      simpa using ArithmeticHeight.ZetaContinuation.norm_fracCut_le t
    · simpa using hs0
    · refine IsBigO.of_bound 0 ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have : ¬ 1 < t := not_lt.mpr ht.2.le
      simp [fracCut, this]
    · simp
  have hpow := hasMellin_cpow_Ioc (1 : ℂ) (s := -s) (by simp; linarith)
  have hadd := hasMellin_add hpow.1 hcut
  have e1 : mellin (fun x => ((fr x : ℝ) : ℂ)) s =
      mellin (fun t : ℝ => ((Int.fract t : ℝ) : ℂ)) (-s) :=
    mellin_comp_inv (fun t : ℝ => ((Int.fract t : ℝ) : ℂ)) s
  have e2 : mellin (fun t : ℝ => ((Int.fract t : ℝ) : ℂ)) (-s) =
      mellin (fun t => indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) t + fracCut t) (-s)
          := by
    unfold mellin
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht0
    congr 1
    rw [mem_Ioi] at ht0
    by_cases h : 1 < t
    · rw [indicator_of_notMem (fun hh => absurd hh.2 (not_le.mpr h)), zero_add]
      simp [fracCut, h]
    · have hlt : t < 1 := lt_of_le_of_ne (not_lt.mp h) ht1
      rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht0, hlt.le⟩)]
      simp [fracCut, h, Int.fract_eq_self.mpr ⟨ht0.le, hlt⟩]
  rw [e1, e2, hadd.2, hpow.2, ← ArithmeticHeight.ZetaContinuation.fracInt_eq_mellin]
  have hz := zeta1_eq hs0
  rw [zeta1_eq_of_ne hs1'] at hz
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1'
  have h2 : -s + 1 ≠ 0 := by
    intro h; apply h1; linear_combination -h
  have h3 : fracInt s = (s - (s - 1) * riemannZeta s) / (s * (s - 1)) := by
    rw [eq_div_iff (mul_ne_zero hs h1)]
    linear_combination hz
  rw [h3]
  field_simp
  ring


/-- Each classical reciprocal-integer generator has the Mellin transform
`−(n+1)^(−s) ζ(s)/s` throughout the open critical strip. -/
theorem mellin_generator (n : ℕ) {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    mellin (fun t => (generatorFn n t : ℂ)) s =
      ((n : ℂ) + 1) ^ (-s) * (-(riemannZeta s / s)) := by
  have eqf : (fun t => (generatorFn n t : ℂ)) =
      fun t => (fr (((n : ℝ) + 1) * t) : ℂ) := by
    funext t
    simp [generatorFn, fr, scale, div_eq_mul_inv, mul_comm]
  rw [eqf, mellin_comp_mul_left (fun x => (fr x : ℂ)) s (by positivity), mellin_fr h₀ h₁]
  push_cast
  rfl

/-- The cancellation is exact at each zeta zero in the strip. -/
theorem mellin_generator_at_zero (n : ℕ) {ρ : ℂ} (h₀ : 0 < ρ.re) (h₁ : ρ.re < 1)
    (hz : riemannZeta ρ = 0) : mellin (fun t => (generatorFn n t : ℂ)) ρ = 0 := by
  simp [mellin_generator n h₀ h₁, hz]

end ArithmeticHeight.Cutoff

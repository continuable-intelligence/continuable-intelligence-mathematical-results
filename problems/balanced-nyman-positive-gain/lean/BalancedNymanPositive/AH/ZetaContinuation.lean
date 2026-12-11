import Mathlib

/-!
# The zeta function to the right of zero

The first-order Euler-Maclaurin form `(s - 1) ζ(s) = s - s (s - 1) ∫_1^∞ {t} t^{-s-1} dt` on
`Re s > 0`, the reduction of the Riemann hypothesis to `Re s > 1/2`, and the bound of `1/ζ` by the
real zeta sum on `Re s > 1`.
-/

namespace ArithmeticHeight.ZetaContinuation

open Complex Filter Topology Set MeasureTheory Asymptotics

noncomputable def fracInt (s : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))

/-- The first-order Euler-Maclaurin form of zeta. -/
noncomputable def zetaEM (s : ℂ) : ℂ := s / (s - 1) - s * fracInt s

/-- The function whose Mellin transform at `-s` is `fracInt s`. -/
noncomputable def fracCut (t : ℝ) : ℂ := if 1 < t then ((Int.fract t : ℝ) : ℂ) else 0

lemma norm_fract_le (t : ℝ) : ‖((Int.fract t : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
  exact (Int.fract_lt_one t).le

lemma norm_fracCut_le (t : ℝ) : ‖fracCut t‖ ≤ 1 := by
  unfold fracCut
  split_ifs
  · exact norm_fract_le t
  · simp

lemma measurable_fract_complex : Measurable fun t : ℝ => ((Int.fract t : ℝ) : ℂ) :=
  Complex.measurable_ofReal.comp measurable_fract

lemma measurable_fracCut : Measurable fracCut := by
  unfold fracCut
  exact Measurable.ite measurableSet_Ioi measurable_fract_complex measurable_const

lemma fracInt_eq_mellin (s : ℂ) : fracInt s = mellin fracCut (-s) := by
  unfold fracInt mellin
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext t
  simp only [indicator, mem_Ioi, fracCut, smul_eq_mul]
  by_cases h1 : 1 < t
  · have h0 : 0 < t := zero_lt_one.trans h1
    simp only [h1, h0, if_true]
    rw [mul_comm]
    congr 2
    ring
  · simp only [h1, if_false, mul_zero]
    split_ifs <;> simp

lemma differentiableAt_fracInt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ fracInt s := by
  have hm : DifferentiableAt ℂ (mellin fracCut) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re - 1) ?_ ?_ ?_ ?_ ?_
    · refine ((locallyIntegrable_const (1 : ℂ)).mono measurable_fracCut.aestronglyMeasurable
        (ae_of_all _ fun t => ?_)).locallyIntegrableOn _
      simpa using norm_fracCut_le t
    · refine IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
      simpa using norm_fracCut_le t
    · simpa using hs
    · refine IsBigO.of_bound 0 ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have : ¬ 1 < t := not_lt.mpr ht.2.le
      simp [fracCut, this]
    · simp
  have : fracInt = fun z => mellin fracCut (-z) := funext fracInt_eq_mellin
  rw [this]
  exact hm.comp s differentiableAt_id.neg

lemma norm_cpow_real {t : ℝ} (ht : 0 < t) (z : ℂ) : ‖(t : ℂ) ^ z‖ = t ^ z.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos ht z

lemma integrableOn_fract_mul {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith)
    zero_lt_one) ?_ ?_
  · refine (measurable_fract_complex.mul ?_).aestronglyMeasurable
    exact Complex.measurable_ofReal.pow_const _
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, norm_cpow_real ht0]
    have : (-(s + 1)).re = -s.re - 1 := by simp; ring
    rw [this]
    calc ‖((Int.fract t : ℝ) : ℂ)‖ * t ^ (-s.re - 1) ≤ 1 * t ^ (-s.re - 1) := by
          gcongr; exact norm_fract_le t
      _ = t ^ (-s.re - 1) := one_mul _

lemma norm_fracInt_le {s : ℂ} (hs : 0 < s.re) : ‖fracInt s‖ ≤ 1 / s.re := by
  unfold fracInt
  have hI := integral_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) zero_lt_one
  have h1 : (1 : ℝ) ^ (-s.re - 1 + 1) = 1 := Real.one_rpow _
  rw [h1, show -s.re - 1 + 1 = -s.re by ring] at hI
  calc ‖∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
      ≤ ∫ t in Ioi (1 : ℝ), t ^ (-s.re - 1) := by
        refine norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt (by linarith)
          zero_lt_one) ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall
          fun t ht => ?_))
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [norm_mul, norm_cpow_real ht0]
        have : (-(s + 1)).re = -s.re - 1 := by simp; ring
        rw [this]
        calc ‖((Int.fract t : ℝ) : ℂ)‖ * t ^ (-s.re - 1) ≤ 1 * t ^ (-s.re - 1) := by
              gcongr; exact norm_fract_le t
          _ = t ^ (-s.re - 1) := one_mul _
    _ = 1 / s.re := by rw [hI]; field_simp

/-- `ζ = zetaEM` on `Re s > 1`. -/
lemma riemannZeta_eq_zetaEM_of_one_lt {s : ℂ} (hs : 1 < s.re) : riemannZeta s = zetaEM s := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  rw [← LSeries_one_eq_riemannZeta hs]
  rw [LSeries_eq_mul_integral' (1 : ℕ → ℂ) (r := 1) zero_le_one hs ?_]
  swap
  · refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simp
  have hsplit : ∀ t ∈ Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) * (t : ℂ) ^ (-(s + 1)) =
        (t : ℂ) ^ (-s) - ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hsum : (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) = ((⌊t⌋₊ : ℝ) : ℂ) := by
      simp
    have hfl : ((⌊t⌋₊ : ℝ) : ℂ) = (t : ℂ) - ((Int.fract t : ℝ) : ℂ) := by
      rw [natCast_floor_eq_intCast_floor ht0.le, Int.fract]
      push_cast; ring
    have hpow : (t : ℂ) ^ (-(s + 1)) * (t : ℂ) = (t : ℂ) ^ (-s) := by
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      rw [show -(s + 1) = -s + (-1 : ℂ) by ring, cpow_add _ _ htc, cpow_neg_one]
      field_simp
    rw [hsum, hfl, sub_mul, mul_comm (t : ℂ), hpow]
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit]
  rw [integral_sub (integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one)
    (integrableOn_fract_mul hs0)]
  rw [integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one]
  unfold zetaEM fracInt
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1s : -s + 1 ≠ 0 := by
    intro h; apply hs1; linear_combination -h
  simp only [ofReal_one, one_cpow]
  field_simp
  ring

end ArithmeticHeight.ZetaContinuation

namespace ArithmeticHeight.Jensen

open Complex in
theorem riemannHypothesis_of_right_halfplane
    (hzero : ∀ w : ℂ, (1 : ℝ) / 2 < w.re → w ≠ 1 →
      riemannZeta w ≠ 0) : RiemannHypothesis := by
  intro s hs htriv hs1
  have hs0 : s ≠ 0 := by
    intro he
    rw [he, riemannZeta_zero] at hs
    norm_num at hs
  have hGamma : Gammaℝ s ≠ 0 := by
    intro hg
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hg
    cases n with
    | zero => exact hs0 (by simpa using hn)
    | succ n =>
        apply htriv
        refine ⟨n, ?_⟩
        calc
          s = -(2 * ((n + 1 : ℕ) : ℂ)) := hn
          _ = -2 * ((n : ℂ) + 1) := by push_cast; ring
  have hcompleted : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0] at hs
    exact (div_eq_zero_iff.mp hs).resolve_right hGamma
  have href0 : 1 - s ≠ (0 : ℂ) := by
    intro he
    exact hs1 (sub_eq_zero.mp he).symm
  have hreflect : riemannZeta (1 - s) = 0 := by
    rw [riemannZeta_def_of_ne_zero href0,
      completedRiemannZeta_one_sub, hcompleted, zero_div]
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · have hre : (1 : ℝ) / 2 < (1 - s).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have href1 : 1 - s ≠ (1 : ℂ) := by
      intro he
      apply hs0
      linear_combination -he
    exact (hzero (1 - s) hre href1 hreflect).elim
  · exact heq
  · exact (hzero s hgt hs1 hs).elim

end ArithmeticHeight.Jensen

namespace ArithmeticHeight.Jensen

open Complex Filter Topology Set MeasureTheory Metric Real
open ZetaContinuation (fracInt)

/-! ## The half-plane `Re s > 1/2` on the disk: `s = 1/(1 - w)` -/

lemma zeta1_eq_of_ne {s : ℂ} (hs : s ≠ 1) : riemannZeta₁ s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_mul hs, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]

/-- `(s - 1) ζ(s) = s - s (s - 1) ∫_1^∞ {t} t^{-s-1} dt` on `Re s > 0`. -/
lemma zeta1_eq {s : ℂ} (hs : 0 < s.re) : riemannZeta₁ s = s - s * (s - 1) * fracInt s := by
  set U : Set ℂ := {z | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ riemannZeta₁ U :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hUo
  have hgd : DifferentiableOn ℂ (fun z => z - z * (z - 1) * fracInt z) U := by
    intro z hz
    have h1 := (ZetaContinuation.differentiableAt_fracInt hz)
    refine DifferentiableAt.differentiableWithinAt ?_
    fun_prop
  have hg := hgd.analyticOnNhd hUo
  have h2 : (2 : ℂ) ∈ U := by simp [hU]
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_halfSpace_re_gt 0).isPreconnected h2 ?_ hs
  have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  filter_upwards [hmem] with z hz
  have hz1 : z ≠ 1 := by rintro rfl; simp at hz
  rw [zeta1_eq_of_ne hz1, ZetaContinuation.riemannZeta_eq_zetaEM_of_one_lt hz]
  unfold ZetaContinuation.zetaEM
  have := sub_ne_zero.mpr hz1
  field_simp

end ArithmeticHeight.Jensen

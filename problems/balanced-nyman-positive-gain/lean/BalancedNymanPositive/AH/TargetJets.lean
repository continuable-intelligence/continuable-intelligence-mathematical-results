import Mathlib

/-! The normalized positive-order target moments of a locally integrable function
vanish whenever its order-zero primitive converges. All integrals use the actual
time window, including merely locally integrable inputs. -/
namespace ArithmeticHeight.TargetJets
open MeasureTheory Filter Set Topology

private lemma bounded_primitive {A : ℝ → ℝ} {a : ℝ} (hcont : Continuous A)
    (ht : Tendsto A atTop (𝓝 a)) : ∃ C : ℝ, ∀ x ≥ 0, |A x| ≤ C := by
  obtain ⟨R,hR⟩ := (eventually_atTop.1 (ht.abs.eventually_lt_const (by linarith : |a| < |a|+1)))
  have hC := (isCompact_Icc (α := ℝ) (a:=0) (b:=R)).image hcont
  obtain ⟨M,hM⟩ := hC.isBounded.exists_norm_le
  refine ⟨max M (|a|+1), fun x hx ↦ ?_⟩
  by_cases h : x ≤ R
  · exact (hM _ ⟨x, ⟨hx,h⟩,rfl⟩).trans (le_max_left ..)
  · exact (hR x (le_of_not_ge h)).le.trans (le_max_right ..)

private lemma weighted_average (k : ℕ) {A : ℝ → ℝ} {a : ℝ} (hcont : Continuous A)
    (ht : Tendsto A atTop (𝓝 a)) :
    Tendsto (fun T : ℝ ↦ ∫ x in 0..1, ((k:ℝ)+1)*x^k*A (x*T)) atTop (𝓝 a) := by
  obtain ⟨C,hC⟩ := bounded_primitive hcont ht
  have hc : (∫ x : ℝ in 0..1, ((k:ℝ)+1)*x^k*a) = a := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_pow]
    simp; field_simp
  rw [← hc]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ ((k:ℝ)+1)
      *x^k*C)
  · exact Eventually.of_forall fun T ↦ (show Continuous (fun x : ℝ ↦ ((k:ℝ)+1)*x^k*A (x*T))
      by fun_prop).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
    apply ae_of_all; intro x hx
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at hx
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity [hx.1] : 0 ≤ ((k:ℝ)+1)*x^k)]
    exact mul_le_mul_of_nonneg_left (hC _ (mul_nonneg hx.1.le hT)) (by positivity [hx.1])
  · exact (show Continuous (fun x : ℝ ↦ ((k:ℝ)+1)*x^k*C) by fun_prop).intervalIntegrable ..
  · apply ae_of_all; intro x hx
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at hx
    exact tendsto_const_nhds.mul (ht.comp (tendsto_id.const_mul_atTop hx.1))

private lemma moment_identity (k : ℕ) {g : ℝ → ℝ} (hg : ∀ a b, IntervalIntegrable g volume a b)
    {T : ℝ} (hT : 0 < T) :
    (∫ x in 0..T, x^(k+1)*g x)/T^(k+1) =
      (∫ x in 0..T, g x) - ∫ x in 0..1, ((k:ℝ)+1)*x^k*(∫ y in 0..x*T, g y) := by
  let A (x : ℝ) := ∫ y in 0..x, g y
  have hA : AbsolutelyContinuousOnInterval A 0 T :=
    (hg 0 T).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hP : AbsolutelyContinuousOnInterval (fun x : ℝ ↦ x^(k+1)) 0 T :=
    (show ContDiffOn ℝ 1 (fun x : ℝ ↦ x^(k+1)) _ by fun_prop).absolutelyContinuousOnInterval
  have hIBP := hP.integral_mul_deriv_eq_deriv_mul hA
  have hi : (∫ x in 0..T, x^(k+1)*deriv A x) = ∫ x in 0..T, x^(k+1)*g x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(hg 0 T).ae_hasDerivAt_integral] with x hx hxu
    rw [(hx (uIoc_subset_uIcc hxu) 0 (by simp)).deriv]
  have hz : A 0 = 0 := by simp [A]
  have hd (x : ℝ) : deriv (fun y : ℝ ↦ y^(k+1)) x = ((k:ℝ)+1)*x^k := by simp
  simp_rw [hi, hd, hz, mul_zero, sub_zero] at hIBP
  let f (x : ℝ) := ((k:ℝ)+1)*x^k*A x
  have hh := intervalIntegral.smul_integral_comp_mul_right (a:=(0:ℝ)) (b:=1) f T
  rw [zero_mul,one_mul] at hh
  have hx (x : ℝ) : f (x*T) = T^k * (((k:ℝ)+1)*x^k*A (x*T)) := by unfold f; rw [mul_pow]; ring
  simp_rw [hx] at hh
  rw [intervalIntegral.integral_const_mul, smul_eq_mul] at hh
  change _ = T^(k+1)*A T - ∫ x in 0..T, f x at hIBP
  rw [← hh] at hIBP
  change _ = A T - ∫ x in 0..1, ((k:ℝ)+1)*x^k*A (x*T)
  rw [hIBP,div_eq_iff (pow_ne_zero _ hT.ne')]
  ring

/-- Weighted target recovery for any positive jet order, without an absolute-integrability
assumption on the half-line. -/
theorem real_normalized_jet (k : ℕ) {g : ℝ → ℝ} {a : ℝ}
    (hg : ∀ u v, IntervalIntegrable g volume u v)
    (h : Tendsto (fun T ↦ ∫ y in 0..T, g y) atTop (𝓝 a)) :
    Tendsto (fun T : ℝ ↦ (∫ y in 0..T, y^(k+1)*g y)/T^(k+1)) atTop (𝓝 0) := by
  have hw := weighted_average k (intervalIntegral.continuous_primitive hg 0) h
  have hl := h.sub hw
  rw [sub_self] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact (moment_identity k hg hT).symm

/-- Complex-valued primitive and normalized higher moments on the same cut. -/
theorem normalized_jet (k : ℕ) {g : ℝ → ℂ} {a : ℂ}
    (hg : ∀ u v, IntervalIntegrable g volume u v)
    (h : Tendsto (fun T ↦ ∫ y in 0..T, g y) atTop (𝓝 a)) :
    Tendsto (fun T : ℝ ↦ ((T^(k+1))⁻¹ : ℝ) • (∫ y in 0..T, (y^(k+1):ℝ) • g y)) atTop (𝓝 0) := by
  let M (T : ℝ) := ((T^(k+1))⁻¹:ℝ) • (∫ y in 0..T, (y^(k+1):ℝ) • g y)
  have hw (T : ℝ) : IntervalIntegrable (fun y : ℝ ↦ (y^(k+1):ℝ) • g y) volume 0 T := by
    simpa only [Complex.real_smul] using (hg 0 T).continuousOn_mul
      (show ContinuousOn (fun x : ℝ ↦ ((x^(k+1):ℝ):ℂ)) _ by fun_prop)
  have comp (L : ℂ →L[ℝ] ℝ) : Tendsto (fun T ↦ L (M T)) atTop (𝓝 0) := by
    have hr (u v : ℝ) : IntervalIntegrable (fun y ↦ L (g y)) volume u v :=
      ⟨L.integrable_comp (hg u v).1, L.integrable_comp (hg u v).2⟩
    have hp : Tendsto (fun T ↦ ∫ y in 0..T, L (g y)) atTop (𝓝 (L a)) := by
      simp_rw [L.intervalIntegral_comp_comm (hg 0 _)]
      exact L.continuous.continuousAt.tendsto.comp h
    have hj := real_normalized_jet k hr hp
    apply hj.congr
    intro T
    dsimp only [M]; rw [map_smul, ← L.intervalIntegral_comp_comm (hw T)]
    simp only [map_smul, smul_eq_mul]; ring
  have hre := Complex.continuous_ofReal.continuousAt.tendsto.comp (comp Complex.reCLM)
  have him := Complex.continuous_ofReal.continuousAt.tendsto.comp (comp Complex.imCLM)
  have he := hre.add (him.mul_const Complex.I)
  change Tendsto (fun T : ℝ ↦ ((M T).re:ℂ) + ((M T).im:ℂ)*Complex.I) atTop (𝓝 ((0:ℂ)+0
      *Complex.I)) at he
  simpa only [Complex.re_add_im,zero_mul,add_zero] using he

end ArithmeticHeight.TargetJets

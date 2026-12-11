import AlmostPeriodicCesaro.Family
import AlmostPeriodicCesaro.Periodic
import AlmostPeriodicCesaro.Spiral

set_option autoImplicit false

/-!
# The main theorems
-/

namespace AlmostPeriodicCesaro

open Set Filter Topology MeasureTheory

/-- Periodic families on reflexive spaces. -/
theorem main : Statement := by
  intro 𝕜 _ X _ _ _ _ hX U τ hτ hU hP s hK x
  obtain ⟨K, hK⟩ := hK
  obtain ⟨z, hz, hx⟩ := exists_fixed hX hK x
  exact ⟨z, hz, hx, tendsto_cesaro hτ hU hP hK (tendsto_powerMean hK hz hx)⟩

theorem isBohrAlmostPeriodic_genA : IsBohrAlmostPeriodic genA := by
  refine ⟨continuous_genA, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := ((tendsto_tl.eventually (Iio_mem_nhds (half_pos hε)))).exists
  change tl n < ε / 2 at hn
  have hP := per_pos' n
  refine ⟨per n, hP, fun c => ⟨⌈c / per n⌉ * per n, ⟨?_, ?_⟩, fun t => ?_⟩⟩
  · rw [← div_le_iff₀ hP]
    exact Int.le_ceil _
  · have h := Int.ceil_lt_add_one (c / (per n : ℝ))
    have h2 := mul_lt_mul_of_pos_right h hP
    have e : (c / per n + 1) * (per n : ℝ) = c + per n := by field_simp
    linarith
  · have h1 := abs_genA_sub_le n (t + ⌈c / per n⌉ * per n)
    have h2 := abs_genA_sub_le n t
    rw [partG_add] at h1
    rw [Real.norm_eq_abs]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem abs_partA_le (n : ℕ) (t : ℝ) : |partA n t| ≤ n := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ k ∈ Finset.range n, |termA k t| ≤ 1 := by
    intro k _
    have h1 := amp_pos k
    have h2 := amp_le k
    have h3 := Real.cos_le_one (om k * t)
    have h4 := Real.neg_one_le_cos (om k * t)
    rw [termA, abs_of_nonneg (mul_nonneg h1.le (by linarith))]
    nlinarith
  simpa using Finset.sum_le_sum h

theorem tendsto_mean_genA :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, genA t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := ((tendsto_tl.eventually (Iio_mem_nhds (half_pos hε)))).exists
  change tl n < ε / 2 at hn
  refine ⟨2 * n / ε + 1, fun T hT => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  rw [dist_zero_right, integral_genA, bigA_zero, sub_zero, norm_mul, norm_inv,
    Real.norm_of_nonneg hT0.le, Real.norm_eq_abs, inv_mul_lt_iff₀ hT0]
  have h1 := abs_bigA_sub_le n T
  rw [abs_of_pos hT0] at h1
  have h2 := abs_partA_le n T
  have h3 := abs_add_le (bigA T - partA n T) (partA n T)
  rw [sub_add_cancel] at h3
  have h4 : 2 * n < ε * T := by
    have h5 : 2 * n / ε < T := by linarith
    rw [div_lt_iff₀ hε] at h5
    linarith
  nlinarith

theorem not_tendsto_cesaro (s : ℝ) {x : ℂ} (hx : x ≠ 0) :
    ¬ ∃ l : ℂ, Tendsto (cesaro (phaseFamily genA) s x) atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  apply not_tendsto_mean
  have c1 : Continuous fun t => ph (bigA t) := continuous_ph.comp continuous_bigA
  refine ⟨ph (bigA s) * x⁻¹ * l, ?_⟩
  have h1 := hl.const_mul (ph (bigA s) * x⁻¹)
  -- the boundary terms
  have h2 : Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ((∫ t in (0 : ℝ)..s, ph (bigA t)) -
      ∫ t in T..(T + s), ph (bigA t))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun T : ℝ => T⁻¹ * (2 * |s|)) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.mul_const (2 * |s|)
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.le]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hT.le)
    have b1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
      (f := fun t => ph (bigA t)) (C := 1) fun t _ => (norm_ph _).le
    have b2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := T + s)
      (f := fun t => ph (bigA t)) (C := 1) fun t _ => (norm_ph _).le
    rw [sub_zero, one_mul] at b1
    rw [add_sub_cancel_left, one_mul] at b2
    refine (norm_sub_le _ _).trans ?_
    linarith
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun T => ?_
  have e1 : ∀ h : ℝ, phaseFamily genA (s + h) s x = ph (-bigA s) * x * ph (bigA (s + h)) := by
    intro h
    rw [phaseFamily_apply, integral_genA, sub_eq_add_neg, ph_add]
    ring
  have e2 : ∫ h in (0 : ℝ)..T, ph (bigA (s + h)) = ∫ t in s..(s + T), ph (bigA t) := by
    rw [intervalIntegral.integral_comp_add_left (fun t => ph (bigA t)), add_zero]
  have e3 : ph (bigA s) * ph (-bigA s) = 1 := by rw [← ph_add, add_neg_cancel, ph_zero]
  have e4 : (∫ t in (0 : ℝ)..s, ph (bigA t)) + ∫ t in s..(s + T), ph (bigA t) =
      (∫ t in (0 : ℝ)..T, ph (bigA t)) + ∫ t in T..(T + s), ph (bigA t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (c1.intervalIntegrable _ _)
      (c1.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
      (c1.intervalIntegrable _ _) (c1.intervalIntegrable _ _), add_comm s T]
  rw [cesaro, intervalIntegral.integral_congr fun h _ => e1 h, intervalIntegral.integral_const_mul,
    e2, mean, Complex.real_smul, Complex.ofReal_inv]
  have e5 : ph (bigA s) * x⁻¹ * ((T : ℂ)⁻¹ * (ph (-bigA s) * x * ∫ t in s..(s + T), ph (bigA t))) =
      (T : ℂ)⁻¹ * ∫ t in s..(s + T), ph (bigA t) := by
    calc _ = (ph (bigA s) * ph (-bigA s)) * (x⁻¹ * x) *
          ((T : ℂ)⁻¹ * ∫ t in s..(s + T), ph (bigA t)) := by ring
      _ = _ := by rw [e3, inv_mul_cancel₀ hx, one_mul, one_mul]
  rw [e5, ← mul_add]
  congr 1
  linear_combination e4

/-- Almost periodic families. -/
theorem main_almost_periodic : StatementAlmostPeriodic :=
  ⟨genA, isBohrAlmostPeriodic_genA, tendsto_mean_genA, isEvolutionFamily_phase continuous_genA,
    isAlmostPeriodicFamily_phase isBohrAlmostPeriodic_genA, norm_phaseFamily genA,
    fun s _ hx => not_tendsto_cesaro s hx⟩

end AlmostPeriodicCesaro

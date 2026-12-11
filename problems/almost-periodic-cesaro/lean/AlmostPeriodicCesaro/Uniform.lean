import AlmostPeriodicCesaro.Family

set_option autoImplicit false

/-!
# Almost periods that are uniform on bounded durations
-/

namespace AlmostPeriodicCesaro

open Set MeasureTheory

/-- For the scalar family with an almost periodic generator the `ε`-periods serve all starting
times, all vectors of the unit ball and all durations at most `H`. -/
theorem phaseFamily_uniform {a : ℝ → ℝ} (ha : IsBohrAlmostPeriodic a) {H ε : ℝ} (hH : 0 ≤ H)
    (hε : 0 < ε) : ∃ L : ℝ, 0 < L ∧ ∀ c : ℝ, ∃ p ∈ Icc c (c + L), ∀ s h : ℝ, 0 ≤ h → h ≤ H →
      ∀ x : ℂ, ‖phaseFamily a (s + p + h) (s + p) x - phaseFamily a (s + h) s x‖ ≤ ε * ‖x‖ := by
  obtain ⟨hc, hp⟩ := ha
  obtain ⟨L, hL, hLp⟩ := hp (ε / (H + 1)) (by positivity)
  refine ⟨L, hL, fun c => ?_⟩
  obtain ⟨p, hpc, hpp⟩ := hLp c
  refine ⟨p, hpc, fun s h hh hhH x => ?_⟩
  rw [phaseFamily_apply, phaseFamily_apply, ← sub_mul, norm_mul]
  have hcp : Continuous fun r => a (r + p) := hc.comp (by fun_prop)
  have e : (∫ r in (s + p)..(s + p + h), a r) - ∫ r in s..(s + h), a r =
      ∫ r in s..(s + h), (a (r + p) - a r) := by
    rw [intervalIntegral.integral_sub (hcp.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_comp_add_right]
    congr 2
    ring
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s + h)
    (f := fun r => a (r + p) - a r) (C := ε / (H + 1)) fun r _ => hpp r
  rw [add_sub_cancel_left, abs_of_nonneg hh, ← e, Real.norm_eq_abs] at h3
  have h4 := (norm_ph_sub_le _ _).trans h3
  refine mul_le_mul_of_nonneg_right (h4.trans ?_) (norm_nonneg x)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  exact mul_le_mul_of_nonneg_left (by linarith) hε.le

end AlmostPeriodicCesaro

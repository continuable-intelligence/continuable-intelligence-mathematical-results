import AlmostPeriodicCesaro.Statement
import AlmostPeriodicCesaro.Averages

set_option autoImplicit false

/-!
# The scalar family `exp (i ∫ s..t a)`
-/

namespace AlmostPeriodicCesaro

open Set Filter Topology MeasureTheory

theorem phaseFamily_apply (a : ℝ → ℝ) (t s : ℝ) (x : ℂ) :
    phaseFamily a t s x = ph (∫ r in s..t, a r) * x := rfl

theorem norm_phaseFamily (a : ℝ → ℝ) (t s : ℝ) (x : ℂ) : ‖phaseFamily a t s x‖ = ‖x‖ := by
  rw [phaseFamily_apply, norm_mul, norm_ph, one_mul]

theorem continuous_integral {a : ℝ → ℝ} (ha : Continuous a) (s : ℝ) :
    Continuous fun t => ∫ r in s..t, a r :=
  intervalIntegral.continuous_primitive (fun _ _ => ha.intervalIntegrable _ _) s

theorem integral_split {a : ℝ → ℝ} (ha : Continuous a) (s t : ℝ) :
    ∫ r in s..t, a r = (∫ r in (0 : ℝ)..t, a r) - ∫ r in (0 : ℝ)..s, a r := by
  rw [intervalIntegral.integral_interval_sub_left (ha.intervalIntegrable _ _)
    (ha.intervalIntegrable _ _)]

theorem isEvolutionFamily_phase {a : ℝ → ℝ} (ha : Continuous a) :
    IsEvolutionFamily (phaseFamily a) := by
  refine ⟨fun s => ?_, fun s r t _ _ => ?_, fun s x => ?_⟩
  · ext
    rw [phaseFamily_apply, intervalIntegral.integral_same, ph_zero]
    simp
  · ext
    rw [ContinuousLinearMap.comp_apply, phaseFamily_apply, phaseFamily_apply, phaseFamily_apply,
      ← mul_assoc, ← ph_add, add_comm, intervalIntegral.integral_add_adjacent_intervals
        (ha.intervalIntegrable _ _) (ha.intervalIntegrable _ _)]
  · simp only [phaseFamily_apply]
    exact ((continuous_ph.comp (continuous_integral ha s)).mul continuous_const).continuousOn

/-- The family is jointly continuous in the operator norm. -/
theorem continuous_phaseFamily {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous fun p : ℝ × ℝ => phaseFamily a p.1 p.2 := by
  have h : Continuous fun p : ℝ × ℝ => ph (∫ r in p.2..p.1, a r) := by
    refine continuous_ph.comp (Continuous.congr ?_ fun p => (integral_split ha p.2 p.1).symm)
    exact ((continuous_integral ha 0).comp continuous_fst).sub
      ((continuous_integral ha 0).comp continuous_snd)
  exact h.smul continuous_const

/-- The orbits solve `x' = i a(t) x`. -/
theorem hasDerivAt_phaseFamily {a : ℝ → ℝ} (ha : Continuous a) (t s : ℝ) (x : ℂ) :
    HasDerivAt (fun t => phaseFamily a t s x) (Complex.I * a t * phaseFamily a t s x) t := by
  have h1 : HasDerivAt (fun t => ∫ r in s..t, a r) (a t) t :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  have h2 := ((h1.ofReal_comp.const_mul Complex.I).cexp).mul_const x
  refine h2.congr_deriv ?_
  rw [phaseFamily_apply, ph]
  ring

/-- An almost periodic function generates an almost periodic family. -/
theorem isAlmostPeriodicFamily_phase {a : ℝ → ℝ} (ha : IsBohrAlmostPeriodic a) :
    IsAlmostPeriodicFamily (phaseFamily a) := by
  intro h hh x
  obtain ⟨hc, hp⟩ := ha
  refine ⟨?_, fun ε hε => ?_⟩
  · have h1 := continuous_phaseFamily hc
    have h2 : Continuous fun s : ℝ => phaseFamily a (s + h) s :=
      h1.comp (by fun_prop : Continuous fun s : ℝ => (s + h, s))
    exact h2.clm_apply continuous_const
  · obtain ⟨L, hL, hLp⟩ := hp (ε / ((h + 1) * (‖x‖ + 1))) (by positivity)
    refine ⟨L, hL, fun c => ?_⟩
    obtain ⟨p, hpc, hpp⟩ := hLp c
    refine ⟨p, hpc, fun s => ?_⟩
    change ‖phaseFamily a (s + p + h) (s + p) x - phaseFamily a (s + h) s x‖ ≤ ε
    rw [phaseFamily_apply, phaseFamily_apply, ← sub_mul, norm_mul]
    have hcp : Continuous fun r => a (r + p) := hc.comp (by fun_prop)
    have e : (∫ r in (s + p)..(s + p + h), a r) - ∫ r in s..(s + h), a r =
        ∫ r in s..(s + h), (a (r + p) - a r) := by
      rw [intervalIntegral.integral_sub (hcp.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
        intervalIntegral.integral_comp_add_right]
      congr 2
      ring
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s + h)
      (f := fun r => a (r + p) - a r) (C := ε / ((h + 1) * (‖x‖ + 1))) fun r _ => hpp r
    rw [add_sub_cancel_left, abs_of_nonneg hh, ← e, Real.norm_eq_abs] at h3
    have h4 := (norm_ph_sub_le _ _).trans h3
    have hx := norm_nonneg x
    calc _ ≤ ε / ((h + 1) * (‖x‖ + 1)) * h * ‖x‖ := mul_le_mul_of_nonneg_right h4 hx
      _ = ε * (h / (h + 1) * (‖x‖ / (‖x‖ + 1))) := by field_simp
      _ ≤ ε * (1 * 1) := by
          refine mul_le_mul_of_nonneg_left ?_ hε.le
          have k1 : h / (h + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
          have k2 : ‖x‖ / (‖x‖ + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
          exact mul_le_mul k1 k2 (by positivity) zero_le_one
      _ = ε := by ring

end AlmostPeriodicCesaro

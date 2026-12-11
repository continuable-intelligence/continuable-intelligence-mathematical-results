import GaussianRidge.Polar

set_option autoImplicit false

/-!
# The law of the squared norm
-/

namespace GaussianRidge

open MeasureTheory Set

variable {d : ℕ}

/-- The density of `‖x‖²`, up to a constant factor. -/
noncomputable def wgt (d : ℕ) (t : ℝ) : ℝ := t ^ ((d : ℝ) / 2 - 1) * Real.exp (-t / 2)

theorem wgt_pos (d : ℕ) {t : ℝ} (ht : 0 < t) : 0 < wgt d t := by unfold wgt; positivity

theorem exists_chi (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ ψ : ℝ → ℝ,
    ∫ x : Space d, ψ (‖x‖ ^ 2) ∂gauss d = ∫ t in Ioi (0 : ℝ), C * wgt d t * ψ t := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hpi := Real.pi_pos
  have hvol : 0 < (volume : Measure (Space d)).real (Metric.ball 0 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨d * (volume : Measure (Space d)).real (Metric.ball 0 1) *
    (2 * Real.pi) ^ (-(d : ℝ) / 2) / 2, by positivity, fun ψ => ?_⟩
  rw [integral_gauss, integral_fun_norm_addHaar volume fun r => dens d r * ψ (r ^ 2),
    finrank_euclideanSpace_fin, ← integral_comp_rpow_Ioi_of_pos (g := fun t =>
      d * (volume : Measure (Space d)).real (Metric.ball 0 1) *
        (2 * Real.pi) ^ (-(d : ℝ) / 2) / 2 * wgt d t * ψ t) two_pos, nsmul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : (0 : ℝ) < r := hr
  simp only [dens, wgt, smul_eq_mul]
  have e1 : (r ^ (2 : ℝ)) ^ ((d : ℝ) / 2 - 1) * r ^ ((2 : ℝ) - 1) = r ^ (d - 1) := by
    rw [← Real.rpow_mul hr0.le, ← Real.rpow_add hr0, ← Real.rpow_natCast, Nat.cast_sub hd]
    congr 1; push_cast; ring
  rw [← e1, Real.rpow_two]
  ring

/-- The mode of the density. -/
theorem wgt_le (hd : 3 ≤ d) {t : ℝ} (ht : 0 < t) : wgt d t ≤ wgt d (d - 2) := by
  have hd0 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : (0 : ℝ) < d - 2 := by linarith
  rw [wgt, wgt, Real.rpow_def_of_pos ht, Real.rpow_def_of_pos h0, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := Real.log_le_sub_one_of_pos (div_pos ht h0)
  rw [Real.log_div ht.ne' h0.ne'] at h1
  have h2 : ((d : ℝ) / 2 - 1) * (Real.log t - Real.log (d - 2)) ≤
      ((d : ℝ) / 2 - 1) * (t / (d - 2) - 1) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : ((d : ℝ) / 2 - 1) * (t / (d - 2) - 1) = t / 2 - (d - 2) / 2 := by
    field_simp
  linarith

/-- Near the mode the density is comparable with its maximum. -/
theorem le_wgt (hd : 3 ≤ d) {t : ℝ} (h1 : (d : ℝ) - 2 ≤ t) (h2 : t ≤ d - 2 + √(d - 2)) :
    3 / 4 * wgt d (d - 2) ≤ wgt d t := by
  have hd0 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set b : ℝ := (d : ℝ) - 2 with hb
  have h0 : 0 < b := by linarith
  have ht : 0 < t := by linarith
  have ha : (d : ℝ) / 2 - 1 = b / 2 := by rw [hb]; ring
  set h : ℝ := (t - b) / b with hh
  have hh0 : 0 ≤ h := div_nonneg (by linarith) h0.le
  have e : t = b * (1 + h) := by rw [hh]; field_simp; ring
  have hsq : b * h ^ 2 ≤ 1 := by
    have h3 : b * h ≤ √b := by rw [hh, mul_div_cancel₀ _ h0.ne']; linarith
    have h4 : (b * h) ^ 2 ≤ b := by
      calc (b * h) ^ 2 ≤ √b ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
        _ = b := Real.sq_sqrt h0.le
    have : b * (b * h ^ 2) ≤ b * 1 := by nlinarith
    exact le_of_mul_le_mul_left this h0
  have hlog := Real.le_log_one_add_of_nonneg hh0
  have hlog2 : h - h ^ 2 / 2 ≤ Real.log (1 + h) := by
    refine le_trans ?_ hlog
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg hh0 3]
  have key : wgt d b * Real.exp (-(1 / 4)) ≤ wgt d t := by
    rw [wgt, wgt, ha, Real.rpow_def_of_pos h0, Real.rpow_def_of_pos ht, ← Real.exp_add,
      ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h5 : Real.log t = Real.log b + Real.log (1 + h) := by
      rw [e, Real.log_mul h0.ne' (by linarith)]
    rw [h5]
    have h6 : b / 2 * (h - h ^ 2 / 2) ≤ b / 2 * Real.log (1 + h) :=
      mul_le_mul_of_nonneg_left hlog2 (by linarith)
    rw [e]
    nlinarith
  refine le_trans ?_ key
  have h7 := Real.add_one_le_exp (-(1 / 4) : ℝ)
  have h8 := wgt_pos d h0
  nlinarith

/-- The value of the density at its mode. -/
theorem le_mode (hd : 3 ≤ d) {C : ℝ} (hC : 0 < C) (h : ∀ ψ : ℝ → ℝ,
    ∫ x : Space d, ψ (‖x‖ ^ 2) ∂gauss d = ∫ t in Ioi (0 : ℝ), C * wgt d t * ψ t) :
    1 / (8 * √d) ≤ C * wgt d (d - 2) := by
  have hd0 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hss : √(d : ℝ) ^ 2 = d := Real.sq_sqrt (by linarith)
  have hd1 : 1 ≤ d := by omega
  have m0 := h fun _ => 1
  have m1 := h fun t => t
  have m2 := h fun t => t ^ 2
  have n1 := integral_norm_pow_succ hd1 0
  have n2 := integral_norm_pow_succ hd1 1
  simp only [← pow_mul] at m2
  norm_num at n1 n2
  rw [n1] at n2 m1
  norm_num at m2
  rw [n2] at m2
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at m0
  have hI : ∀ ψ : ℝ → ℝ, ∫ t in Ioi (0 : ℝ), C * wgt d t * ψ t ≠ 0 →
      IntegrableOn (fun t => C * wgt d t * ψ t) (Ioi 0) := fun ψ hne => by
    by_contra hcon
    exact hne (integral_undef hcon)
  have i0 : IntegrableOn (fun t => C * wgt d t) (Ioi 0) := by
    have := hI (fun _ => 1) (by simp only [mul_one]; rw [← m0]; norm_num)
    simpa using this
  have i1 := hI (fun t => t) (by rw [← m1]; positivity)
  have i2 := hI (fun t => t ^ 2) (by rw [← m2]; positivity)
  set P := C * wgt d (d - 2) with hP
  have hP0 : 0 < P := mul_pos hC (wgt_pos d (by linarith))
  set J : Set ℝ := Icc (d - 2 * √d) (d + 2 * √d) with hJ
  have iJ : IntegrableOn (J.indicator fun _ => P) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const measure_Icc_lt_top.ne)).integrableOn
  -- pointwise Chebyshev
  have hpt : ∀ t ∈ Ioi (0 : ℝ), C * wgt d t ≤ (1 / (4 * d)) * (C * wgt d t * t ^ 2) +
      (-(1 / 2)) * (C * wgt d t * t) + (d / 4) * (C * wgt d t) + J.indicator (fun _ => P) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have hw : 0 < C * wgt d t := mul_pos hC (wgt_pos d ht0)
    have e : (1 / (4 * d)) * (C * wgt d t * t ^ 2) + (-(1 / 2)) * (C * wgt d t * t) +
        (d / 4) * (C * wgt d t) = C * wgt d t * ((t - d) ^ 2 / (4 * d)) := by
      field_simp; ring
    rw [e]
    by_cases hJt : t ∈ J
    · rw [indicator_of_mem hJt]
      have : C * wgt d t ≤ P := mul_le_mul_of_nonneg_left (wgt_le hd ht0) hC.le
      have h2 : 0 ≤ C * wgt d t * ((t - d) ^ 2 / (4 * d)) := by positivity
      linarith
    · rw [indicator_of_notMem hJt, add_zero]
      refine le_mul_of_one_le_right hw.le ?_
      rw [one_le_div (by positivity)]
      have : 2 * √(d : ℝ) ≤ |t - d| := by
        by_contra hlt
        push Not at hlt
        rw [abs_lt] at hlt
        exact hJt ⟨by linarith, by linarith⟩
      calc (4 : ℝ) * d = (2 * √(d : ℝ)) ^ 2 := by rw [mul_pow, hss]; norm_num
        _ ≤ |t - d| ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        _ = (t - d) ^ 2 := sq_abs _
  set A : ℝ → ℝ := fun t => 1 / (4 * d) * (C * wgt d t * t ^ 2) with hA
  set B : ℝ → ℝ := fun t => -(1 / 2) * (C * wgt d t * t) with hB
  set D : ℝ → ℝ := fun t => d / 4 * (C * wgt d t) with hD
  set I : ℝ → ℝ := J.indicator fun _ => P with hI'
  have jA : IntegrableOn A (Ioi 0) := i2.const_mul _
  have jB : IntegrableOn B (Ioi 0) := i1.const_mul _
  have jD : IntegrableOn D (Ioi 0) := i0.const_mul _
  have jAB : IntegrableOn (fun t => A t + B t) (Ioi 0) := jA.add jB
  have jABD : IntegrableOn (fun t => A t + B t + D t) (Ioi 0) := jAB.add jD
  have i3 : IntegrableOn (fun t => A t + B t + D t + I t) (Ioi 0) := jABD.add iJ
  have hint := setIntegral_mono_on i0 i3 measurableSet_Ioi hpt
  have e3 : ∫ t in Ioi (0 : ℝ), (A t + B t + D t + I t) =
      1 / (4 * d) * (∫ t in Ioi (0 : ℝ), C * wgt d t * t ^ 2) +
      -(1 / 2) * (∫ t in Ioi (0 : ℝ), C * wgt d t * t) +
      d / 4 * (∫ t in Ioi (0 : ℝ), C * wgt d t) + ∫ t in Ioi (0 : ℝ), I t := by
    rw [integral_add jABD iJ, integral_add jAB jD, integral_add jA jB, hA, hB, hD,
      integral_const_mul, integral_const_mul, integral_const_mul]
  have e4 : ∫ t in Ioi (0 : ℝ), I t ≤ 4 * √d * P := by
    have h1 : ∫ t in Ioi (0 : ℝ), I t ≤ ∫ t, I t :=
      setIntegral_le_integral ((integrable_indicator_iff measurableSet_Icc).2
        (integrableOn_const measure_Icc_lt_top.ne))
        (ae_of_all _ fun t => indicator_nonneg (fun _ _ => hP0.le) t)
    refine h1.trans (le_of_eq ?_)
    rw [hI', integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [e3, ← m0, ← m1, ← m2] at hint
  have e5 : 1 / (4 * d) * ((d + 2) * d) + -(1 / 2) * (d : ℝ) + d / 4 * 1 = 1 / 2 := by
    field_simp; ring
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end GaussianRidge

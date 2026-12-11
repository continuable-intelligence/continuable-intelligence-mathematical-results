import Mathlib

set_option autoImplicit false

/-!
# Averages of a periodic function against a slowly varying one
-/

namespace AlmostPeriodicCesaro

open Set MeasureTheory

/-- The unimodular function `exp (i x)`. -/
noncomputable def ph (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

theorem norm_ph (x : ℝ) : ‖ph x‖ = 1 := by
  rw [ph, mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

theorem ph_add (x y : ℝ) : ph (x + y) = ph x * ph y := by
  rw [ph, ph, ph, ← Complex.exp_add]; congr 1; push_cast; ring

theorem ph_zero : ph 0 = 1 := by simp [ph]

theorem continuous_ph : Continuous ph := by unfold ph; fun_prop

theorem ph_eq (x : ℝ) : ph x = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [ph, mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

theorem norm_ph_sub_le (x y : ℝ) : ‖ph x - ph y‖ ≤ |x - y| := by
  have e : ph x - ph y = ph y * (ph (x - y) - 1) := by
    rw [mul_sub, ← ph_add, mul_one, add_sub_cancel]
  rw [e, norm_mul, norm_ph, one_mul, ph]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have h1 := congrArg Complex.re (ph_eq x)
  have h2 := congrArg Complex.re (ph_eq y)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at h1 h2
  rw [← h1, ← h2, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (norm_ph_sub_le x y)

/-- One period. -/
theorem norm_integral_period_sub_le {F ψ : ℝ → ℂ} {P l : ℝ} (hP : 0 < P) (hF : Continuous F)
    (hF1 : ∀ t, ‖F t‖ ≤ 1) (hFP : Function.Periodic F P) (hψ : Continuous ψ)
    (hl : ∀ t r, ‖ψ t - ψ r‖ ≤ l * |t - r|) (hl0 : 0 ≤ l) (c : ℝ) :
    ‖(∫ t in c..c + P, F t * ψ t) - (P : ℂ)⁻¹ * (∫ t in c..c + P, ψ t) * ∫ t in (0 : ℝ)..P, F t‖ ≤
      l * P * P := by
  have hPc : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  set B := (P : ℂ)⁻¹ * ∫ t in c..c + P, ψ t with hB
  have hper : ∫ t in (0 : ℝ)..P, F t = ∫ t in c..c + P, F t := by
    have := hFP.intervalIntegral_add_eq 0 c
    rwa [zero_add] at this
  have hdiff : ∀ t ∈ Icc c (c + P), ‖ψ t - B‖ ≤ l * P := by
    intro t ht
    have e : ψ t - B = (P : ℂ)⁻¹ * ∫ r in c..c + P, (ψ t - ψ r) := by
      rw [intervalIntegral.integral_sub (by simp) (hψ.intervalIntegrable _ _), mul_sub,
        intervalIntegral.integral_const, add_sub_cancel_left, Complex.real_smul,
        inv_mul_cancel_left₀ hPc]
    rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hP.le,
      inv_mul_le_iff₀ hP]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := c + P)
      (f := fun r => ψ t - ψ r) (C := l * P) fun r hr => by
        rw [uIoc_of_le (by linarith)] at hr
        refine (hl t r).trans (mul_le_mul_of_nonneg_left ?_ hl0)
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2, hr.1, hr.2]
    rw [add_sub_cancel_left, abs_of_pos hP] at h
    linarith
  have e : (∫ t in c..c + P, F t * ψ t) - B * ∫ t in (0 : ℝ)..P, F t =
      ∫ t in c..c + P, F t * (ψ t - B) := by
    have c1 : Continuous fun t => F t * ψ t := hF.mul hψ
    have c2 : Continuous fun t => B * F t := continuous_const.mul hF
    rw [hper, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  rw [e]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := c + P)
    (f := fun t => F t * (ψ t - B)) (C := l * P) fun t ht => by
      rw [uIoc_of_le (by linarith)] at ht
      rw [norm_mul]
      have h1 := hdiff t ⟨ht.1.le, ht.2⟩
      have h2 := mul_le_mul (hF1 t) h1 (norm_nonneg _) zero_le_one
      linarith
  rwa [add_sub_cancel_left, abs_of_pos hP] at h

/-- Any number of periods. -/
theorem norm_integral_periods_sub_le {F ψ : ℝ → ℂ} {P l : ℝ} (hP : 0 < P) (hF : Continuous F)
    (hF1 : ∀ t, ‖F t‖ ≤ 1) (hFP : Function.Periodic F P) (hψ : Continuous ψ)
    (hl : ∀ t r, ‖ψ t - ψ r‖ ≤ l * |t - r|) (hl0 : 0 ≤ l) (n : ℕ) :
    ‖(∫ t in (0 : ℝ)..n * P, F t * ψ t) -
      (P : ℂ)⁻¹ * (∫ t in (0 : ℝ)..n * P, ψ t) * ∫ t in (0 : ℝ)..P, F t‖ ≤ n * (l * P * P) := by
  have c1 : Continuous fun t => F t * ψ t := hF.mul hψ
  induction n with
  | zero => simp
  | succ n ih =>
    have h := norm_integral_period_sub_le hP hF hF1 hFP hψ hl hl0 (n * P)
    have e : ((n + 1 : ℕ) : ℝ) * P = n * P + P := by push_cast; ring
    rw [e, ← intervalIntegral.integral_add_adjacent_intervals
      (c1.intervalIntegrable 0 (n * P)) (c1.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals
      (hψ.intervalIntegrable 0 (n * P)) (hψ.intervalIntegrable _ _)]
    refine le_trans (le_of_eq ?_) ((norm_add_le_of_le ih h).trans (le_of_eq ?_))
    · congr 1; ring
    · push_cast; ring

/-- The slowly varying factor `exp (i c (1 - cos (ω t)))`. -/
noncomputable def bump (c ω t : ℝ) : ℂ := ph (c * (1 - Real.cos (ω * t)))

theorem continuous_bump (c ω : ℝ) : Continuous (bump c ω) :=
  continuous_ph.comp (by fun_prop)

theorem norm_bump_sub_le {c ω : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω) (t r : ℝ) :
    ‖bump c ω t - bump c ω r‖ ≤ c * ω * |t - r| := by
  refine (norm_ph_sub_le _ _).trans ?_
  have e : c * (1 - Real.cos (ω * t)) - c * (1 - Real.cos (ω * r)) =
      -(c * (Real.cos (ω * t) - Real.cos (ω * r))) := by ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg hc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  refine (abs_cos_sub_cos_le _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg hω]

/-- The mean of the factor over its period is `ρ exp (i c)` with `1 - c ^ 2 / 2 ≤ ρ ≤ 1`. -/
theorem exists_mean_bump (c : ℝ) {Q : ℝ} (hQ : 0 < Q) :
    ∃ ρ : ℝ, 1 - c ^ 2 / 2 ≤ ρ ∧ ρ ≤ 1 ∧
      (Q : ℂ)⁻¹ * ∫ t in (0 : ℝ)..Q, bump c (2 * Real.pi / Q) t = ρ * ph c := by
  set ω := 2 * Real.pi / Q with hω
  have hωQ : ω * (Q / 2) = Real.pi := by rw [hω]; field_simp
  set J := ∫ t in (0 : ℝ)..Q, Real.cos (c * Real.cos (ω * t)) with hJ
  have hcc : Continuous fun t => Real.cos (c * Real.cos (ω * t)) := by fun_prop
  have hsc : Continuous fun t => Real.sin (c * Real.cos (ω * t)) := by fun_prop
  have hsin : ∫ t in (0 : ℝ)..Q, Real.sin (c * Real.cos (ω * t)) = 0 := by
    have h1 : ∫ t in (Q / 2)..Q, Real.sin (c * Real.cos (ω * t)) =
        -∫ t in (0 : ℝ)..(Q / 2), Real.sin (c * Real.cos (ω * t)) := by
      have h := intervalIntegral.integral_comp_add_right (a := 0) (b := Q / 2)
        (fun t => Real.sin (c * Real.cos (ω * t))) (Q / 2)
      rw [zero_add, add_halves] at h
      rw [← h, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [mul_add, hωQ, Real.cos_add_pi, mul_neg, Real.sin_neg]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hsc.intervalIntegrable 0 (Q / 2)) (hsc.intervalIntegrable _ _), h1, add_neg_cancel]
  refine ⟨Q⁻¹ * J, ?_, ?_, ?_⟩
  · rw [le_inv_mul_iff₀ hQ]
    have h : ∫ _t in (0 : ℝ)..Q, (1 - c ^ 2 / 2) ≤ J := by
      refine intervalIntegral.integral_mono_on hQ.le (by simp) (hcc.intervalIntegrable _ _)
        fun t _ => ?_
      refine le_trans ?_ (Real.one_sub_sq_div_two_le_cos)
      have h1 := Real.cos_sq_le_one (ω * t)
      rw [mul_pow]
      nlinarith [sq_nonneg c]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    exact h
  · rw [inv_mul_le_iff₀ hQ, mul_one]
    have h : J ≤ ∫ _t in (0 : ℝ)..Q, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hQ.le (hcc.intervalIntegrable _ _) (by simp)
        fun t _ => Real.cos_le_one _
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h
    exact h
  · have e : ∀ t, bump c ω t = ph c * ((Real.cos (c * Real.cos (ω * t)) : ℂ) -
        (Real.sin (c * Real.cos (ω * t)) : ℂ) * Complex.I) := by
      intro t
      rw [bump, mul_sub, mul_one, sub_eq_add_neg, ph_add, ph_eq (-_), Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    have c1 : Continuous fun t => (Real.cos (c * Real.cos (ω * t)) : ℂ) :=
      Complex.continuous_ofReal.comp hcc
    have c2 : Continuous fun t => (Real.sin (c * Real.cos (ω * t)) : ℂ) * Complex.I :=
      (Complex.continuous_ofReal.comp hsc).mul continuous_const
    have h1 : ∫ t in (0 : ℝ)..Q, bump c ω t = ph c * (J : ℂ) := by
      rw [intervalIntegral.integral_congr fun t _ => e t, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
        intervalIntegral.integral_ofReal, hsin]
      simp [hJ]
    rw [h1]
    push_cast
    ring

end AlmostPeriodicCesaro

import LiebThirringSum.CircleVariance
import LiebThirringSum.Kinetic

/-!
# A two-level density below the combination of the localized bathtub and the variance bound

For a `1`-periodic density `ρ ≥ 0` with `N = ∫₀¹ ρ`, `Y = ∫₀¹ ρ²`, `X = ∫₀¹ ρ^{5/3}` and a
continuously differentiable partition `w₁² + w₂² = 1` with `w₁` of period `1`, write
`LB_w(ρ) = (π²/3) (∫₀¹ w₁² ρ)³ / (∫₀¹ w₁²)² - ∫₀¹ ρ (w₁'² + w₂'²)`.

* `halfStep hi lo`: the function equal to `hi` on `[0, 1/2)` and to `lo` on `[1/2, 1)` modulo `1`;
* `integral_halfStep_mul`: `∫₀¹ halfStep hi lo · h = hi ∫₀^{1/2} h + lo ∫_{1/2}^1 h`;
* `integral_sq_ge`: `2 t ∫ f - t² (b - a) ≤ ∫ f²`;
* `periodic_variation`: `4 (w y - w x)² ≤ ∫₀¹ w'²` for `x ≤ y ≤ x + 1` and `w` of period `1`;
* `periodic_abs_range`: the extreme values `μ ≤ |w| ≤ M` on a period with `4 (M - μ)² ≤ ∫₀¹ w'²`;
* `two_level_algebra`: the bound of the gain against the price of a partition;
* `twoLevel_bounds`: for `ρ = twoLevel` (`1/100` and `1/100000`) and every partition,
  `max (9 Y² N) (3 N² LB_w(ρ)) < K₃^cl X³`;
* `not_max_combination`: the law "every `1`-periodic `ρ ≥ 0` has a partition with
  `max (9 Y² N) (3 N² LB_w(ρ)) ≥ K₃^cl X³`" is false.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- The `1`-periodic two-level function: `hi` on `[0, 1/2)` and `lo` on `[1/2, 1)` modulo `1`. -/
noncomputable def halfStep (hi lo : ℝ) (x : ℝ) : ℝ := if Int.fract x < 1 / 2 then hi else lo

theorem halfStep_periodic (hi lo : ℝ) : Function.Periodic (halfStep hi lo) 1 := by
  intro x
  simp only [halfStep, Int.fract_add_one]

theorem comp_halfStep (g : ℝ → ℝ) (hi lo x : ℝ) :
    g (halfStep hi lo x) = halfStep (g hi) (g lo) x := by
  unfold halfStep
  split_ifs <;> rfl

/-- `∫₀¹ halfStep hi lo · h = hi ∫₀^{1/2} h + lo ∫_{1/2}^1 h` for continuous `h`. -/
theorem integral_halfStep_mul (hi lo : ℝ) {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ x in (0 : ℝ)..1, halfStep hi lo x * h x
      = (hi * ∫ x in (0 : ℝ)..(1 / 2), h x) + lo * ∫ x in (1 / 2 : ℝ)..1, h x := by
  have e1 : EqOn (fun x ↦ halfStep hi lo x * h x) (fun x ↦ hi * h x) (uIoo 0 (1 / 2)) := by
    intro x hx
    rw [uIoo_of_le (by norm_num)] at hx
    have hf : Int.fract x = x := Int.fract_eq_self.2 ⟨hx.1.le, by linarith [hx.2]⟩
    change halfStep hi lo x * h x = hi * h x
    rw [halfStep, hf, if_pos hx.2]
  have e2 : EqOn (fun x ↦ halfStep hi lo x * h x) (fun x ↦ lo * h x) (uIoo (1 / 2) 1) := by
    intro x hx
    rw [uIoo_of_le (by norm_num)] at hx
    have hf : Int.fract x = x := Int.fract_eq_self.2 ⟨by linarith [hx.1], hx.2⟩
    change halfStep hi lo x * h x = lo * h x
    rw [halfStep, hf, if_neg (not_lt.2 hx.1.le)]
  have i1 : IntervalIntegrable (fun x ↦ halfStep hi lo x * h x) volume 0 (1 / 2) :=
    (intervalIntegrable_congr_uIoo e1).2 ((continuous_const.mul hh).intervalIntegrable _ _)
  have i2 : IntervalIntegrable (fun x ↦ halfStep hi lo x * h x) volume (1 / 2) 1 :=
    (intervalIntegrable_congr_uIoo e2).2 ((continuous_const.mul hh).intervalIntegrable _ _)
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr_uIoo e1, intervalIntegral.integral_congr_uIoo e2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem integral_comp_halfStep (g : ℝ → ℝ) (hi lo : ℝ) :
    ∫ x in (0 : ℝ)..1, g (halfStep hi lo x) = g hi / 2 + g lo / 2 := by
  have h := integral_halfStep_mul (g hi) (g lo) (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at h
  have e : (fun x ↦ g (halfStep hi lo x)) = fun x ↦ halfStep (g hi) (g lo) x := by
    funext x
    exact comp_halfStep g hi lo x
  rw [e, h]
  ring

/-- `2 t ∫ₐᵇ f - t² (b - a) ≤ ∫ₐᵇ f²`, from `∫ₐᵇ (f - t)² ≥ 0`. -/
theorem integral_sq_ge {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    2 * t * (∫ x in a..b, f x) - t ^ 2 * (b - a) ≤ ∫ x in a..b, f x ^ 2 := by
  have h0 : 0 ≤ ∫ x in a..b, (f x - t) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
  have hc : Continuous fun x ↦ f x ^ 2 - 2 * t * f x := (hf.pow 2).sub (continuous_const.mul hf)
  have e : (fun x ↦ (f x - t) ^ 2) = fun x ↦ (f x ^ 2 - 2 * t * f x) + t ^ 2 := by
    funext x
    ring
  have hadd : ∫ x in a..b, ((f x ^ 2 - 2 * t * f x) + t ^ 2)
      = (∫ x in a..b, (f x ^ 2 - 2 * t * f x)) + ∫ x in a..b, t ^ 2 :=
    intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
  have hsub : ∫ x in a..b, (f x ^ 2 - 2 * t * f x)
      = (∫ x in a..b, f x ^ 2) - ∫ x in a..b, 2 * t * f x :=
    intervalIntegral.integral_sub ((hf.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul hf).intervalIntegrable _ _)
  have hmul : ∫ x in a..b, 2 * t * f x = 2 * t * ∫ x in a..b, f x :=
    intervalIntegral.integral_const_mul _ _
  have hconst : ∫ x in a..b, t ^ 2 = (b - a) * t ^ 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [e, hadd, hsub, hmul, hconst] at h0
  linarith

/-- `4 (w y - w x)² ≤ ∫₀¹ w'²` for a continuously differentiable `w` of period `1` and
`x ≤ y ≤ x + 1`. -/
theorem periodic_variation {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (hp : Function.Periodic w 1)
    {x y : ℝ} (hxy : x ≤ y) (hyx : y ≤ x + 1) :
    4 * (w y - w x) ^ 2 ≤ ∫ t in (0 : ℝ)..1, deriv w t ^ 2 := by
  obtain ⟨hd, hc⟩ := contDiff_one_iff_deriv.mp hw
  have hp2 : Function.Periodic (fun t ↦ deriv w t ^ 2) 1 := fun t ↦ by
    simp only [deriv_periodic hd hp t]
  have hper : ∫ t in x..x + 1, deriv w t ^ 2 = ∫ t in (0 : ℝ)..1, deriv w t ^ 2 := by
    have h := hp2.intervalIntegral_add_eq x 0
    rw [zero_add] at h
    exact h
  have hFTC : ∀ a b : ℝ, ∫ t in a..b, deriv w t = w b - w a := fun a b ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hd t).hasDerivAt)
      (hc.intervalIntegrable _ _)
  have h1 := integral_sq_ge hc hxy (2 * (w y - w x))
  have h2 := integral_sq_ge hc hyx (-2 * (w y - w x))
  rw [hFTC x y] at h1
  rw [hFTC y (x + 1), hp x] at h2
  have hsplit : (∫ t in x..y, deriv w t ^ 2) + ∫ t in y..x + 1, deriv w t ^ 2
      = ∫ t in x..x + 1, deriv w t ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hc.pow 2).intervalIntegrable x y) ((hc.pow 2).intervalIntegrable y (x + 1))
  rw [← hper, ← hsplit]
  nlinarith [h1, h2]

/-- The extreme values of `|w|` on a period and the price `4 (M - μ)² ≤ ∫₀¹ w'²`. -/
theorem periodic_abs_range {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (hp : Function.Periodic w 1) :
    ∃ M μ : ℝ, 0 ≤ μ ∧ μ ≤ M ∧ (∃ x₀, M = |w x₀|) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, μ ≤ |w x| ∧ |w x| ≤ M) ∧
      4 * (M - μ) ^ 2 ≤ ∫ t in (0 : ℝ)..1, deriv w t ^ 2 := by
  have hcont : Continuous fun x ↦ |w x| := hw.continuous.abs
  obtain ⟨a, ha, hamax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hcont.continuousOn
  obtain ⟨b, hb, hbmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hcont.continuousOn
  have hmax : ∀ x ∈ Icc (0 : ℝ) 1, |w x| ≤ |w a| := fun x hx ↦ isMaxOn_iff.1 hamax x hx
  have hmin : ∀ x ∈ Icc (0 : ℝ) 1, |w b| ≤ |w x| := fun x hx ↦ isMinOn_iff.1 hbmin x hx
  refine ⟨|w a|, |w b|, abs_nonneg _, hmin a ha, ⟨a, rfl⟩,
    fun x hx ↦ ⟨hmin x hx, hmax x hx⟩, ?_⟩
  have hdiff : (|w a| - |w b|) ^ 2 ≤ (w b - w a) ^ 2 := by
    have h1 : |w a| - |w b| ≤ |w a - w b| := abs_sub_abs_le_abs_sub _ _
    have h0 : 0 ≤ |w a| - |w b| := sub_nonneg.2 (hmin a ha)
    rw [← sq_abs (w b - w a), abs_sub_comm]
    exact pow_le_pow_left₀ h0 h1 2
  rcases le_total a b with hab | hba
  · have h := periodic_variation hw hp hab (by linarith [hb.2, ha.1])
    linarith
  · have h := periodic_variation hw hp (x := a) (y := b + 1) (by linarith [hb.1, ha.2])
      (by linarith)
    rw [hp b] at h
    linarith

/-- The gain of a partition against its price on the two-level density: for
`μ²/2 ≤ a, b ≤ M²/2`, `0 ≤ μ ≤ M ≤ 1` and `a + b > 0`,
`(π²/3) (a/100 + b/100000)³/(a + b)² - (4/100000)(M - μ)² ≤ 44/10⁸`. -/
theorem two_level_algebra {a b M μ : ℝ} (hμ : 0 ≤ μ) (hμM : μ ≤ M) (hM1 : M ≤ 1)
    (ha1 : μ ^ 2 / 2 ≤ a) (ha2 : a ≤ M ^ 2 / 2) (hb1 : μ ^ 2 / 2 ≤ b) (hb2 : b ≤ M ^ 2 / 2)
    (hA : 0 < a + b) :
    π ^ 2 / 3 * ((a / 100 + b / 100000) ^ 3 / (a + b) ^ 2) - 4 / 100000 * (M - μ) ^ 2
      ≤ 44 / 100000000 := by
  have hM0 : 0 ≤ M := hμ.trans hμM
  have he0 : 0 ≤ M - μ := sub_nonneg.2 hμM
  have h1M : 0 ≤ 1 - M := sub_nonneg.2 hM1
  have ha0 : 0 ≤ a := le_trans (by positivity) ha1
  have hb0 : 0 ≤ b := le_trans (by positivity) hb1
  have hMpos : 0 < M ^ 2 + μ ^ 2 := by nlinarith
  have hstepA : (a + b / 1000) * (M ^ 2 + μ ^ 2) ≤ (M ^ 2 + μ ^ 2 / 1000) * (a + b) := by
    nlinarith [mul_le_mul_of_nonneg_right hb1 (sq_nonneg M),
      mul_le_mul_of_nonneg_right ha2 (sq_nonneg μ)]
  have hstepB : M * (M ^ 2 + μ ^ 2 / 1000)
      ≤ (1001 / 2000 + 999 / 1000 * (M - μ)) * (M ^ 2 + μ ^ 2) := by
    nlinarith [mul_nonneg hMpos.le h1M, mul_nonneg he0 (mul_nonneg hM0 he0),
      mul_nonneg he0 (sq_nonneg μ)]
  have hMm : M * (a + b / 1000) ≤ (1001 / 2000 + 999 / 1000 * (M - μ)) * (a + b) := by
    have h1 : M * (a + b / 1000) * (M ^ 2 + μ ^ 2) ≤ M * (M ^ 2 + μ ^ 2 / 1000) * (a + b) := by
      have := mul_le_mul_of_nonneg_left hstepA hM0
      simpa only [mul_assoc] using this
    have h3 : M * (a + b / 1000) * (M ^ 2 + μ ^ 2)
        ≤ (1001 / 2000 + 999 / 1000 * (M - μ)) * (a + b) * (M ^ 2 + μ ^ 2) :=
      calc M * (a + b / 1000) * (M ^ 2 + μ ^ 2) ≤ M * (M ^ 2 + μ ^ 2 / 1000) * (a + b) := h1
        _ ≤ (1001 / 2000 + 999 / 1000 * (M - μ)) * (M ^ 2 + μ ^ 2) * (a + b) :=
          mul_le_mul_of_nonneg_right hstepB hA.le
        _ = (1001 / 2000 + 999 / 1000 * (M - μ)) * (a + b) * (M ^ 2 + μ ^ 2) := by ring
    exact le_of_mul_le_mul_right h3 hMpos
  set m := a / 100 + b / 100000 with hmdef
  set A := a + b with hAdef
  set N : ℝ := 1001 / 200000 with hNdef
  set β : ℝ := 999 / 100000 with hβdef
  have hm0 : 0 ≤ m := by positivity
  have hmM : m ≤ M ^ 2 * N := by
    simp only [hmdef, hNdef]
    linarith
  have hMs : M * (m / A) ≤ N + β * (M - μ) := by
    rw [← mul_div_assoc, div_le_iff₀ hA]
    simp only [hmdef, hNdef, hβdef]
    nlinarith [hMm]
  have hs0 : 0 ≤ m / A := div_nonneg hm0 hA.le
  have hcube : m ^ 3 / A ^ 2 ≤ N * (N + β * (M - μ)) ^ 2 := by
    have e : m ^ 3 / A ^ 2 = m * (m / A) ^ 2 := by
      field_simp
    rw [e]
    calc m * (m / A) ^ 2 ≤ M ^ 2 * N * (m / A) ^ 2 :=
          mul_le_mul_of_nonneg_right hmM (sq_nonneg _)
      _ = N * (M * (m / A)) ^ 2 := by ring
      _ ≤ N * (N + β * (M - μ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hM0 hs0) hMs 2) (by positivity)
  have hpi : π ^ 2 < 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hcube0 : 0 ≤ m ^ 3 / A ^ 2 := by positivity
  have hgain : π ^ 2 / 3 * (m ^ 3 / A ^ 2) ≤ 10 / 3 * (N * (N + β * (M - μ)) ^ 2) := by
    have := mul_le_mul_of_nonneg_right hpi.le hcube0
    nlinarith [this, hcube]
  have hquad : 10 / 3 * (N * (N + β * (M - μ)) ^ 2) - 4 / 100000 * (M - μ) ^ 2
      ≤ 44 / 100000000 := by
    simp only [hNdef, hβdef]
    nlinarith [sq_nonneg (M - μ - 333666333 / 15334000666)]
  linarith

/-- The two-level density `1/100` on `[0, 1/2)` and `1/100000` on `[1/2, 1)` modulo `1`. -/
noncomputable def twoLevel : ℝ → ℝ := halfStep (1 / 100) (1 / 100000)

theorem twoLevel_periodic : Function.Periodic twoLevel 1 := halfStep_periodic _ _

theorem twoLevel_nonneg (x : ℝ) : 0 ≤ twoLevel x := by
  simp only [twoLevel, halfStep]
  split_ifs <;> norm_num

theorem Kcl3_gt : (91 / 10 : ℝ) < Kcl3 := by
  have h6 : (0 : ℝ) ≤ 6 * Real.pi ^ 2 := by positivity
  have hy : ((6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3)) ^ 3 = (6 * Real.pi ^ 2) ^ 2 := by
    rw [← Real.rpow_mul_natCast h6]
    norm_num
  have hK0 : 0 < Kcl3 := by
    rw [Kcl3]
    positivity
  have hlo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : (9.8696 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hp4 : (97.4 : ℝ) < (Real.pi ^ 2) ^ 2 := by nlinarith
  refine lt_of_pow_lt_pow_left₀ 3 hK0.le ?_
  rw [Kcl3, mul_pow, hy]
  nlinarith

/-- On the two-level density, for every continuously differentiable partition
`w₁² + w₂² = 1` with `w₁` of period `1`: `max (9 Y² N) (3 N² LB_w(ρ)) < K₃^cl X³`. -/
theorem twoLevel_bounds (w₁ w₂ : ℝ → ℝ) (hw₁ : ContDiff ℝ 1 w₁) (hw₂ : ContDiff ℝ 1 w₂)
    (hp₁ : Function.Periodic w₁ 1) (hpart : ∀ x, w₁ x ^ 2 + w₂ x ^ 2 = 1) :
    max (9 * (∫ x in (0 : ℝ)..1, twoLevel x ^ 2) ^ 2 * ∫ x in (0 : ℝ)..1, twoLevel x)
        (3 * (∫ x in (0 : ℝ)..1, twoLevel x) ^ 2
          * (π ^ 2 / 3 * ((∫ x in (0 : ℝ)..1, w₁ x ^ 2 * twoLevel x) ^ 3
              / (∫ x in (0 : ℝ)..1, w₁ x ^ 2) ^ 2)
            - ∫ x in (0 : ℝ)..1, twoLevel x * (deriv w₁ x ^ 2 + deriv w₂ x ^ 2)))
      < Kcl3 * (∫ x in (0 : ℝ)..1, twoLevel x ^ ((5 : ℝ) / 3)) ^ 3 := by
  obtain ⟨hw₁d, hw₁c⟩ := contDiff_one_iff_deriv.mp hw₁
  obtain ⟨_, hw₂c⟩ := contDiff_one_iff_deriv.mp hw₂
  have hN : ∫ x in (0 : ℝ)..1, twoLevel x = 1001 / 200000 := by
    have h := integral_comp_halfStep (fun t ↦ t) (1 / 100) (1 / 100000)
    simp only [twoLevel]
    rw [h]
    norm_num
  have hY : ∫ x in (0 : ℝ)..1, twoLevel x ^ 2 = (1 / 100) ^ 2 / 2 + (1 / 100000) ^ 2 / 2 := by
    have h := integral_comp_halfStep (fun t ↦ t ^ 2) (1 / 100) (1 / 100000)
    simp only [twoLevel]
    rw [h]
  have hX : ∫ x in (0 : ℝ)..1, twoLevel x ^ ((5 : ℝ) / 3)
      = (1 / 100 : ℝ) ^ ((5 : ℝ) / 3) / 2 + (1 / 100000 : ℝ) ^ ((5 : ℝ) / 3) / 2 := by
    have h := integral_comp_halfStep (fun t ↦ t ^ ((5 : ℝ) / 3)) (1 / 100) (1 / 100000)
    simp only [twoLevel]
    rw [h]
  have hX3 : (1 / 100 : ℝ) ^ 5 / 8 ≤ (∫ x in (0 : ℝ)..1, twoLevel x ^ ((5 : ℝ) / 3)) ^ 3 := by
    rw [hX]
    have hc : ((1 / 100 : ℝ) ^ ((5 : ℝ) / 3)) ^ 3 = (1 / 100) ^ 5 := by
      rw [← Real.rpow_mul_natCast (by norm_num)]
      norm_num
    have hl : 0 ≤ (1 / 100000 : ℝ) ^ ((5 : ℝ) / 3) := by positivity
    have hh : 0 ≤ (1 / 100 : ℝ) ^ ((5 : ℝ) / 3) / 2 := by positivity
    calc (1 / 100 : ℝ) ^ 5 / 8 = ((1 / 100 : ℝ) ^ ((5 : ℝ) / 3) / 2) ^ 3 := by
          rw [div_pow ((1 / 100 : ℝ) ^ ((5 : ℝ) / 3)) 2 3, hc]
          norm_num
      _ ≤ _ := pow_le_pow_left₀ hh (by linarith) 3
  have hK0 : 0 < Kcl3 := lt_trans (by norm_num) Kcl3_gt
  have hRHS : 91 / 10 * ((1 / 100 : ℝ) ^ 5 / 8)
      ≤ Kcl3 * (∫ x in (0 : ℝ)..1, twoLevel x ^ ((5 : ℝ) / 3)) ^ 3 :=
    mul_le_mul Kcl3_gt.le hX3 (by positivity) hK0.le
  rw [hN, hY]
  refine max_lt ?_ ?_
  · refine lt_of_lt_of_le ?_ hRHS
    norm_num
  · refine lt_of_le_of_lt ?_ (lt_of_lt_of_le (by norm_num : (3 * (1001 / 200000 : ℝ) ^ 2
      * (44 / 100000000)) < 91 / 10 * ((1 / 100 : ℝ) ^ 5 / 8)) hRHS)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    obtain ⟨M, μ, hμ, hμM, ⟨x₀, hx₀⟩, hrange, hvar⟩ := periodic_abs_range hw₁ hp₁
    have hM1 : M ≤ 1 := by
      have h1 : w₁ x₀ ^ 2 ≤ 1 := by nlinarith [hpart x₀, sq_nonneg (w₂ x₀)]
      rw [hx₀]
      nlinarith [sq_abs (w₁ x₀), abs_nonneg (w₁ x₀)]
    have hsq : ∀ x ∈ Icc (0 : ℝ) 1, μ ^ 2 ≤ w₁ x ^ 2 ∧ w₁ x ^ 2 ≤ M ^ 2 := by
      intro x hx
      obtain ⟨h1, h2⟩ := hrange x hx
      rw [← sq_abs (w₁ x)]
      exact ⟨pow_le_pow_left₀ hμ h1 2, pow_le_pow_left₀ (abs_nonneg _) h2 2⟩
    have hw2c : Continuous fun x ↦ w₁ x ^ 2 := hw₁d.continuous.pow 2
    set a := ∫ x in (0 : ℝ)..(1 / 2), w₁ x ^ 2 with hadef
    set b := ∫ x in (1 / 2 : ℝ)..1, w₁ x ^ 2 with hbdef
    have hbound : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ 1 → t - s = 1 / 2 →
        μ ^ 2 / 2 ≤ ∫ x in s..t, w₁ x ^ 2 ∧ ∫ x in s..t, w₁ x ^ 2 ≤ M ^ 2 / 2 := by
      intro s t hs hst ht hlen
      have hsub : ∀ x ∈ Icc s t, x ∈ Icc (0 : ℝ) 1 := fun x hx ↦ ⟨hs.trans hx.1, hx.2.trans ht⟩
      constructor
      · have : ∫ x in s..t, μ ^ 2 ≤ ∫ x in s..t, w₁ x ^ 2 :=
          intervalIntegral.integral_mono_on hst
            (continuous_const.intervalIntegrable s t) (hw2c.intervalIntegrable s t)
            (fun x hx ↦ (hsq x (hsub x hx)).1)
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at this
        linarith
      · have : ∫ x in s..t, w₁ x ^ 2 ≤ ∫ x in s..t, M ^ 2 :=
          intervalIntegral.integral_mono_on hst
            (hw2c.intervalIntegrable s t) (continuous_const.intervalIntegrable s t)
            (fun x hx ↦ (hsq x (hsub x hx)).2)
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at this
        linarith
    obtain ⟨ha1, ha2⟩ := hbound (s := 0) (t := 1 / 2) (le_refl 0) (by norm_num) (by norm_num)
      (by norm_num)
    obtain ⟨hb1, hb2⟩ := hbound (s := 1 / 2) (t := 1) (by norm_num) (by norm_num) (le_refl 1)
      (by norm_num)
    have hA : ∫ x in (0 : ℝ)..1, w₁ x ^ 2 = a + b :=
      (intervalIntegral.integral_add_adjacent_intervals (hw2c.intervalIntegrable _ _)
        (hw2c.intervalIntegrable _ _)).symm
    have hm : ∫ x in (0 : ℝ)..1, w₁ x ^ 2 * twoLevel x = a / 100 + b / 100000 := by
      have e : (fun x ↦ w₁ x ^ 2 * twoLevel x)
          = fun x ↦ halfStep (1 / 100) (1 / 100000) x * w₁ x ^ 2 := by
        funext x
        simp only [twoLevel]
        ring
      rw [e, integral_halfStep_mul _ _ hw2c]
      ring
    have hd2c : Continuous fun x ↦ deriv w₁ x ^ 2 := hw₁c.pow 2
    have hhc : Continuous fun x ↦ deriv w₁ x ^ 2 + deriv w₂ x ^ 2 := hd2c.add (hw₂c.pow 2)
    have hcost : 4 / 100000 * (M - μ) ^ 2
        ≤ ∫ x in (0 : ℝ)..1, twoLevel x * (deriv w₁ x ^ 2 + deriv w₂ x ^ 2) := by
      have e : (fun x ↦ twoLevel x * (deriv w₁ x ^ 2 + deriv w₂ x ^ 2))
          = fun x ↦ halfStep (1 / 100) (1 / 100000) x * (deriv w₁ x ^ 2 + deriv w₂ x ^ 2) := by
        funext x
        simp only [twoLevel]
      rw [e, integral_halfStep_mul _ _ hhc]
      have m1 : ∫ x in (0 : ℝ)..(1 / 2), deriv w₁ x ^ 2
          ≤ ∫ x in (0 : ℝ)..(1 / 2), (deriv w₁ x ^ 2 + deriv w₂ x ^ 2) :=
        intervalIntegral.integral_mono_on (by norm_num) (hd2c.intervalIntegrable _ _)
          (hhc.intervalIntegrable _ _) fun x _ ↦ le_add_of_nonneg_right (sq_nonneg _)
      have m2 : ∫ x in (1 / 2 : ℝ)..1, deriv w₁ x ^ 2
          ≤ ∫ x in (1 / 2 : ℝ)..1, (deriv w₁ x ^ 2 + deriv w₂ x ^ 2) :=
        intervalIntegral.integral_mono_on (by norm_num) (hd2c.intervalIntegrable _ _)
          (hhc.intervalIntegrable _ _) fun x _ ↦ le_add_of_nonneg_right (sq_nonneg _)
      have n1 : 0 ≤ ∫ x in (0 : ℝ)..(1 / 2), deriv w₁ x ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ sq_nonneg _
      have hs : (∫ x in (0 : ℝ)..(1 / 2), deriv w₁ x ^ 2) + ∫ x in (1 / 2 : ℝ)..1, deriv w₁ x ^ 2
          = ∫ x in (0 : ℝ)..1, deriv w₁ x ^ 2 :=
        intervalIntegral.integral_add_adjacent_intervals
          (hd2c.intervalIntegrable 0 (1 / 2)) (hd2c.intervalIntegrable (1 / 2) 1)
      linarith
    rw [hA, hm]
    have hμ2 : 0 ≤ μ ^ 2 := sq_nonneg μ
    rcases eq_or_lt_of_le (show 0 ≤ a + b by linarith) with h0 | hpos
    · rw [← h0, zero_pow two_ne_zero, div_zero, mul_zero, zero_sub]
      have : 0 ≤ 4 / 100000 * (M - μ) ^ 2 := by positivity
      linarith
    · have := two_level_algebra hμ hμM hM1 ha1 ha2 hb1 hb2 hpos
      linarith

/-- The combination law "every `1`-periodic `ρ ≥ 0` has a continuously differentiable
`1`-periodic partition with `max (9 Y² N) (3 N² LB_w(ρ)) ≥ K₃^cl X³`" is false. -/
theorem not_max_combination :
    ¬ ∀ ρ : ℝ → ℝ, Function.Periodic ρ 1 → (∀ x, 0 ≤ ρ x) →
      ∃ w₁ w₂ : ℝ → ℝ, ContDiff ℝ 1 w₁ ∧ ContDiff ℝ 1 w₂ ∧ Function.Periodic w₁ 1 ∧
        Function.Periodic w₂ 1 ∧ (∀ x, w₁ x ^ 2 + w₂ x ^ 2 = 1) ∧
        Kcl3 * (∫ x in (0 : ℝ)..1, ρ x ^ ((5 : ℝ) / 3)) ^ 3
          ≤ max (9 * (∫ x in (0 : ℝ)..1, ρ x ^ 2) ^ 2 * ∫ x in (0 : ℝ)..1, ρ x)
            (3 * (∫ x in (0 : ℝ)..1, ρ x) ^ 2
              * (π ^ 2 / 3 * ((∫ x in (0 : ℝ)..1, w₁ x ^ 2 * ρ x) ^ 3
                  / (∫ x in (0 : ℝ)..1, w₁ x ^ 2) ^ 2)
                - ∫ x in (0 : ℝ)..1, ρ x * (deriv w₁ x ^ 2 + deriv w₂ x ^ 2))) := by
  intro h
  obtain ⟨w₁, w₂, h1, h2, hp1, -, hpart, hle⟩ := h twoLevel twoLevel_periodic twoLevel_nonneg
  exact (not_le.2 (twoLevel_bounds w₁ w₂ h1 h2 hp1 hpart)) hle

end LiebThirringSum

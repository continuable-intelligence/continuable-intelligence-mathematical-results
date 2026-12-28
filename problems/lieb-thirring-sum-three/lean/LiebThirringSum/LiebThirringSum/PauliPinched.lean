import LiebThirringSum.TrapezoidWave

/-!
# The Pauli combination is false on the trapezoid wave

The Pauli form of the localized bound charges each piece `w_i` of a partition
`w₁² + w₂² = 1` with a level `h_i ≥ 0` below `ρ` where `w_i ≠ 0` (the best level is the infimum
of `ρ` on the support of `w_i`):
`LB^P_w(ρ) = (π²/3) (h₁² ∫ w₁² ρ + h₂² ∫ w₂² ρ) - ∫ ρ (w₁'² + w₂'²)`.

* `dirichlet_parabola`: the Dirichlet inequality `2 α ∫ₐᵇ f² ≤ ∫ₐᵇ f'²` for `f(a) = f(b) = 0` and
  `α (b - a)² < 4`, by the Picone identity with the parabola `u = 1 - α (x - c)²`;
* `level_deriv_sq_le`: `h w'² ≤ ρ w'²` when `w = 0` where `ρ < h`;
* `level_gain_le`: `(h² - lo²) w² ρ ≤ (hi⁴ - lo⁴) h w²` at a point with `ρ ≤ hi²`;
* `pauli_piece`: a piece with a level above the bottom value `lo²` of `ρ` pays its extra gain;
* `pauli_pinched_le`: `LB^P_w(ρ) ≤ (π²/3) lo⁴ ∫₀¹ ρ` for every partition and levels, when `ρ = lo²`
  on an interval of length `1 - L` and `π² (hi⁴ - lo⁴) L² < 24`;
* `PauliCombination`, `not_pauliCombination`: at the trapezoid wave the `3/2` branch and the Pauli
  branch `3 N² (∫ φ'² + LB^P_w(φ²))` stay below `K₃^cl X³` for every partition.
-/

open MeasureTheory Set Real Filter Topology

namespace LiebThirringSum

/-- The Dirichlet inequality by the Picone identity with the parabola `u = 1 - α (x - c)²`,
`2 c = a + b`: for continuously differentiable `f` with `f a = f b = 0` and `α (b - a)² < 4`,
`2 α ∫ₐᵇ f² ≤ ∫ₐᵇ f'²`. -/
theorem dirichlet_parabola {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a b α : ℝ} (hab : a ≤ b)
    (ha : f a = 0) (hb : f b = 0) (hα : 0 ≤ α) (hαL : α * (b - a) ^ 2 < 4) :
    2 * α * ∫ x in a..b, f x ^ 2 ≤ ∫ x in a..b, deriv f x ^ 2 := by
  obtain ⟨hd, hc⟩ := contDiff_one_iff_deriv.mp hf
  obtain ⟨c, hc2⟩ : ∃ c : ℝ, 2 * c = a + b := ⟨(a + b) / 2, by ring⟩
  have hupos : ∀ x ∈ uIcc a b, 0 < 1 - α * (x - c) ^ 2 := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have h1 : 4 * (x - c) ^ 2 ≤ (b - a) ^ 2 := by
      have e : 4 * (x - c) ^ 2 = (2 * x - a - b) ^ 2 := by
        rw [show 2 * x - a - b = 2 * (x - c) by linarith]
        ring
      rw [e]
      nlinarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]
  have hule : ∀ x, 1 - α * (x - c) ^ 2 ≤ 1 := fun x ↦ by
    nlinarith [mul_nonneg hα (sq_nonneg (x - c))]
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun x ↦ -2 * α * (x - c) * f x ^ 2 / (1 - α * (x - c) ^ 2))
        (deriv f x ^ 2 - 2 * α * f x ^ 2 / (1 - α * (x - c) ^ 2)
          - (deriv f x + 2 * α * (x - c) * f x / (1 - α * (x - c) ^ 2)) ^ 2) x := by
    intro x hx
    have hux := (hupos x hx).ne'
    have hl : HasDerivAt (fun x ↦ -2 * α * (x - c)) (-2 * α * 1) x :=
      ((hasDerivAt_id' x).sub_const c).const_mul (-2 * α)
    have hf2 := (hd x).hasDerivAt.fun_pow 2
    have hu := ((((hasDerivAt_id' x).sub_const c).fun_pow 2).const_mul α).const_sub 1
    refine ((hl.mul hf2).div hu hux).congr_deriv ?_
    norm_num
    field_simp
    ring
  have cu : ContinuousOn (fun x ↦ 1 - α * (x - c) ^ 2) (uIcc a b) :=
    (by fun_prop : Continuous fun x : ℝ ↦ 1 - α * (x - c) ^ 2).continuousOn
  have cF2 : ContinuousOn (fun x ↦ 2 * α * f x ^ 2 / (1 - α * (x - c) ^ 2)) (uIcc a b) :=
    (continuous_const.mul (hd.continuous.pow 2)).continuousOn.div cu
      fun x hx ↦ (hupos x hx).ne'
  have cQ : ContinuousOn (fun x ↦ 2 * α * (x - c) * f x / (1 - α * (x - c) ^ 2)) (uIcc a b) :=
    ((by fun_prop : Continuous fun x : ℝ ↦ 2 * α * (x - c)).mul hd.continuous).continuousOn.div cu
      fun x hx ↦ (hupos x hx).ne'
  have cF3 : ContinuousOn
      (fun x ↦ (deriv f x + 2 * α * (x - c) * f x / (1 - α * (x - c) ^ 2)) ^ 2) (uIcc a b) :=
    (hc.continuousOn.add cQ).pow 2
  have iF1 : IntervalIntegrable (fun x ↦ deriv f x ^ 2) volume a b :=
    (hc.pow 2).intervalIntegrable _ _
  have iF2 := cF2.intervalIntegrable (μ := volume)
  have iF3 := cF3.intervalIntegrable (μ := volume)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((iF1.sub iF2).sub iF3)
  rw [intervalIntegral.integral_sub (iF1.sub iF2) iF3, intervalIntegral.integral_sub iF1 iF2]
    at hFTC
  simp only [ha, hb, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_div, sub_self] at hFTC
  have h3 : 0 ≤ ∫ x in a..b, (deriv f x + 2 * α * (x - c) * f x / (1 - α * (x - c) ^ 2)) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
  have h2 : ∫ x in a..b, 2 * α * f x ^ 2
      ≤ ∫ x in a..b, 2 * α * f x ^ 2 / (1 - α * (x - c) ^ 2) :=
    intervalIntegral.integral_mono_on hab
      ((continuous_const.mul (hd.continuous.pow 2)).intervalIntegrable _ _) iF2 fun x hx ↦ by
        have hu := hupos x (by rw [uIcc_of_le hab]; exact hx)
        rw [le_div_iff₀ hu]
        exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg zero_le_two hα) (sq_nonneg _))
          (hule x)
  rw [intervalIntegral.integral_const_mul] at h2
  linarith

/-- Where `w` vanishes on `{ρ < h}`, `h w'² ≤ ρ w'²` at every point. -/
theorem level_deriv_sq_le {ρ w : ℝ → ℝ} {h : ℝ} (hρ : Continuous ρ)
    (hsupp : ∀ x, w x ≠ 0 → h ≤ ρ x) (x : ℝ) : h * deriv w x ^ 2 ≤ ρ x * deriv w x ^ 2 := by
  by_cases hx : h ≤ ρ x
  · exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  · replace hx := lt_of_not_ge hx
    have hev : ∀ᶠ y in 𝓝 x, ρ y < h := hρ.continuousAt.eventually_lt continuousAt_const hx
    have hw0 : w =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := hev.mono fun y hy ↦ by
      by_contra hne
      exact absurd (hsupp y hne) (not_le.2 hy)
    rw [hw0.deriv_eq, deriv_const]
    simp

/-- At a point with `ρ ≤ hi²`, where `w ≠ 0` forces `h ≤ ρ` and `lo² ≤ h`:
`(h² - lo⁴) w² ρ ≤ (hi⁴ - lo⁴) h w²`. -/
theorem level_gain_le {ρx wx lo2 hi2 h : ℝ} (hlo0 : 0 ≤ lo2) (hlh : lo2 ≤ h) (hhi : ρx ≤ hi2)
    (hsupp : wx ≠ 0 → h ≤ ρx) :
    (h ^ 2 - lo2 ^ 2) * (wx ^ 2 * ρx) ≤ (hi2 ^ 2 - lo2 ^ 2) * h * wx ^ 2 := by
  by_cases hw : wx = 0
  · simp [hw]
  · have h1 := hsupp hw
    have hh0 : 0 ≤ h := hlo0.trans hlh
    have hhih : h ≤ hi2 := h1.trans hhi
    have hk : 0 ≤ h ^ 2 - lo2 ^ 2 := by nlinarith
    have e1 : (h ^ 2 - lo2 ^ 2) * ρx ≤ (h ^ 2 - lo2 ^ 2) * hi2 := mul_le_mul_of_nonneg_left hhi hk
    have e2 : (h ^ 2 - lo2 ^ 2) * hi2 ≤ (hi2 ^ 2 - lo2 ^ 2) * h := by
      nlinarith [mul_nonneg (sub_nonneg.2 hhih)
        (add_nonneg (mul_nonneg hh0 (hh0.trans hhih)) (sq_nonneg lo2))]
    have e3 := mul_le_mul_of_nonneg_right (e1.trans e2) (sq_nonneg wx)
    linarith

/-- A piece with a level `h > lo²` pays its extra gain: if `ρ = lo²` on `[b, a + 1]`,
`ρ ≤ hi²`, `w = 0` where `ρ < h` and `π² (hi⁴ - lo⁴) (b - a)² < 24`, then
`(π²/3) (h² - lo⁴) ∫₀¹ w² ρ ≤ ∫₀¹ ρ w'²`. -/
theorem pauli_piece {ρ w : ℝ → ℝ} {lo2 hi2 h a b : ℝ} (hρ : Continuous ρ)
    (hρp : Function.Periodic ρ 1) (hρ0 : ∀ x, 0 ≤ ρ x) (hhi : ∀ x, ρ x ≤ hi2)
    (hw : ContDiff ℝ 1 w) (hwp : Function.Periodic w 1) (hab : a ≤ b) (hb1 : b ≤ a + 1)
    (hbot : ∀ x ∈ Icc b (a + 1), ρ x = lo2) (hlo0 : 0 ≤ lo2) (hlh : lo2 < h)
    (hsupp : ∀ x, w x ≠ 0 → h ≤ ρ x)
    (hcond : π ^ 2 * (hi2 ^ 2 - lo2 ^ 2) * (b - a) ^ 2 < 24) :
    π ^ 2 / 3 * (h ^ 2 - lo2 ^ 2) * (∫ x in (0 : ℝ)..1, w x ^ 2 * ρ x)
      ≤ ∫ x in (0 : ℝ)..1, ρ x * deriv w x ^ 2 := by
  obtain ⟨hd, hc⟩ := contDiff_one_iff_deriv.mp hw
  have hw0 : ∀ x ∈ Icc b (a + 1), w x = 0 := by
    intro x hx
    by_contra hne
    have h1 := hsupp x hne
    rw [hbot x hx] at h1
    linarith
  have hwa : w a = 0 := by
    rw [← hwp a]
    exact hw0 (a + 1) ⟨hb1, le_rfl⟩
  have hwb : w b = 0 := hw0 b ⟨le_rfl, hb1⟩
  have hlohi : lo2 ≤ hi2 := by
    have h1 := hhi b
    rwa [hbot b ⟨le_rfl, hb1⟩] at h1
  have hh0 : 0 ≤ h := hlo0.trans hlh.le
  have cg : Continuous fun x ↦ w x ^ 2 * ρ x := (hd.continuous.pow 2).mul hρ
  have cp : Continuous fun x ↦ ρ x * deriv w x ^ 2 := hρ.mul (hc.pow 2)
  have hp1 : Function.Periodic (fun x ↦ w x ^ 2 * ρ x) 1 := fun x ↦ by
    simp only [hwp x, hρp x]
  have hp2 : Function.Periodic (fun x ↦ ρ x * deriv w x ^ 2) 1 := fun x ↦ by
    simp only [hρp x, deriv_periodic hd hwp x]
  have e1 : ∫ x in (0 : ℝ)..1, w x ^ 2 * ρ x
      = (∫ x in a..b, w x ^ 2 * ρ x) + ∫ x in b..a + 1, w x ^ 2 * ρ x := by
    have h1 := hp1.intervalIntegral_add_eq a 0
    rw [zero_add] at h1
    rw [← h1, intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable _ _)
      (cg.intervalIntegrable _ _)]
  have e2 : ∫ x in (0 : ℝ)..1, ρ x * deriv w x ^ 2
      = (∫ x in a..b, ρ x * deriv w x ^ 2) + ∫ x in b..a + 1, ρ x * deriv w x ^ 2 := by
    have h1 := hp2.intervalIntegral_add_eq a 0
    rw [zero_add] at h1
    rw [← h1, intervalIntegral.integral_add_adjacent_intervals (cp.intervalIntegrable _ _)
      (cp.intervalIntegrable _ _)]
  have z1 : ∫ x in b..a + 1, w x ^ 2 * ρ x = 0 := by
    have h1 : EqOn (fun x ↦ w x ^ 2 * ρ x) (fun _ ↦ (0 : ℝ)) (uIcc b (a + 1)) := by
      intro x hx
      rw [uIcc_of_le hb1] at hx
      simp only [hw0 x hx]
      ring
    rw [intervalIntegral.integral_congr h1]
    simp
  have z2 : 0 ≤ ∫ x in b..a + 1, ρ x * deriv w x ^ 2 :=
    intervalIntegral.integral_nonneg hb1 fun x _ ↦ mul_nonneg (hρ0 x) (sq_nonneg _)
  have g1 : ∫ x in a..b, (h ^ 2 - lo2 ^ 2) * (w x ^ 2 * ρ x)
      ≤ ∫ x in a..b, (hi2 ^ 2 - lo2 ^ 2) * h * w x ^ 2 :=
    intervalIntegral.integral_mono_on hab ((cg.intervalIntegrable _ _).const_mul _)
      ((continuous_const.mul (hd.continuous.pow 2)).intervalIntegrable _ _) fun x _ ↦
        level_gain_le hlo0 hlh.le (hhi x) (hsupp x)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at g1
  have hκ : 0 ≤ hi2 ^ 2 - lo2 ^ 2 := by nlinarith
  have hα : 0 ≤ π ^ 2 * (hi2 ^ 2 - lo2 ^ 2) / 6 := by positivity
  have hαL : π ^ 2 * (hi2 ^ 2 - lo2 ^ 2) / 6 * (b - a) ^ 2 < 4 := by
    have h1 : π ^ 2 * (hi2 ^ 2 - lo2 ^ 2) / 6 * (b - a) ^ 2
        = π ^ 2 * (hi2 ^ 2 - lo2 ^ 2) * (b - a) ^ 2 / 6 := by ring
    rw [h1]
    linarith
  have dir := dirichlet_parabola hw hab hwa hwb hα hαL
  have lw : h * ∫ x in a..b, deriv w x ^ 2 ≤ ∫ x in a..b, ρ x * deriv w x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab (((hc.pow 2).intervalIntegrable _ _).const_mul _)
      (cp.intervalIntegrable _ _) fun x _ ↦ level_deriv_sq_le hρ hsupp x
  have dir' := mul_le_mul_of_nonneg_left dir hh0
  have g1' := mul_le_mul_of_nonneg_left g1 (by positivity : (0 : ℝ) ≤ π ^ 2 / 3)
  rw [e1, e2, z1]
  nlinarith

/-- No partition beats the trivial one in the Pauli form: if `ρ` is continuous, `1`-periodic,
`0 ≤ ρ ≤ hi²`, `ρ = lo²` on `[b, a + 1]` and `π² (hi⁴ - lo⁴) (b - a)² < 24`, then for every
continuously differentiable partition `w₁² + w₂² = 1` of period `1` and levels `h_i ≥ 0` with
`h_i ≤ ρ` where `w_i ≠ 0`,
`(π²/3) (h₁² ∫₀¹ w₁² ρ + h₂² ∫₀¹ w₂² ρ) - ∫₀¹ ρ (w₁'² + w₂'²) ≤ (π²/3) lo⁴ ∫₀¹ ρ`. -/
theorem pauli_pinched_le {ρ w₁ w₂ : ℝ → ℝ} {lo2 hi2 h₁ h₂ a b : ℝ} (hρ : Continuous ρ)
    (hρp : Function.Periodic ρ 1) (hρ0 : ∀ x, 0 ≤ ρ x) (hhi : ∀ x, ρ x ≤ hi2)
    (hab : a ≤ b) (hb1 : b ≤ a + 1) (hbot : ∀ x ∈ Icc b (a + 1), ρ x = lo2) (hlo0 : 0 ≤ lo2)
    (hcond : π ^ 2 * (hi2 ^ 2 - lo2 ^ 2) * (b - a) ^ 2 < 24)
    (hw₁ : ContDiff ℝ 1 w₁) (hw₂ : ContDiff ℝ 1 w₂)
    (hp₁ : Function.Periodic w₁ 1) (hp₂ : Function.Periodic w₂ 1)
    (hpart : ∀ x, w₁ x ^ 2 + w₂ x ^ 2 = 1) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (hs₁ : ∀ x, w₁ x ≠ 0 → h₁ ≤ ρ x) (hs₂ : ∀ x, w₂ x ≠ 0 → h₂ ≤ ρ x) :
    π ^ 2 / 3 * (h₁ ^ 2 * (∫ x in (0 : ℝ)..1, w₁ x ^ 2 * ρ x)
        + h₂ ^ 2 * ∫ x in (0 : ℝ)..1, w₂ x ^ 2 * ρ x)
      - ∫ x in (0 : ℝ)..1, ρ x * (deriv w₁ x ^ 2 + deriv w₂ x ^ 2)
      ≤ π ^ 2 / 3 * lo2 ^ 2 * ∫ x in (0 : ℝ)..1, ρ x := by
  obtain ⟨hd₁, hc₁⟩ := contDiff_one_iff_deriv.mp hw₁
  obtain ⟨hd₂, hc₂⟩ := contDiff_one_iff_deriv.mp hw₂
  have i01 : (0 : ℝ) ≤ 1 := zero_le_one
  have c1 : Continuous fun x ↦ w₁ x ^ 2 * ρ x := (hd₁.continuous.pow 2).mul hρ
  have c2 : Continuous fun x ↦ w₂ x ^ 2 * ρ x := (hd₂.continuous.pow 2).mul hρ
  have d1 : Continuous fun x ↦ ρ x * deriv w₁ x ^ 2 := hρ.mul (hc₁.pow 2)
  have d2 : Continuous fun x ↦ ρ x * deriv w₂ x ^ 2 := hρ.mul (hc₂.pow 2)
  have hN : (∫ x in (0 : ℝ)..1, w₁ x ^ 2 * ρ x) + (∫ x in (0 : ℝ)..1, w₂ x ^ 2 * ρ x)
      = ∫ x in (0 : ℝ)..1, ρ x := by
    rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    linear_combination ρ x * hpart x
  have hP : ∫ x in (0 : ℝ)..1, ρ x * (deriv w₁ x ^ 2 + deriv w₂ x ^ 2)
      = (∫ x in (0 : ℝ)..1, ρ x * deriv w₁ x ^ 2) + ∫ x in (0 : ℝ)..1, ρ x * deriv w₂ x ^ 2 := by
    rw [← intervalIntegral.integral_add (d1.intervalIntegrable _ _) (d2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  have m1 : 0 ≤ ∫ x in (0 : ℝ)..1, w₁ x ^ 2 * ρ x :=
    intervalIntegral.integral_nonneg i01 fun x _ ↦ mul_nonneg (sq_nonneg _) (hρ0 x)
  have m2 : 0 ≤ ∫ x in (0 : ℝ)..1, w₂ x ^ 2 * ρ x :=
    intervalIntegral.integral_nonneg i01 fun x _ ↦ mul_nonneg (sq_nonneg _) (hρ0 x)
  have p1 : 0 ≤ ∫ x in (0 : ℝ)..1, ρ x * deriv w₁ x ^ 2 :=
    intervalIntegral.integral_nonneg i01 fun x _ ↦ mul_nonneg (hρ0 x) (sq_nonneg _)
  have p2 : 0 ≤ ∫ x in (0 : ℝ)..1, ρ x * deriv w₂ x ^ 2 :=
    intervalIntegral.integral_nonneg i01 fun x _ ↦ mul_nonneg (hρ0 x) (sq_nonneg _)
  have hπ : (0 : ℝ) ≤ π ^ 2 / 3 := by positivity
  have hb : b ∈ Icc b (a + 1) := ⟨le_rfl, hb1⟩
  rw [hP, ← hN]
  rcases lt_or_ge lo2 h₁ with h1 | h1
  · have piece := pauli_piece hρ hρp hρ0 hhi hw₁ hp₁ hab hb1 hbot hlo0 h1 hs₁ hcond
    have hw1b : w₁ b = 0 := by
      by_contra hne
      have h3 := hs₁ b hne
      rw [hbot b hb] at h3
      linarith
    have hw2b : w₂ b ≠ 0 := by
      intro h0
      have h3 := hpart b
      rw [hw1b, h0] at h3
      norm_num at h3
    have h2le : h₂ ≤ lo2 := by
      have h3 := hs₂ b hw2b
      rwa [hbot b hb] at h3
    have k2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh₂ h2le 2) m2) hπ
    nlinarith
  · have k1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh₁ h1 2) m1) hπ
    rcases lt_or_ge lo2 h₂ with h2 | h2
    · have piece := pauli_piece hρ hρp hρ0 hhi hw₂ hp₂ hab hb1 hbot hlo0 h2 hs₂ hcond
      nlinarith
    · have k2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh₂ h2 2) m2) hπ
      nlinarith

/-- The Pauli combination: every `1`-periodic `φ ≥ 0` with `φ b - φ a = ∫ₐᵇ φ'` and `φ'²`
integrable on a period has a continuously differentiable partition `w₁² + w₂² = 1` of period `1`
and levels `h_i ≥ 0` with `h_i ≤ φ²` where `w_i ≠ 0` such that
`K₃^cl X³ ≤ max (9 Y² N) (3 N² (∫₀¹ φ'² + LB^P_w(φ²)))`. -/
def PauliCombination : Prop :=
  ∀ φ φ' : ℝ → ℝ, Function.Periodic φ 1 → (∀ x, 0 ≤ φ x) →
    (∀ a b, IntervalIntegrable φ' volume a b) → IntervalIntegrable (fun x ↦ φ' x ^ 2) volume 0 1 →
    (∀ a b, φ b - φ a = ∫ x in a..b, φ' x) →
    ∃ w₁ w₂ : ℝ → ℝ, ∃ h₁ h₂ : ℝ, ContDiff ℝ 1 w₁ ∧ ContDiff ℝ 1 w₂ ∧ Function.Periodic w₁ 1 ∧
      Function.Periodic w₂ 1 ∧ (∀ x, w₁ x ^ 2 + w₂ x ^ 2 = 1) ∧ 0 ≤ h₁ ∧ 0 ≤ h₂ ∧
      (∀ x, w₁ x ≠ 0 → h₁ ≤ φ x ^ 2) ∧ (∀ x, w₂ x ≠ 0 → h₂ ≤ φ x ^ 2) ∧
      Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
        ≤ max (9 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ 2) ^ 2 * ∫ x in (0 : ℝ)..1, φ x ^ 2)
          (3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2
            * ((∫ x in (0 : ℝ)..1, φ' x ^ 2)
              + (π ^ 2 / 3 * (h₁ ^ 2 * (∫ x in (0 : ℝ)..1, w₁ x ^ 2 * φ x ^ 2)
                  + h₂ ^ 2 * ∫ x in (0 : ℝ)..1, w₂ x ^ 2 * φ x ^ 2)
                - ∫ x in (0 : ℝ)..1, φ x ^ 2 * (deriv w₁ x ^ 2 + deriv w₂ x ^ 2))))

/-- The trapezoid wave stays below `hi = 1331/1000` everywhere. -/
theorem trapWave_le_hi (x : ℝ) : trapWave x ≤ 1331 / 1000 := by
  have h1 : trapWave (x - (⌊x⌋ : ℝ) * 1) = trapWave x := trapWave_periodic.sub_int_mul_eq ⌊x⌋
  rw [mul_one, Int.self_sub_floor] at h1
  rw [← h1]
  exact (trapWave_bounds (Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩).2

/-- The Pauli combination is false: at the trapezoid wave every partition and every choice of
levels leave the `3/2` branch and the Pauli branch below `K₃^cl X³`. -/
theorem not_pauliCombination : ¬ PauliCombination := by
  intro h
  obtain ⟨w₁, w₂, h₁, h₂, hw₁, hw₂, hp₁, hp₂, hpart, hh₁, hh₂, hs₁, hs₂, hK⟩ :=
    h trapWave trapDeriv trapWave_periodic trapWave_nonneg trapDeriv_intervalIntegrable
      (trapDeriv_sq_intervalIntegrable 0 1) fun a b ↦ trapWave_sub a b
  have hπ2 : π ^ 2 < 98697 / 10000 := by
    have := Real.pi_lt_d6
    nlinarith [Real.pi_pos]
  have hloc := pauli_pinched_le (ρ := fun x ↦ trapWave x ^ 2)
    (lo2 := (1685159 / 1953125) ^ 2) (hi2 := (1331 / 1000) ^ 2) (a := -(89 / 200)) (b := 89 / 200)
    (trapWave_continuous.pow 2) (fun x ↦ by simp only [trapWave_periodic x])
    (fun x ↦ sq_nonneg _)
    (fun x ↦ pow_le_pow_left₀ (trapWave_nonneg x) (trapWave_le_hi x) 2)
    (by norm_num) (by norm_num)
    (fun x hx ↦ by
      have hx' : x ∈ Icc (89 / 200 : ℝ) (111 / 200) := ⟨hx.1, by linarith [hx.2]⟩
      simp only [trapWave_pieces.2.2.1 x hx'])
    (by norm_num)
    (by
      have hk : (0 : ℝ) < (((1331 / 1000 : ℝ) ^ 2) ^ 2 - ((1685159 / 1953125 : ℝ) ^ 2) ^ 2)
          * (89 / 200 - -(89 / 200)) ^ 2 := by norm_num
      calc π ^ 2 * (((1331 / 1000 : ℝ) ^ 2) ^ 2 - ((1685159 / 1953125 : ℝ) ^ 2) ^ 2)
            * (89 / 200 - -(89 / 200)) ^ 2
          = π ^ 2 * ((((1331 / 1000 : ℝ) ^ 2) ^ 2 - ((1685159 / 1953125 : ℝ) ^ 2) ^ 2)
            * (89 / 200 - -(89 / 200)) ^ 2) := by ring
        _ ≤ 98697 / 10000 * ((((1331 / 1000 : ℝ) ^ 2) ^ 2 - ((1685159 / 1953125 : ℝ) ^ 2) ^ 2)
            * (89 / 200 - -(89 / 200)) ^ 2) := mul_le_mul_of_nonneg_right hπ2.le hk.le
        _ < 24 := by norm_num)
    hw₁ hw₂ hp₁ hp₂ hpart hh₁ hh₂ hs₁ hs₂
  simp only [trapWave_sq_integral] at hloc
  simp only [trapWave_sq_integral, trapWave_four_integral, trapWave_rpow_integral,
    trapDeriv_sq_integral] at hK
  generalize (∫ x in (0 : ℝ)..1, w₁ x ^ 2 * trapWave x ^ 2) = m₁ at hK hloc
  generalize (∫ x in (0 : ℝ)..1, w₂ x ^ 2 * trapWave x ^ 2) = m₂ at hK hloc
  generalize (∫ x in (0 : ℝ)..1, trapWave x ^ 2 * (deriv w₁ x ^ 2 + deriv w₂ x ^ 2)) = P
    at hK hloc
  have hKc := Kcl3_gt_sharp
  have hX : (0 : ℝ) < (2793113037069786603070369070028971 /
      1225636959075927734375000000000000 : ℝ) ^ 3 := by norm_num
  have hKX := mul_lt_mul_of_pos_right hKc hX
  have hN3 : (0 : ℝ) < ((1685159 / 1953125 : ℝ) ^ 2) ^ 2 * (196822214609936521 /
      122070312500000000 : ℝ) ^ 3 := by norm_num
  have hπN := mul_lt_mul_of_pos_right hπ2 hN3
  have b1 : 9 * (405797992891863328759871180824777 /
      149011611938476562500000000000000 : ℝ) ^ 2 * (196822214609936521 /
      122070312500000000 : ℝ) < 1823 / 200 * (2793113037069786603070369070028971 /
      1225636959075927734375000000000000 : ℝ) ^ 3 := by norm_num
  have b2 : 3 * (196822214609936521 / 122070312500000000 : ℝ) ^ 2 * (53518047253609 /
      5126953125000 : ℝ) + 98697 / 10000 * (((1685159 / 1953125 : ℝ) ^ 2) ^ 2
      * (196822214609936521 / 122070312500000000 : ℝ) ^ 3)
      < 1823 / 200 * (2793113037069786603070369070028971 /
      1225636959075927734375000000000000 : ℝ) ^ 3 := by norm_num
  have hN2 : (0 : ℝ) ≤ 3 * (196822214609936521 / 122070312500000000 : ℝ) ^ 2 := by norm_num
  have hbr := mul_le_mul_of_nonneg_left hloc hN2
  have key : 3 * (196822214609936521 / 122070312500000000 : ℝ) ^ 2
      * ((53518047253609 / 5126953125000 : ℝ) + (π ^ 2 / 3 * (h₁ ^ 2 * m₁ + h₂ ^ 2 * m₂) - P))
      ≤ 3 * (196822214609936521 / 122070312500000000 : ℝ) ^ 2 * (53518047253609 /
        5126953125000 : ℝ) + π ^ 2 * (((1685159 / 1953125 : ℝ) ^ 2) ^ 2
        * (196822214609936521 / 122070312500000000 : ℝ) ^ 3) := by
    calc 3 * (196822214609936521 / 122070312500000000 : ℝ) ^ 2
          * ((53518047253609 / 5126953125000 : ℝ) + (π ^ 2 / 3 * (h₁ ^ 2 * m₁ + h₂ ^ 2 * m₂) - P))
        = 3 * (196822214609936521 / 122070312500000000 : ℝ) ^ 2 * (53518047253609 /
          5126953125000 : ℝ) + 3 * (196822214609936521 / 122070312500000000 : ℝ) ^ 2
          * (π ^ 2 / 3 * (h₁ ^ 2 * m₁ + h₂ ^ 2 * m₂) - P) := by ring
      _ ≤ 3 * (196822214609936521 / 122070312500000000 : ℝ) ^ 2 * (53518047253609 /
          5126953125000 : ℝ) + 3 * (196822214609936521 / 122070312500000000 : ℝ) ^ 2
          * (π ^ 2 / 3 * ((1685159 / 1953125 : ℝ) ^ 2) ^ 2
            * (196822214609936521 / 122070312500000000 : ℝ)) := (add_le_add_iff_left _).2 hbr
      _ = 3 * (196822214609936521 / 122070312500000000 : ℝ) ^ 2 * (53518047253609 /
          5126953125000 : ℝ) + π ^ 2 * (((1685159 / 1953125 : ℝ) ^ 2) ^ 2
          * (196822214609936521 / 122070312500000000 : ℝ) ^ 3) := by ring
  have hP := key.trans_lt (((add_lt_add_iff_left _).2 hπN).trans (b2.trans hKX))
  exact absurd (hK.trans_lt (max_lt (b1.trans hKX) hP)) (lt_irrefl _)

end LiebThirringSum

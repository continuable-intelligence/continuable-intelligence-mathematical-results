import LiebThirringSum.PinchedPartition

/-!
# A trapezoid wave below the three branches of the von Weizsäcker combination

The law "every `1`-periodic `ρ = φ² ≥ 0` with `φ` absolutely continuous has a partition `w` with
`max (9 Y² N) (max (3 N² LB_w(ρ)) (3 N² ∫₀¹ φ'²)) ≥ K₃^cl X³`" is false.

The witness is the trapezoid wave `φ = trapWave`: `hi = (11/10)³` on `[0, 403/1000]`, linear down
to `lo = (119/125)³` on `[403/1000, 89/200]`, `lo` on `[89/200, 111/200]`, linear up to `hi` on
`[111/200, 597/1000]`, `hi` on `[597/1000, 1]`, repeated with period `1`. It is defined as
`φ(x) = hi + ∫₀ˣ trapDeriv` with `trapDeriv` the periodic slope, so `φ b - φ a = ∫ₐᵇ trapDeriv`
holds by construction.

* `integral_affine_pow`, `integral_affine_rpow`: the integrals of powers of an affine function;
* `primitive_values`, `trapWave_bounds`: the wave on the five pieces of a period;
* `trapWave_sq_integral`, `trapWave_four_integral`, `trapWave_rpow_integral`,
  `trapDeriv_sq_integral`: the moments `N`, `Y`, `X` and `V` of the wave in closed form;
* `Kcl3_gt_sharp`: `1823/200 < K₃^cl`;
* `not_weizsaeckerCombination`: the three branches stay below `K₃^cl X³` for every partition, the
  localized one by `pinched_localized_le`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- The von Weizsäcker combination: every `1`-periodic `φ ≥ 0` with `φ b - φ a = ∫ₐᵇ φ'` and `φ'²`
integrable on a period has a continuously differentiable partition `w₁² + w₂² = 1` of period
`1` with
`K₃^cl X³ ≤ max (9 Y² N) (max (3 N² LB_w(φ²)) (3 N² ∫₀¹ φ'²))`. -/
def WeizsaeckerCombination : Prop :=
  ∀ φ φ' : ℝ → ℝ, Function.Periodic φ 1 → (∀ x, 0 ≤ φ x) →
    (∀ a b, IntervalIntegrable φ' volume a b) → IntervalIntegrable (fun x ↦ φ' x ^ 2) volume 0 1 →
    (∀ a b, φ b - φ a = ∫ x in a..b, φ' x) →
    ∃ w₁ w₂ : ℝ → ℝ, ContDiff ℝ 1 w₁ ∧ ContDiff ℝ 1 w₂ ∧ Function.Periodic w₁ 1 ∧
      Function.Periodic w₂ 1 ∧ (∀ x, w₁ x ^ 2 + w₂ x ^ 2 = 1) ∧
      Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
        ≤ max (9 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ 2) ^ 2 * ∫ x in (0 : ℝ)..1, φ x ^ 2)
          (max (3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2
              * (π ^ 2 / 3 * ((∫ x in (0 : ℝ)..1, w₁ x ^ 2 * φ x ^ 2) ^ 3
                  / (∫ x in (0 : ℝ)..1, w₁ x ^ 2) ^ 2)
                - ∫ x in (0 : ℝ)..1, φ x ^ 2 * (deriv w₁ x ^ 2 + deriv w₂ x ^ 2)))
            (3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2 * ∫ x in (0 : ℝ)..1, φ' x ^ 2))

/-- `∫ₐᵇ (c + k (x - a))ⁿ = ((c + k (b - a))ⁿ⁺¹ - cⁿ⁺¹)/(k (n + 1))`. -/
theorem integral_affine_pow (a b c k : ℝ) (n : ℕ) (hk : k ≠ 0) :
    ∫ x in a..b, (c + k * (x - a)) ^ n
      = ((c + k * (b - a)) ^ (n + 1) - c ^ (n + 1)) / (k * (n + 1)) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun x ↦ (c + k * (x - a)) ^ (n + 1) / (k * (n + 1)))
      ((c + k * (x - a)) ^ n) x := by
    intro x _
    have h1 : HasDerivAt (fun x ↦ c + k * (x - a)) k x := by
      simpa using (((hasDerivAt_id x).sub_const a).const_mul k).const_add c
    have h2 := (h1.pow (n + 1)).div_const (k * (n + 1))
    refine h2.congr_deriv ?_
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x ↦ (c + k * (x - a)) ^ n).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, add_zero]
  ring

/-- `∫ₐᵇ (c + k (x - a))^{10/3} = ((c + k (b - a))^{13/3} - c^{13/3})/(13 k/3)`. -/
theorem integral_affine_rpow (a b c k : ℝ) (hk : k ≠ 0) :
    ∫ x in a..b, (c + k * (x - a)) ^ ((10 : ℝ) / 3)
      = ((c + k * (b - a)) ^ ((13 : ℝ) / 3) - c ^ ((13 : ℝ) / 3)) / (k * (13 / 3)) := by
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun x ↦ (c + k * (x - a)) ^ ((13 : ℝ) / 3) / (k * (13 / 3)))
        ((c + k * (x - a)) ^ ((10 : ℝ) / 3)) x := by
    intro x _
    have h1 : HasDerivAt (fun x ↦ c + k * (x - a)) k x := by
      simpa using (((hasDerivAt_id x).sub_const a).const_mul k).const_add c
    have h2 := (h1.rpow_const (p := (13 : ℝ) / 3) (Or.inr (by norm_num))).div_const (k * (13 / 3))
    refine h2.congr_deriv ?_
    rw [show (13 : ℝ) / 3 - 1 = 10 / 3 by norm_num]
    field_simp
  have hc : Continuous fun x ↦ (c + k * (x - a)) ^ ((10 : ℝ) / 3) :=
    (by fun_prop : Continuous fun x ↦ c + k * (x - a)).rpow_const fun _ ↦ Or.inr (by norm_num)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, add_zero]
  ring

/-- The slope of the trapezoid wave on a period, `k = 7315603/656250 = (hi - lo)/(21/500)`. -/
noncomputable def trapSlope (y : ℝ) : ℝ :=
  if y ≤ 403 / 1000 then 0 else if y ≤ 89 / 200 then -(7315603 / 656250)
  else if y ≤ 111 / 200 then 0 else if y ≤ 597 / 1000 then 7315603 / 656250 else 0

/-- The derivative of the trapezoid wave: the slope read modulo `1`. -/
noncomputable def trapDeriv (x : ℝ) : ℝ := trapSlope (Int.fract x)

/-- The trapezoid wave `φ(x) = (11/10)³ + ∫₀ˣ trapDeriv`. -/
noncomputable def trapWave (x : ℝ) : ℝ := 1331 / 1000 + ∫ t in (0 : ℝ)..x, trapDeriv t

theorem measurable_trapDeriv : Measurable trapDeriv := by
  have h : Measurable trapSlope := by
    unfold trapSlope
    refine Measurable.ite measurableSet_Iic measurable_const ?_
    refine Measurable.ite measurableSet_Iic measurable_const ?_
    refine Measurable.ite measurableSet_Iic measurable_const ?_
    exact Measurable.ite measurableSet_Iic measurable_const measurable_const
  exact h.comp measurable_fract

theorem abs_trapDeriv_le (x : ℝ) : |trapDeriv x| ≤ 7315603 / 656250 := by
  unfold trapDeriv trapSlope
  split_ifs <;> norm_num

theorem trapDeriv_intervalIntegrable (a b : ℝ) : IntervalIntegrable trapDeriv volume a b := by
  refine (intervalIntegrable_const (c := (7315603 / 656250 : ℝ))).mono_fun'
    measurable_trapDeriv.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_trapDeriv_le x

theorem trapDeriv_sq_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable (fun x ↦ trapDeriv x ^ 2) volume a b := by
  refine (intervalIntegrable_const (c := (7315603 / 656250 : ℝ) ^ 2)).mono_fun'
    (measurable_trapDeriv.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  change ‖trapDeriv x ^ 2‖ ≤ (7315603 / 656250 : ℝ) ^ 2
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_trapDeriv_le x) 2

theorem trapWave_sub (a b : ℝ) : trapWave b - trapWave a = ∫ t in a..b, trapDeriv t := by
  unfold trapWave
  rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
    (trapDeriv_intervalIntegrable 0 b) (trapDeriv_intervalIntegrable 0 a)]

theorem trapWave_continuous : Continuous trapWave :=
  continuous_const.add (intervalIntegral.continuous_primitive trapDeriv_intervalIntegrable 0)

theorem trapDeriv_periodic : Function.Periodic trapDeriv 1 := fun x ↦ by
  unfold trapDeriv
  rw [Int.fract_add_one]

theorem trapDeriv_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : trapDeriv t = trapSlope t := by
  rw [trapDeriv, Int.fract_eq_self.2 ⟨h0, h1⟩]

/-- On a piece `(a, b]` where the slope is the constant `c`, the primitive is affine. -/
theorem primitive_piece {g : ℝ → ℝ} (hg : ∀ a b, IntervalIntegrable g volume a b) {a b c : ℝ}
    (hc : ∀ t ∈ Ioc a b, g t = c) {x : ℝ} (hx : x ∈ Icc a b) :
    ∫ t in (0 : ℝ)..x, g t = (∫ t in (0 : ℝ)..a, g t) + c * (x - a) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg 0 a) (hg a x)]
  congr 1
  rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ c)]
  · simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  · refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le hx.1] at ht
    exact hc t ⟨ht.1, ht.2.trans hx.2⟩

theorem trapDeriv_p1 : ∀ t ∈ Ioc (0 : ℝ) (403 / 1000), trapDeriv t = 0 := fun t ht ↦ by
  rw [trapDeriv_of_mem ht.1.le (by linarith [ht.2])]
  unfold trapSlope
  split_ifs <;> first | rfl | (exfalso; linarith [ht.1, ht.2])

theorem trapDeriv_p2 :
    ∀ t ∈ Ioc (403 / 1000 : ℝ) (89 / 200), trapDeriv t = -(7315603 / 656250) := fun t ht ↦ by
  rw [trapDeriv_of_mem (by linarith [ht.1]) (by linarith [ht.2])]
  unfold trapSlope
  split_ifs <;> first | rfl | (exfalso; linarith [ht.1, ht.2])

theorem trapDeriv_p3 : ∀ t ∈ Ioc (89 / 200 : ℝ) (111 / 200), trapDeriv t = 0 := fun t ht ↦ by
  rw [trapDeriv_of_mem (by linarith [ht.1]) (by linarith [ht.2])]
  unfold trapSlope
  split_ifs <;> first | rfl | (exfalso; linarith [ht.1, ht.2])

theorem trapDeriv_p4 :
    ∀ t ∈ Ioc (111 / 200 : ℝ) (597 / 1000), trapDeriv t = 7315603 / 656250 := fun t ht ↦ by
  rw [trapDeriv_of_mem (by linarith [ht.1]) (by linarith [ht.2])]
  unfold trapSlope
  split_ifs <;> first | rfl | (exfalso; linarith [ht.1, ht.2])

theorem trapDeriv_p5 : ∀ t ∈ Ioc (597 / 1000 : ℝ) 1, trapDeriv t = 0 := fun t ht ↦ by
  rcases ht.2.lt_or_eq with h | h
  · rw [trapDeriv_of_mem (by linarith [ht.1]) h]
    unfold trapSlope
    split_ifs <;> first | rfl | (exfalso; linarith [ht.1, ht.2])
  · rw [h, trapDeriv, Int.fract_one]
    unfold trapSlope
    norm_num

/-- The primitive `∫₀ˣ trapDeriv` on the five pieces of a period. -/
theorem primitive_values :
    (∀ x ∈ Icc (0 : ℝ) (403 / 1000), ∫ t in (0 : ℝ)..x, trapDeriv t = 0) ∧
    (∀ x ∈ Icc (403 / 1000 : ℝ) (89 / 200),
      ∫ t in (0 : ℝ)..x, trapDeriv t = -(7315603 / 656250) * (x - 403 / 1000)) ∧
    (∀ x ∈ Icc (89 / 200 : ℝ) (111 / 200),
      ∫ t in (0 : ℝ)..x, trapDeriv t = -(7315603 / 656250) * (21 / 500)) ∧
    (∀ x ∈ Icc (111 / 200 : ℝ) (597 / 1000), ∫ t in (0 : ℝ)..x, trapDeriv t
      = -(7315603 / 656250) * (21 / 500) + 7315603 / 656250 * (x - 111 / 200)) ∧
    (∀ x ∈ Icc (597 / 1000 : ℝ) 1, ∫ t in (0 : ℝ)..x, trapDeriv t = 0) := by
  have hg := trapDeriv_intervalIntegrable
  have e1 : ∀ x ∈ Icc (0 : ℝ) (403 / 1000), ∫ t in (0 : ℝ)..x, trapDeriv t = 0 := fun x hx ↦ by
    rw [primitive_piece hg trapDeriv_p1 hx]
    simp
  have e2 : ∀ x ∈ Icc (403 / 1000 : ℝ) (89 / 200),
      ∫ t in (0 : ℝ)..x, trapDeriv t = -(7315603 / 656250) * (x - 403 / 1000) := fun x hx ↦ by
    rw [primitive_piece hg trapDeriv_p2 hx, e1 _ ⟨by norm_num, le_rfl⟩]
    ring
  have e3 : ∀ x ∈ Icc (89 / 200 : ℝ) (111 / 200),
      ∫ t in (0 : ℝ)..x, trapDeriv t = -(7315603 / 656250) * (21 / 500) := fun x hx ↦ by
    rw [primitive_piece hg trapDeriv_p3 hx, e2 _ ⟨by norm_num, le_rfl⟩]
    ring
  have e4 : ∀ x ∈ Icc (111 / 200 : ℝ) (597 / 1000), ∫ t in (0 : ℝ)..x, trapDeriv t
      = -(7315603 / 656250) * (21 / 500) + 7315603 / 656250 * (x - 111 / 200) := fun x hx ↦ by
    rw [primitive_piece hg trapDeriv_p4 hx, e3 _ ⟨by norm_num, le_rfl⟩]
  have e5 : ∀ x ∈ Icc (597 / 1000 : ℝ) 1, ∫ t in (0 : ℝ)..x, trapDeriv t = 0 := fun x hx ↦ by
    rw [primitive_piece hg trapDeriv_p5 hx, e4 _ ⟨by norm_num, le_rfl⟩]
    ring
  exact ⟨e1, e2, e3, e4, e5⟩

theorem trapWave_periodic : Function.Periodic trapWave 1 := fun x ↦ by
  have h := trapWave_sub x (x + 1)
  have hp : ∫ t in x..x + 1, trapDeriv t = ∫ t in (0 : ℝ)..0 + 1, trapDeriv t :=
    trapDeriv_periodic.intervalIntegral_add_eq x 0
  have h1 := primitive_values.2.2.2.2 1 ⟨by norm_num, le_rfl⟩
  rw [zero_add] at hp
  linarith

/-- `lo ≤ φ ≤ hi` on a period, `lo = (119/125)³ = 1685159/1953125`, `hi = 1331/1000`. -/
theorem trapWave_bounds (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    1685159 / 1953125 ≤ trapWave x ∧ trapWave x ≤ 1331 / 1000 := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := primitive_values
  unfold trapWave
  rcases le_total x (403 / 1000) with h1 | h1
  · rw [e1 x ⟨hx.1, h1⟩]
    norm_num
  rcases le_total x (89 / 200) with h2 | h2
  · rw [e2 x ⟨h1, h2⟩]
    constructor <;> nlinarith
  rcases le_total x (111 / 200) with h3 | h3
  · rw [e3 x ⟨h2, h3⟩]
    norm_num
  rcases le_total x (597 / 1000) with h4 | h4
  · rw [e4 x ⟨h3, h4⟩]
    constructor <;> nlinarith
  · rw [e5 x ⟨h4, hx.2⟩]
    norm_num

theorem trapWave_nonneg (x : ℝ) : 0 ≤ trapWave x := by
  have h1 : trapWave (x - (⌊x⌋ : ℝ) * 1) = trapWave x := trapWave_periodic.sub_int_mul_eq ⌊x⌋
  rw [mul_one, Int.self_sub_floor] at h1
  rw [← h1]
  have h := (trapWave_bounds (Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩).1
  linarith

theorem mem_Icc_of_mem_uIcc {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ uIcc a b) : x ∈ Icc a b := by
  rwa [uIcc_of_le hab] at hx

/-- The trapezoid wave on the five pieces of a period. -/
theorem trapWave_pieces :
    (∀ x ∈ Icc (0 : ℝ) (403 / 1000), trapWave x = 1331 / 1000) ∧
    (∀ x ∈ Icc (403 / 1000 : ℝ) (89 / 200),
      trapWave x = 1331 / 1000 + -(7315603 / 656250) * (x - 403 / 1000)) ∧
    (∀ x ∈ Icc (89 / 200 : ℝ) (111 / 200), trapWave x = 1685159 / 1953125) ∧
    (∀ x ∈ Icc (111 / 200 : ℝ) (597 / 1000),
      trapWave x = 1685159 / 1953125 + 7315603 / 656250 * (x - 111 / 200)) ∧
    (∀ x ∈ Icc (597 / 1000 : ℝ) 1, trapWave x = 1331 / 1000) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := primitive_values
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
    unfold trapWave
  · rw [e1 x hx]
    ring
  · rw [e2 x hx]
  · rw [e3 x hx]
    ring
  · rw [e4 x hx]
    ring
  · rw [e5 x hx]
    ring

theorem integral_split5 {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b) :
    ∫ x in (0 : ℝ)..1, f x = (∫ x in (0 : ℝ)..403 / 1000, f x)
      + (∫ x in (403 / 1000 : ℝ)..89 / 200, f x) + (∫ x in (89 / 200 : ℝ)..111 / 200, f x)
      + (∫ x in (111 / 200 : ℝ)..597 / 1000, f x) + ∫ x in (597 / 1000 : ℝ)..1, f x := by
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hf 0 (403 / 1000)) (hf _ (89 / 200))
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hf 0 (89 / 200)) (hf _ (111 / 200))
  have e3 := intervalIntegral.integral_add_adjacent_intervals (hf 0 (111 / 200)) (hf _ (597 / 1000))
  have e4 := intervalIntegral.integral_add_adjacent_intervals (hf 0 (597 / 1000)) (hf _ 1)
  linarith

/-- `(t³)^{n/3} = tⁿ` for `t ≥ 0`. -/
theorem cube_rpow_div_three {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : (t ^ 3) ^ ((n : ℝ) / 3) = t ^ n := by
  rw [← Real.rpow_natCast t 3, ← Real.rpow_mul ht,
    show ((3 : ℕ) : ℝ) * ((n : ℝ) / 3) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]

theorem hi_rpow (n : ℕ) : (1331 / 1000 : ℝ) ^ ((n : ℝ) / 3) = (11 / 10) ^ n := by
  rw [show (1331 / 1000 : ℝ) = (11 / 10) ^ 3 by norm_num]
  exact cube_rpow_div_three (by norm_num) n

theorem lo_rpow (n : ℕ) : (1685159 / 1953125 : ℝ) ^ ((n : ℝ) / 3) = (119 / 125) ^ n := by
  rw [show (1685159 / 1953125 : ℝ) = (119 / 125) ^ 3 by norm_num]
  exact cube_rpow_div_three (by norm_num) n

/-- `N = ∫₀¹ φ²` in closed form. -/
theorem trapWave_sq_integral : ∫ x in (0 : ℝ)..1, trapWave x ^ 2 = (196822214609936521 /
      122070312500000000 : ℝ) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := trapWave_pieces
  have i1 : ∫ x in (0 : ℝ)..403 / 1000, trapWave x ^ 2
      = ∫ x in (0 : ℝ)..403 / 1000, (1331 / 1000 : ℝ) ^ 2 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      simp only [p1 x (mem_Icc_of_mem_uIcc (by norm_num) hx)]
  have i2 : ∫ x in (403 / 1000 : ℝ)..89 / 200, trapWave x ^ 2
      = ∫ x in (403 / 1000 : ℝ)..89 / 200,
        (1331 / 1000 + -(7315603 / 656250) * (x - 403 / 1000)) ^ 2 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      simp only [p2 x (mem_Icc_of_mem_uIcc (by norm_num) hx)]
  have i3 : ∫ x in (89 / 200 : ℝ)..111 / 200, trapWave x ^ 2
      = ∫ x in (89 / 200 : ℝ)..111 / 200, (1685159 / 1953125 : ℝ) ^ 2 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      simp only [p3 x (mem_Icc_of_mem_uIcc (by norm_num) hx)]
  have i4 : ∫ x in (111 / 200 : ℝ)..597 / 1000, trapWave x ^ 2
      = ∫ x in (111 / 200 : ℝ)..597 / 1000,
        (1685159 / 1953125 + 7315603 / 656250 * (x - 111 / 200)) ^ 2 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      simp only [p4 x (mem_Icc_of_mem_uIcc (by norm_num) hx)]
  have i5 : ∫ x in (597 / 1000 : ℝ)..1, trapWave x ^ 2
      = ∫ x in (597 / 1000 : ℝ)..1, (1331 / 1000 : ℝ) ^ 2 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      simp only [p5 x (mem_Icc_of_mem_uIcc (by norm_num) hx)]
  rw [integral_split5 (f := fun x ↦ trapWave x ^ 2)
      fun a b ↦ (trapWave_continuous.pow 2).intervalIntegrable a b,
    i1, i2, i3, i4, i5, integral_affine_pow _ _ _ _ 2 (by norm_num),
    integral_affine_pow _ _ _ _ 2 (by norm_num)]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- `Y = ∫₀¹ (φ²)²` in closed form. -/
theorem trapWave_four_integral :
    ∫ x in (0 : ℝ)..1, (trapWave x ^ 2) ^ 2 = (405797992891863328759871180824777 /
      149011611938476562500000000000000 : ℝ) := by
  have hpt : (fun x ↦ (trapWave x ^ 2) ^ 2) = fun x ↦ trapWave x ^ 4 := by
    funext x
    ring
  rw [hpt]
  obtain ⟨p1, p2, p3, p4, p5⟩ := trapWave_pieces
  have i1 : ∫ x in (0 : ℝ)..403 / 1000, trapWave x ^ 4
      = ∫ x in (0 : ℝ)..403 / 1000, (1331 / 1000 : ℝ) ^ 4 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      simp only [p1 x (mem_Icc_of_mem_uIcc (by norm_num) hx)]
  have i2 : ∫ x in (403 / 1000 : ℝ)..89 / 200, trapWave x ^ 4
      = ∫ x in (403 / 1000 : ℝ)..89 / 200,
        (1331 / 1000 + -(7315603 / 656250) * (x - 403 / 1000)) ^ 4 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      simp only [p2 x (mem_Icc_of_mem_uIcc (by norm_num) hx)]
  have i3 : ∫ x in (89 / 200 : ℝ)..111 / 200, trapWave x ^ 4
      = ∫ x in (89 / 200 : ℝ)..111 / 200, (1685159 / 1953125 : ℝ) ^ 4 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      simp only [p3 x (mem_Icc_of_mem_uIcc (by norm_num) hx)]
  have i4 : ∫ x in (111 / 200 : ℝ)..597 / 1000, trapWave x ^ 4
      = ∫ x in (111 / 200 : ℝ)..597 / 1000,
        (1685159 / 1953125 + 7315603 / 656250 * (x - 111 / 200)) ^ 4 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      simp only [p4 x (mem_Icc_of_mem_uIcc (by norm_num) hx)]
  have i5 : ∫ x in (597 / 1000 : ℝ)..1, trapWave x ^ 4
      = ∫ x in (597 / 1000 : ℝ)..1, (1331 / 1000 : ℝ) ^ 4 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      simp only [p5 x (mem_Icc_of_mem_uIcc (by norm_num) hx)]
  rw [integral_split5 (f := fun x ↦ trapWave x ^ 4)
      fun a b ↦ (trapWave_continuous.pow 4).intervalIntegrable a b,
    i1, i2, i3, i4, i5, integral_affine_pow _ _ _ _ 4 (by norm_num),
    integral_affine_pow _ _ _ _ 4 (by norm_num)]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- `X = ∫₀¹ (φ²)^{5/3}` in closed form. -/
theorem trapWave_rpow_integral :
    ∫ x in (0 : ℝ)..1, (trapWave x ^ 2) ^ ((5 : ℝ) / 3) = (2793113037069786603070369070028971 /
      1225636959075927734375000000000000 : ℝ) := by
  have hpt : (fun x ↦ (trapWave x ^ 2) ^ ((5 : ℝ) / 3)) = fun x ↦ trapWave x ^ ((10 : ℝ) / 3) := by
    funext x
    rw [← Real.rpow_natCast (trapWave x) 2, ← Real.rpow_mul (trapWave_nonneg x)]
    norm_num
  rw [hpt]
  have hc : Continuous fun x ↦ trapWave x ^ ((10 : ℝ) / 3) :=
    trapWave_continuous.rpow_const fun _ ↦ Or.inr (by norm_num)
  obtain ⟨p1, p2, p3, p4, p5⟩ := trapWave_pieces
  have i1 : ∫ x in (0 : ℝ)..403 / 1000, trapWave x ^ ((10 : ℝ) / 3)
      = ∫ x in (0 : ℝ)..403 / 1000, (1331 / 1000 : ℝ) ^ ((10 : ℝ) / 3) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      simp only [p1 x (mem_Icc_of_mem_uIcc (by norm_num) hx)]
  have i2 : ∫ x in (403 / 1000 : ℝ)..89 / 200, trapWave x ^ ((10 : ℝ) / 3)
      = ∫ x in (403 / 1000 : ℝ)..89 / 200,
        (1331 / 1000 + -(7315603 / 656250) * (x - 403 / 1000)) ^ ((10 : ℝ) / 3) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      simp only [p2 x (mem_Icc_of_mem_uIcc (by norm_num) hx)]
  have i3 : ∫ x in (89 / 200 : ℝ)..111 / 200, trapWave x ^ ((10 : ℝ) / 3)
      = ∫ x in (89 / 200 : ℝ)..111 / 200, (1685159 / 1953125 : ℝ) ^ ((10 : ℝ) / 3) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      simp only [p3 x (mem_Icc_of_mem_uIcc (by norm_num) hx)]
  have i4 : ∫ x in (111 / 200 : ℝ)..597 / 1000, trapWave x ^ ((10 : ℝ) / 3)
      = ∫ x in (111 / 200 : ℝ)..597 / 1000,
        (1685159 / 1953125 + 7315603 / 656250 * (x - 111 / 200)) ^ ((10 : ℝ) / 3) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      simp only [p4 x (mem_Icc_of_mem_uIcc (by norm_num) hx)]
  have i5 : ∫ x in (597 / 1000 : ℝ)..1, trapWave x ^ ((10 : ℝ) / 3)
      = ∫ x in (597 / 1000 : ℝ)..1, (1331 / 1000 : ℝ) ^ ((10 : ℝ) / 3) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      simp only [p5 x (mem_Icc_of_mem_uIcc (by norm_num) hx)]
  have h10 := hi_rpow 10
  have l10 := lo_rpow 10
  have h13 := hi_rpow 13
  have l13 := lo_rpow 13
  simp only [Nat.cast_ofNat] at h10 l10 h13 l13
  rw [integral_split5 (f := fun x ↦ trapWave x ^ ((10 : ℝ) / 3))
      fun a b ↦ hc.intervalIntegrable a b,
    i1, i2, i3, i4, i5, integral_affine_rpow _ _ _ _ (by norm_num),
    integral_affine_rpow _ _ _ _ (by norm_num)]
  rw [show (1331 / 1000 + -(7315603 / 656250) * (89 / 200 - 403 / 1000) : ℝ) = 1685159 / 1953125 by
      norm_num,
    show (1685159 / 1953125 + 7315603 / 656250 * (597 / 1000 - 111 / 200) : ℝ) = 1331 / 1000 by
      norm_num]
  simp only [intervalIntegral.integral_const, smul_eq_mul, h10, l10, h13, l13]
  norm_num

theorem integral_sq_piece {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hc : ∀ t ∈ Ioc a b, g t = c) :
    ∫ t in a..b, g t ^ 2 = (b - a) * c ^ 2 := by
  rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ c ^ 2)]
  · simp only [intervalIntegral.integral_const, smul_eq_mul]
  · refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le hab] at ht
    rw [hc t ht]

/-- `V = ∫₀¹ φ'²` in closed form. -/
theorem trapDeriv_sq_integral : ∫ x in (0 : ℝ)..1, trapDeriv x ^ 2 = (53518047253609 /
      5126953125000 : ℝ) := by
  rw [integral_split5 trapDeriv_sq_intervalIntegrable,
    integral_sq_piece (by norm_num) trapDeriv_p1, integral_sq_piece (by norm_num) trapDeriv_p2,
    integral_sq_piece (by norm_num) trapDeriv_p3, integral_sq_piece (by norm_num) trapDeriv_p4,
    integral_sq_piece (by norm_num) trapDeriv_p5]
  norm_num

/-- `1823/200 < K₃^cl`. -/
theorem Kcl3_gt_sharp : (1823 / 200 : ℝ) < Kcl3 := by
  have h6 : (0 : ℝ) ≤ 6 * Real.pi ^ 2 := by positivity
  have hy : ((6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3)) ^ 3 = (6 * Real.pi ^ 2) ^ 2 := by
    rw [← Real.rpow_mul_natCast h6]
    norm_num
  have hK0 : 0 < Kcl3 := by
    rw [Kcl3]
    positivity
  have hlo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : (9.8696 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hp4 : (97.409 : ℝ) < (Real.pi ^ 2) ^ 2 := by nlinarith
  refine lt_of_pow_lt_pow_left₀ 3 hK0.le ?_
  rw [Kcl3, mul_pow, hy]
  nlinarith

/-- The von Weizsäcker combination is false: at the trapezoid wave every partition leaves the
three branches below `K₃^cl X³`. -/
theorem not_weizsaeckerCombination : ¬ WeizsaeckerCombination := by
  intro h
  obtain ⟨w₁, w₂, hw₁, hw₂, hp₁, hp₂, hpart, hK⟩ := h trapWave trapDeriv trapWave_periodic
    trapWave_nonneg trapDeriv_intervalIntegrable (trapDeriv_sq_intervalIntegrable 0 1)
    fun a b ↦ trapWave_sub a b
  have hπ2 : Real.pi ^ 2 < 98697 / 10000 := by
    have := Real.pi_lt_d6
    nlinarith [Real.pi_pos]
  have hKc := Kcl3_gt_sharp
  have hloc := pinched_localized_le (ρ := fun x ↦ trapWave x ^ 2)
    (lo2 := (1685159 / 1953125) ^ 2) (hi2 := (1331 / 1000) ^ 2) (C := 47 / 10)
    (trapWave_continuous.pow 2)
    (fun x hx ↦ pow_le_pow_left₀ (by norm_num) (trapWave_bounds x hx).1 2)
    (fun x hx ↦ pow_le_pow_left₀ (trapWave_nonneg x) (trapWave_bounds x hx).2 2)
    (by norm_num) (by norm_num) hw₁ hw₂ hp₁ hp₂ hpart
    (by simp only [trapWave_sq_integral]; norm_num)
    (by simp only [trapWave_sq_integral]; norm_num)
    (by
      simp only [trapWave_sq_integral]
      have hD : (0 : ℝ) ≤ (47 / 10 - (196822214609936521 /
      122070312500000000 : ℝ) ^ 3) * (47 / 10) := by norm_num
      calc π ^ 2 * (47 / 10 - (196822214609936521 /
      122070312500000000 : ℝ) ^ 3) * (47 / 10)
          = π ^ 2 * ((47 / 10 - (196822214609936521 /
      122070312500000000 : ℝ) ^ 3) * (47 / 10)) := by ring
        _ ≤ 98697 / 10000 * ((47 / 10 - (196822214609936521 /
      122070312500000000 : ℝ) ^ 3) * (47 / 10)) :=
          mul_le_mul_of_nonneg_right hπ2.le hD
        _ ≤ 12 * (1685159 / 1953125) ^ 2 * (196822214609936521 /
      122070312500000000 : ℝ) ^ 3 := by norm_num)
  simp only [trapWave_sq_integral] at hloc
  simp only [trapWave_sq_integral, trapWave_four_integral, trapWave_rpow_integral,
    trapDeriv_sq_integral] at hK
  have hX : (0 : ℝ) < (2793113037069786603070369070028971 /
      1225636959075927734375000000000000 : ℝ) ^ 3 := by norm_num
  have hKX := mul_lt_mul_of_pos_right hKc hX
  have hN5 : (0 : ℝ) < (196822214609936521 /
      122070312500000000 : ℝ) ^ 5 := by norm_num
  have hπN := mul_lt_mul_of_pos_right hπ2 hN5
  have b1 : 9 * (405797992891863328759871180824777 /
      149011611938476562500000000000000 : ℝ) ^ 2 * (196822214609936521 /
      122070312500000000 : ℝ) < 1823 / 200 * (2793113037069786603070369070028971 /
      1225636959075927734375000000000000 : ℝ) ^ 3 := by norm_num
  have b2 : 98697 / 10000 * (196822214609936521 /
      122070312500000000 : ℝ) ^ 5 < 1823 / 200 * (2793113037069786603070369070028971 /
      1225636959075927734375000000000000 : ℝ) ^ 3 := by norm_num
  have b3 : 3 * (196822214609936521 /
      122070312500000000 : ℝ) ^ 2 * (53518047253609 /
      5126953125000 : ℝ) < 1823 / 200 * (2793113037069786603070369070028971 /
      1225636959075927734375000000000000 : ℝ) ^ 3 := by norm_num
  have hmax := max_lt (b1.trans hKX) (max_lt (hloc.trans_lt (hπN.trans (b2.trans hKX)))
    (b3.trans hKX))
  linarith

end LiebThirringSum

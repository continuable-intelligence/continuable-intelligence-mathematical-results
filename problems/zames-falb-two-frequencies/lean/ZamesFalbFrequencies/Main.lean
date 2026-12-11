import ZamesFalbFrequencies.Sound

set_option autoImplicit false

/-!
# Two explicit plants
-/

namespace ZamesFalbFrequencies

open Complex

/-- Three-term recurrence of the cosines. -/
theorem cos_step (ω x : ℝ) : Real.cos (ω * (x + 1)) =
    2 * Real.cos ω * Real.cos (ω * x) - Real.cos (ω * (x - 1)) := by
  have h1 : ω * (x + 1) = ω * x + ω := by ring
  have h2 : ω * (x - 1) = ω * x - ω := by ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]
  ring

/-! ### The plant for monotone nonlinearities -/

/-- The impulse response `8, 2, 12, 4, 7, 3`. -/
noncomputable def plantA : Fin 6 → ℝ := ![8, 2, 12, 4, 7, 3]

theorem shift_A (ω : ℝ) (i : ℤ) : (response plantA ω * exp (-(ω * i * I))).re =
    8 * Real.cos (ω * i) + 2 * Real.cos (ω * (1 + i)) + 12 * Real.cos (ω * (2 + i)) +
      4 * Real.cos (ω * (3 + i)) + 7 * Real.cos (ω * (4 + i)) + 3 * Real.cos (ω * (5 + i)) := by
  rw [re_response_shift]
  simp [plantA, Fin.sum_univ_succ]
  ring_nf

theorem sin_third (n : ℤ) : Real.sin (Real.pi / 3 * n) ≤ √3 / 2 := by
  have h3 : Real.sin (3 * (Real.pi / 3 * n)) = 0 := by
    have : 3 * (Real.pi / 3 * n) = n * Real.pi := by ring
    rw [this, Real.sin_int_mul_pi]
  rw [Real.sin_three_mul] at h3
  set s := Real.sin (Real.pi / 3 * n)
  have h4 : s * (3 - 4 * s ^ 2) = 0 := by linear_combination h3
  have hr : 0 ≤ √(3 : ℝ) := Real.sqrt_nonneg 3
  have hr2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases mul_eq_zero.1 h4 with h | h
  · rw [h]; positivity
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [div_pow, hr2]
    linarith

/-- The weighted sums of the first plant at `π/3` and `2π/3`. -/
theorem weighted_A (n : ℤ) :
    weighted (response plantA) ![Real.pi / 3, 2 * Real.pi / 3] ![1, 1 / 3] n =
    -3 * Real.cos (Real.pi / 3 * n) - 2 * √3 * Real.sin (Real.pi / 3 * n) +
      2 * √3 * Real.sin (Real.pi / 3 * n) * Real.cos (Real.pi / 3 * n) := by
  set x := Real.pi / 3 * n with hx
  set h := √(3 : ℝ) / 2 with hh
  have hr2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcos := Real.cos_pi_div_three
  have hsin := Real.sin_pi_div_three
  have key : ∀ y : ℝ,
      Real.cos (Real.pi / 3 + y) = 1 / 2 * Real.cos y - h * Real.sin y ∧
      Real.cos (2 * (Real.pi / 3) + y) = -1 / 2 * Real.cos y - h * Real.sin y ∧
      Real.cos (3 * (Real.pi / 3) + y) = -Real.cos y ∧
      Real.cos (4 * (Real.pi / 3) + y) = -1 / 2 * Real.cos y + h * Real.sin y ∧
      Real.cos (5 * (Real.pi / 3) + y) = 1 / 2 * Real.cos y + h * Real.sin y := by
    intro y
    have h1 : Real.cos (Real.pi / 3 + y) = 1 / 2 * Real.cos y - h * Real.sin y := by
      rw [Real.cos_add, hcos, hsin]
    have h2 : Real.cos (2 * (Real.pi / 3) + y) = -1 / 2 * Real.cos y - h * Real.sin y := by
      have : 2 * (Real.pi / 3) + y = Real.pi - (Real.pi / 3 - y) := by ring
      rw [this, Real.cos_pi_sub, Real.cos_sub, hcos, hsin]
      ring
    have h3 : Real.cos (3 * (Real.pi / 3) + y) = -Real.cos y := by
      have : 3 * (Real.pi / 3) + y = y + Real.pi := by ring
      rw [this, Real.cos_add_pi]
    have h4 : Real.cos (4 * (Real.pi / 3) + y) = -1 / 2 * Real.cos y + h * Real.sin y := by
      have : 4 * (Real.pi / 3) + y = (Real.pi / 3 + y) + Real.pi := by ring
      rw [this, Real.cos_add_pi, h1]
      ring
    have h5 : Real.cos (5 * (Real.pi / 3) + y) = 1 / 2 * Real.cos y + h * Real.sin y := by
      have : 5 * (Real.pi / 3) + y = (2 * (Real.pi / 3) + y) + Real.pi := by ring
      rw [this, Real.cos_add_pi, h2]
      ring
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := key x
  obtain ⟨-, q2, -, q4, -⟩ := key (2 * x)
  have e1 : (response plantA (Real.pi / 3) * exp (-((Real.pi / 3 : ℝ) * n * I))).re =
      -3 * Real.cos x - 4 * h * Real.sin x := by
    rw [shift_A, ← hx,
      show Real.pi / 3 * (1 + (n : ℝ)) = Real.pi / 3 + x by rw [hx]; ring,
      show Real.pi / 3 * (2 + (n : ℝ)) = 2 * (Real.pi / 3) + x by rw [hx]; ring,
      show Real.pi / 3 * (3 + (n : ℝ)) = 3 * (Real.pi / 3) + x by rw [hx]; ring,
      show Real.pi / 3 * (4 + (n : ℝ)) = 4 * (Real.pi / 3) + x by rw [hx]; ring,
      show Real.pi / 3 * (5 + (n : ℝ)) = 5 * (Real.pi / 3) + x by rw [hx]; ring,
      p1, p2, p3, p4, p5]
    ring
  have e2 : (response plantA (2 * Real.pi / 3) * exp (-((2 * Real.pi / 3 : ℝ) * n * I))).re =
      6 * h * Real.sin (2 * x) := by
    have hp : ∀ z : ℝ, Real.cos (z + 2 * Real.pi) = Real.cos z := Real.cos_add_two_pi
    rw [shift_A,
      show 2 * Real.pi / 3 * (n : ℝ) = 2 * x by rw [hx]; ring,
      show 2 * Real.pi / 3 * (1 + (n : ℝ)) = 2 * (Real.pi / 3) + 2 * x by rw [hx]; ring,
      show 2 * Real.pi / 3 * (2 + (n : ℝ)) = 4 * (Real.pi / 3) + 2 * x by rw [hx]; ring,
      show 2 * Real.pi / 3 * (3 + (n : ℝ)) = 2 * x + 2 * Real.pi by rw [hx]; ring,
      show 2 * Real.pi / 3 * (4 + (n : ℝ)) = (2 * (Real.pi / 3) + 2 * x) + 2 * Real.pi by
        rw [hx]; ring,
      show 2 * Real.pi / 3 * (5 + (n : ℝ)) = (4 * (Real.pi / 3) + 2 * x) + 2 * Real.pi by
        rw [hx]; ring,
      hp, hp, hp, q2, q4]
    ring
  rw [weighted, Fin.sum_univ_two]
  change 1 * (response plantA (Real.pi / 3) * exp (-((Real.pi / 3 : ℝ) * n * I))).re +
    1 / 3 * (response plantA (2 * Real.pi / 3) * exp (-((2 * Real.pi / 3 : ℝ) * n * I))).re = _
  rw [e1, e2, Real.sin_two_mul, hh]
  ring

theorem weighted_A_zero :
    weighted (response plantA) ![Real.pi / 3, 2 * Real.pi / 3] ![1, 1 / 3] 0 = -3 := by
  rw [weighted_A]; simp

theorem weighted_A_le (n : ℤ) :
    weighted (response plantA) ![Real.pi / 3, 2 * Real.pi / 3] ![1, 1 / 3] 0 ≤
      weighted (response plantA) ![Real.pi / 3, 2 * Real.pi / 3] ![1, 1 / 3] n := by
  rw [weighted_A_zero, weighted_A]
  have h1 := sin_third n
  have h2 := Real.cos_le_one (Real.pi / 3 * n)
  have hr2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr : 0 ≤ √(3 : ℝ) := Real.sqrt_nonneg 3
  set s := Real.sin (Real.pi / 3 * n)
  set c := Real.cos (Real.pi / 3 * n)
  have h3 : 2 * √3 * s ≤ 3 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)]

theorem twoFreq_A : StrictMono ![Real.pi / 3, 2 * Real.pi / 3] ∧
    (∀ r, ![Real.pi / 3, 2 * Real.pi / 3] r ∈ Set.Ioc 0 Real.pi) ∧
    (∀ r, 0 ≤ ![(1 : ℝ), 1 / 3] r) ∧ ∃ r, ![(1 : ℝ), 1 / 3] r ≠ 0 := by
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_, 0, by simp⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    simp
    linarith
  · intro r
    fin_cases r
    · constructor <;> simp <;> linarith
    · constructor <;> simp <;> linarith
  · intro r
    fin_cases r <;> norm_num

/-- The two polynomials of the first plant are not both nonpositive. -/
private theorem poly_A {c : ℝ} (hc2 : -1 ≤ c) (hc1 : c < 1)
    (g1 : 2 + 8 * c - 8 * c ^ 2 - 80 * c ^ 3 - 48 * c ^ 4 ≤ 0)
    (g2 : 4 + 2 * c - 56 * c ^ 2 - 8 * c ^ 3 + 160 * c ^ 4 + 96 * c ^ 5 ≤ 0) : False := by
  have hpos : 0 < 1 - c := by linarith
  rcases le_total c (1 / 3) with h | h
  · rcases le_total 0 c with h0 | h0
    · nlinarith [mul_nonneg h0 (sub_nonneg.2 h), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h),
        mul_nonneg (mul_nonneg (mul_nonneg h0 h0) h0) (sub_nonneg.2 h)]
    · rcases le_total (-1 / 2) c with h3 | h3
      · have k1 : 0 ≤ -c * (-c - 27 / 100) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        have k2 : 0 ≤ (-c) ^ 3 * (1 / 2 + c) :=
          mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)
        nlinarith [sq_nonneg (c + 27 / 100)]
      · have k1 : 0 ≤ (-c) ^ 3 * (1 + c) := mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)
        have k2 : 0 ≤ (-4 * c - 1) * (4 * c ^ 2 - 1) := mul_nonneg (by linarith) (by nlinarith)
        have k3 : 48 * ((-c) ^ 3 * (1 + c)) + 2 * ((-4 * c - 1) * (4 * c ^ 2 - 1)) =
            2 + 8 * c - 8 * c ^ 2 - 80 * c ^ 3 - 48 * c ^ 4 := by ring
        have k4 : (-c) ^ 3 * (1 + c) = 0 := by linarith
        have k5 : (-4 * c - 1) * (4 * c ^ 2 - 1) = 0 := by linarith
        have k6 : c = -1 := by
          rcases mul_eq_zero.1 k4 with k | k
          · have := pow_eq_zero_iff (n := 3) (by norm_num) |>.1 k
            linarith
          · linarith
        rw [k6] at k5
        norm_num at k5
  · have k1 : 0 ≤ (c - 1 / 3) * (1 - c) := mul_nonneg (by linarith) hpos.le
    have k2 : 0 ≤ 2 - 8 * c ^ 2 + 96 * c ^ 4 := by nlinarith [sq_nonneg (c ^ 2 - 1 / 24)]
    have k3 : 0 ≤ (c - (3 * c ^ 2 + 1) / 4) * (2 - 8 * c ^ 2 + 96 * c ^ 4) :=
      mul_nonneg (by nlinarith) k2
    have k4 : 0 ≤ c ^ 6 := by positivity
    nlinarith [sq_nonneg (c ^ 2 - 565 / 3560)]

/-- No single frequency excludes the multipliers of the first plant. -/
theorem not_single_A : ¬ ExcludedBy 1 (response plantA) := by
  rintro ⟨w, lam, -, hw, hlam, ⟨r, hr⟩, hi⟩
  rw [Subsingleton.elim r 0] at hr
  have hl : 0 < lam 0 := lt_of_le_of_ne (hlam 0) hr.symm
  have hi' : ∀ i : ℤ, (response plantA (w 0) * exp (-(w 0 * (0 : ℤ) * I))).re ≤
      (response plantA (w 0) * exp (-(w 0 * i * I))).re := by
    intro i
    have := hi i
    simp only [weighted, Fin.sum_univ_one] at this
    exact le_of_mul_le_mul_left this hl
  set ω := w 0 with hω
  set c := Real.cos ω with hc
  have hc1 : c < 1 := by
    rw [hc, ← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (hw 0).2 (hw 0).1
  have hc2 : -1 ≤ c := Real.neg_one_le_cos ω
  have t0 : Real.cos (ω * 0) = 1 := by simp
  have t1 : Real.cos (ω * 1) = c := by simp [hc]
  have t2 : Real.cos (ω * 2) = 2 * c ^ 2 - 1 := by
    have := cos_step ω 1
    norm_num at this
    rw [this, hc]; ring
  have t3 : Real.cos (ω * 3) = 4 * c ^ 3 - 3 * c := by
    have := cos_step ω 2
    norm_num at this
    rw [this, t2, ← hc]; ring
  have t4 : Real.cos (ω * 4) = 8 * c ^ 4 - 8 * c ^ 2 + 1 := by
    have := cos_step ω 3
    norm_num at this
    rw [this, t3, t2]; ring
  have t5 : Real.cos (ω * 5) = 16 * c ^ 5 - 20 * c ^ 3 + 5 * c := by
    have := cos_step ω 4
    norm_num at this
    rw [this, t4, t3]; ring
  have t6 : Real.cos (ω * 6) = 32 * c ^ 6 - 48 * c ^ 4 + 18 * c ^ 2 - 1 := by
    have := cos_step ω 5
    norm_num at this
    rw [this, t5, t4]; ring
  have r0 : (response plantA ω * exp (-(ω * (0 : ℤ) * I))).re =
      3 + 5 * c - 32 * c ^ 2 - 44 * c ^ 3 + 56 * c ^ 4 + 48 * c ^ 5 := by
    rw [shift_A]
    norm_num
    rw [← hc, t2, t3, t4, t5]
    ring
  have r1 : (response plantA ω * exp (-(ω * (1 : ℤ) * I))).re =
      8 * c + 2 * (2 * c ^ 2 - 1) + 12 * (4 * c ^ 3 - 3 * c) + 4 * (8 * c ^ 4 - 8 * c ^ 2 + 1) +
        7 * (16 * c ^ 5 - 20 * c ^ 3 + 5 * c) + 3 * (32 * c ^ 6 - 48 * c ^ 4 + 18 * c ^ 2 - 1) := by
    rw [shift_A]
    norm_num
    rw [← hc, t2, t3, t4, t5, t6]
  have r2 : (response plantA ω * exp (-(ω * (-1 : ℤ) * I))).re =
      8 * c + 2 + 12 * c + 4 * (2 * c ^ 2 - 1) + 7 * (4 * c ^ 3 - 3 * c) +
        3 * (8 * c ^ 4 - 8 * c ^ 2 + 1) := by
    rw [shift_A]
    norm_num
    rw [← hc, t2, t3, t4]
  have h1 := hi' 1
  have h2 := hi' (-1)
  rw [r0, r1] at h1
  rw [r0, r2] at h2
  have hpos : 0 < 1 - c := by linarith
  have f1 : (1 - c) * (2 + 8 * c - 8 * c ^ 2 - 80 * c ^ 3 - 48 * c ^ 4) ≤ 0 := by nlinarith
  have f2 : (1 - c) * (4 + 2 * c - 56 * c ^ 2 - 8 * c ^ 3 + 160 * c ^ 4 + 96 * c ^ 5) ≤ 0 := by
    nlinarith
  have g1 : 2 + 8 * c - 8 * c ^ 2 - 80 * c ^ 3 - 48 * c ^ 4 ≤ 0 := by
    by_contra hcon
    push Not at hcon
    linarith [mul_pos hpos hcon]
  have g2 : 4 + 2 * c - 56 * c ^ 2 - 8 * c ^ 3 + 160 * c ^ 4 + 96 * c ^ 5 ≤ 0 := by
    by_contra hcon
    push Not at hcon
    linarith [mul_pos hpos hcon]
  exact poly_A hc2 hc1 g1 g2

theorem main : Statement := by
  obtain ⟨h1, h2, h3, h4⟩ := twoFreq_A
  refine ⟨6, plantA, not_hasSuitable h2 h3 h4 ?_ weighted_A_le,
    ⟨_, _, h1, h2, h3, h4, weighted_A_le⟩, not_single_A⟩
  rw [weighted_A_zero]
  norm_num

/-! ### The plant for odd monotone nonlinearities -/

/-- The impulse response `3, 0, 5, 0, 6, 0, 4, 0, 2`. -/
noncomputable def plantB : Fin 9 → ℝ := ![3, 0, 5, 0, 6, 0, 4, 0, 2]

theorem shift_B (ω : ℝ) (i : ℤ) : (response plantB ω * exp (-(ω * i * I))).re =
    3 * Real.cos (ω * i) + 5 * Real.cos (ω * (2 + i)) + 6 * Real.cos (ω * (4 + i)) +
      4 * Real.cos (ω * (6 + i)) + 2 * Real.cos (ω * (8 + i)) := by
  rw [re_response_shift]
  simp [plantB, Fin.sum_univ_succ]
  ring_nf

/-- The weighted sums of the second plant at `π/4` and `3π/4`. -/
theorem weighted_B (n : ℤ) : weighted (response plantB) ![Real.pi / 4, 3 * Real.pi / 4] ![1, 1] n =
    -2 * (Real.cos (Real.pi / 4 * n) + Real.sin (Real.pi / 4 * n)) *
      (1 - 2 * Real.cos (Real.pi / 4 * n) * Real.sin (Real.pi / 4 * n)) := by
  set x := Real.pi / 4 * n with hx
  have h1 : ∀ z : ℝ, Real.cos (z + Real.pi / 2) = -Real.sin z := Real.cos_add_pi_div_two
  have h2 : ∀ z : ℝ, Real.cos (z + Real.pi) = -Real.cos z := Real.cos_add_pi
  have h3 : ∀ z : ℝ, Real.cos (z + 3 * Real.pi / 2) = Real.sin z := fun z => by
    have : z + 3 * Real.pi / 2 = (z + Real.pi / 2) + Real.pi := by ring
    rw [this, h2, h1, neg_neg]
  have h4 : ∀ z : ℝ, Real.cos (z + 2 * Real.pi) = Real.cos z := Real.cos_add_two_pi
  have e1 : (response plantB (Real.pi / 4) * exp (-((Real.pi / 4 : ℝ) * n * I))).re =
      -Real.cos x - Real.sin x := by
    rw [shift_B, ← hx,
      show Real.pi / 4 * (2 + (n : ℝ)) = x + Real.pi / 2 by rw [hx]; ring,
      show Real.pi / 4 * (4 + (n : ℝ)) = x + Real.pi by rw [hx]; ring,
      show Real.pi / 4 * (6 + (n : ℝ)) = x + 3 * Real.pi / 2 by rw [hx]; ring,
      show Real.pi / 4 * (8 + (n : ℝ)) = x + 2 * Real.pi by rw [hx]; ring, h1, h2, h3, h4]
    ring
  have e2 : (response plantB (3 * Real.pi / 4) * exp (-((3 * Real.pi / 4 : ℝ) * n * I))).re =
      -Real.cos (3 * x) + Real.sin (3 * x) := by
    rw [shift_B,
      show 3 * Real.pi / 4 * (n : ℝ) = 3 * x by rw [hx]; ring,
      show 3 * Real.pi / 4 * (2 + (n : ℝ)) = 3 * x + 3 * Real.pi / 2 by rw [hx]; ring,
      show 3 * Real.pi / 4 * (4 + (n : ℝ)) = (3 * x + Real.pi) + 2 * Real.pi by rw [hx]; ring,
      show 3 * Real.pi / 4 * (6 + (n : ℝ)) = (3 * x + Real.pi / 2) + 2 * Real.pi + 2 * Real.pi by
        rw [hx]; ring,
      show 3 * Real.pi / 4 * (8 + (n : ℝ)) = 3 * x + 2 * Real.pi + 2 * Real.pi + 2 * Real.pi by
        rw [hx]; ring,
      h3, h4, h2, h4, h4, h1, h4, h4, h4]
    ring
  rw [weighted, Fin.sum_univ_two]
  change 1 * (response plantB (Real.pi / 4) * exp (-((Real.pi / 4 : ℝ) * n * I))).re +
    1 * (response plantB (3 * Real.pi / 4) * exp (-((3 * Real.pi / 4 : ℝ) * n * I))).re = _
  rw [e1, e2, Real.cos_three_mul, Real.sin_three_mul]
  linear_combination (-4 * (Real.sin x + Real.cos x)) * Real.sin_sq_add_cos_sq x

theorem weighted_B_zero :
    weighted (response plantB) ![Real.pi / 4, 3 * Real.pi / 4] ![1, 1] 0 = -2 := by
  rw [weighted_B]; simp

theorem weighted_B_le (n : ℤ) :
    weighted (response plantB) ![Real.pi / 4, 3 * Real.pi / 4] ![1, 1] 0 ≤
      -|weighted (response plantB) ![Real.pi / 4, 3 * Real.pi / 4] ![1, 1] n| := by
  rw [weighted_B_zero, weighted_B]
  set c := Real.cos (Real.pi / 4 * n) with hc
  set s := Real.sin (Real.pi / 4 * n) with hs
  have h1 : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have h4 : Real.sin (4 * (Real.pi / 4 * n)) = 0 := by
    have : 4 * (Real.pi / 4 * n) = n * Real.pi := by ring
    rw [this, Real.sin_int_mul_pi]
  have h5 : (2 * c * s) * (1 - (2 * c * s) ^ 2) = 0 := by
    have e : 4 * (Real.pi / 4 * n) = 2 * (2 * (Real.pi / 4 * n)) := by ring
    rw [e, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul, ← hc, ← hs] at h4
    have hc2 : (2 * c ^ 2 - 1) ^ 2 = 1 - (2 * c * s) ^ 2 := by
      linear_combination (4 * c ^ 2) * h1
    rw [← hc2]
    linear_combination (2 * c ^ 2 - 1) / 2 * h4
  have h6 : (-2 * (c + s) * (1 - 2 * c * s)) ^ 2 ≤ 2 ^ 2 := by
    have e : (-2 * (c + s) * (1 - 2 * c * s)) ^ 2 =
        4 * (1 - (2 * c * s) ^ 2) - 4 * ((2 * c * s) * (1 - (2 * c * s) ^ 2)) := by
      linear_combination (4 * (1 - 2 * c * s) ^ 2) * h1
    rw [e, h5]
    nlinarith [sq_nonneg (2 * c * s)]
  have h7 := abs_le_of_sq_le_sq h6 (by norm_num)
  linarith

theorem twoFreq_B : StrictMono ![Real.pi / 4, 3 * Real.pi / 4] ∧
    (∀ r, ![Real.pi / 4, 3 * Real.pi / 4] r ∈ Set.Ioc 0 Real.pi) ∧
    (∀ r, 0 ≤ ![(1 : ℝ), 1] r) ∧ ∃ r, ![(1 : ℝ), 1] r ≠ 0 := by
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_, 0, by simp⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    simp
    linarith
  · intro r
    fin_cases r
    · constructor <;> simp <;> linarith
    · constructor <;> simp <;> linarith
  · intro r
    fin_cases r <;> norm_num

/-- The polynomials of the second plant. -/
private theorem poly_R {y : ℝ} (h : y ≤ -1 / 5) :
    0 < -1 - 7 * y - 4 * y ^ 2 + 16 * y ^ 3 + 16 * y ^ 4 := by
  rcases le_total y (-3 / 4) with h3 | h3
  · have e : -1 - 7 * y - 4 * y ^ 2 + 16 * y ^ 3 + 16 * y ^ 4 = 5 / 16 + (-y - 3 / 4) +
        14 * (-y - 3 / 4) ^ 2 + 32 * (-y - 3 / 4) ^ 3 + 16 * (-y - 3 / 4) ^ 4 := by ring
    have hv : 0 ≤ -y - 3 / 4 := by linarith
    rw [e]
    positivity
  · have e : -1 - 7 * y - 4 * y ^ 2 + 16 * y ^ 3 + 16 * y ^ 4 = 16 * (y * (y + 3 / 5)) ^ 2 +
        (-y - 1 / 5) * ((3 / 4 + y) * (168 / 25 + 16 / 5 * y) + 17 / 125) + 22 / 625 := by ring
    have k1 : 0 ≤ (3 / 4 + y) * (168 / 25 + 16 / 5 * y) :=
      mul_nonneg (by linarith) (by linarith)
    have k2 : 0 ≤ (-y - 1 / 5) * ((3 / 4 + y) * (168 / 25 + 16 / 5 * y) + 17 / 125) :=
      mul_nonneg (by linarith) (by linarith)
    rw [e]
    positivity

private theorem poly_Q {y : ℝ} (h : -1 / 5 ≤ y) : 0 < 1 + 4 * y + 16 * y ^ 2 + 16 * y ^ 3 := by
  have e : 1 + 4 * y + 16 * y ^ 2 + 16 * y ^ 3 = 89 / 125 - 12 / 25 * (y + 1 / 5) +
      32 / 5 * (y + 1 / 5) ^ 2 + 16 * (y + 1 / 5) ^ 3 := by ring
  have hv : 0 ≤ y + 1 / 5 := by linarith
  have hv3 : 0 ≤ (y + 1 / 5) ^ 3 := by positivity
  rw [e]
  nlinarith [sq_nonneg (y + 1 / 5 - 3 / 80)]

private theorem poly_P {y : ℝ} (h : -1 / 5 ≤ y) :
    0 < -1 - 7 * y - 4 * y ^ 2 + 16 * y ^ 3 + 16 * y ^ 4 +
      2 * (1 + y) * (1 + 4 * y + 16 * y ^ 2 + 16 * y ^ 3) := by
  have hv : 0 ≤ y + 1 / 5 := by linarith
  have k1 := mul_nonneg hv (sq_nonneg (y + 1 / 5 - 17 / 100))
  have k2 := sq_nonneg ((y + 1 / 5) ^ 2 - 1 / 100)
  have e : -1 - 7 * y - 4 * y ^ 2 + 16 * y ^ 3 + 16 * y ^ 4 +
      2 * (1 + y) * (1 + 4 * y + 16 * y ^ 2 + 16 * y ^ 3) = 798 / 625 - 417 / 125 * (y + 1 / 5) -
        12 / 25 * (y + 1 / 5) ^ 2 + 208 / 5 * (y + 1 / 5) ^ 3 + 48 * (y + 1 / 5) ^ 4 := by
    ring
  rw [e]
  nlinarith [sq_nonneg (y + 1 / 5 - 17 / 100)]

/-- The end of the argument for the second plant, in terms of `c = cos ω`. -/
private theorem final_B {c y R Q : ℝ} (hc2 : -1 ≤ c) (hc1 : c < 1) (hy : y = 2 * c ^ 2 - 1)
    (hR : R = -1 - 7 * y - 4 * y ^ 2 + 16 * y ^ 3 + 16 * y ^ 4)
    (hQ : Q = 1 + 4 * y + 16 * y ^ 2 + 16 * y ^ 3) (hR0 : R ≤ 0)
    (m1 : R + (R * c - 2 * c * (1 - c ^ 2) * Q) ≤ 0)
    (m2 : R - (R * c - 2 * c * (1 - c ^ 2) * Q) ≤ 0) : False := by
  rcases le_total y (-1 / 5) with h | h
  · have hpos : 0 < R := by rw [hR]; exact poly_R h
    linarith
  · have hQ0 : 0 < Q := by rw [hQ]; exact poly_Q h
    have hP : 0 < R + 2 * (1 + y) * Q := by rw [hR, hQ]; exact poly_P h
    have hy' : 2 * (1 + y) = 4 * c ^ 2 := by rw [hy]; ring
    rw [hy'] at hP
    rcases le_total 0 c with h0 | h0
    · have k1 : (1 - c) * (R + 2 * c * (1 + c) * Q) = R - (R * c - 2 * c * (1 - c ^ 2) * Q) := by
        ring
      have k0 : 4 * c ^ 2 ≤ 2 * c * (1 + c) := by nlinarith
      have k2 : 4 * c ^ 2 * Q ≤ 2 * c * (1 + c) * Q := mul_le_mul_of_nonneg_right k0 hQ0.le
      have k3 : 0 < (1 - c) * (R + 2 * c * (1 + c) * Q) :=
        mul_pos (by linarith) (by linarith)
      linarith
    · rcases hc2.lt_or_eq with hlt | heq
      · have k1 : (1 + c) * (R - 2 * c * (1 - c) * Q) = R + (R * c - 2 * c * (1 - c ^ 2) * Q) := by
          ring
        have k0 : 4 * c ^ 2 ≤ -2 * c * (1 - c) := by nlinarith
        have k2 : 4 * c ^ 2 * Q ≤ -2 * c * (1 - c) * Q := mul_le_mul_of_nonneg_right k0 hQ0.le
        have k3 : 0 < (1 + c) * (R - 2 * c * (1 - c) * Q) :=
          mul_pos (by linarith) (by linarith)
        linarith
      · have hy3 : y = 1 := by rw [hy, ← heq]; norm_num
        rw [hR, hy3] at hR0
        norm_num at hR0

/-- No single frequency excludes the odd multipliers of the second plant. -/
theorem not_single_B : ¬ OddExcludedBy 1 (response plantB) := by
  rintro ⟨w, lam, -, hw, hlam, ⟨r, hr⟩, hi⟩
  rw [Subsingleton.elim r 0] at hr
  have hl : 0 < lam 0 := lt_of_le_of_ne (hlam 0) hr.symm
  set ω := w 0 with hω
  have hi' : ∀ i : ℤ, (response plantB ω * exp (-(ω * (0 : ℤ) * I))).re ≤
      -|(response plantB ω * exp (-(ω * i * I))).re| := by
    intro i
    have := hi i
    rw [weighted, weighted, Fin.sum_univ_one, Fin.sum_univ_one, abs_mul, abs_of_pos hl] at this
    refine le_of_mul_le_mul_left ?_ hl
    rw [mul_neg]
    exact this
  set c := Real.cos ω with hc
  have hc1 : c < 1 := by
    rw [hc, ← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (hw 0).2 (hw 0).1
  have hc2 : -1 ≤ c := Real.neg_one_le_cos ω
  have t0 : Real.cos (ω * 0) = 1 := by simp
  have t1 : Real.cos (ω * 1) = c := by simp [hc]
  have t2 : Real.cos (ω * 2) = 2 * c ^ 2 - 1 := by
    have := cos_step ω 1
    norm_num at this
    rw [this, hc]; ring
  have t3 : Real.cos (ω * 3) = 4 * c ^ 3 - 3 * c := by
    have := cos_step ω 2
    norm_num at this
    rw [this, t2, ← hc]; ring
  have t4 : Real.cos (ω * 4) = 8 * c ^ 4 - 8 * c ^ 2 + 1 := by
    have := cos_step ω 3
    norm_num at this
    rw [this, t3, t2]; ring
  have t5 : Real.cos (ω * 5) = 16 * c ^ 5 - 20 * c ^ 3 + 5 * c := by
    have := cos_step ω 4
    norm_num at this
    rw [this, t4, t3]; ring
  have t6 : Real.cos (ω * 6) = 32 * c ^ 6 - 48 * c ^ 4 + 18 * c ^ 2 - 1 := by
    have := cos_step ω 5
    norm_num at this
    rw [this, t5, t4]; ring
  have t7 : Real.cos (ω * 7) = 64 * c ^ 7 - 112 * c ^ 5 + 56 * c ^ 3 - 7 * c := by
    have := cos_step ω 6
    norm_num at this
    rw [this, t6, t5]; ring
  have t8 : Real.cos (ω * 8) = 128 * c ^ 8 - 256 * c ^ 6 + 160 * c ^ 4 - 32 * c ^ 2 + 1 := by
    have := cos_step ω 7
    norm_num at this
    rw [this, t7, t6]; ring
  have t9 : Real.cos (ω * 9) = 256 * c ^ 9 - 576 * c ^ 7 + 432 * c ^ 5 - 120 * c ^ 3 + 9 * c := by
    have := cos_step ω 8
    norm_num at this
    rw [this, t8, t7]; ring
  set y := 2 * c ^ 2 - 1 with hy
  set R := -1 - 7 * y - 4 * y ^ 2 + 16 * y ^ 3 + 16 * y ^ 4 with hR
  set Q := 1 + 4 * y + 16 * y ^ 2 + 16 * y ^ 3 with hQ
  have r0 : (response plantB ω * exp (-(ω * (0 : ℤ) * I))).re = R := by
    rw [shift_B]
    norm_num
    rw [t2, t4, t6, t8, hR, hy]
    ring
  have r1 : (response plantB ω * exp (-(ω * (1 : ℤ) * I))).re =
      R * c - 2 * c * (1 - c ^ 2) * Q := by
    rw [shift_B]
    norm_num
    rw [← hc, t3, t5, t7, t9, hR, hQ, hy]
    ring
  have hR0 : R ≤ 0 := by
    have := hi' 0
    rw [r0] at this
    exact this.trans (neg_nonpos.2 (abs_nonneg _))
  have h1 := hi' 1
  rw [r0, r1] at h1
  have habs1 := le_abs_self (R * c - 2 * c * (1 - c ^ 2) * Q)
  have habs2 := neg_abs_le (R * c - 2 * c * (1 - c ^ 2) * Q)
  have m1 : R + (R * c - 2 * c * (1 - c ^ 2) * Q) ≤ 0 := by linarith
  have m2 : R - (R * c - 2 * c * (1 - c ^ 2) * Q) ≤ 0 := by linarith
  exact final_B hc2 hc1 hy hR hQ hR0 m1 m2

theorem odd_main : OddStatement := by
  obtain ⟨h1, h2, h3, h4⟩ := twoFreq_B
  exact ⟨9, plantB, not_hasSuitable_odd h2 h3 h4 weighted_B_le,
    ⟨_, _, h1, h2, h3, h4, weighted_B_le⟩, not_single_B⟩

end ZamesFalbFrequencies

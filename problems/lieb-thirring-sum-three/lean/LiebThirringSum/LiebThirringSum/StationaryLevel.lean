import LiebThirringSum.SoftBoxCertificate

/-!
# The stationary constant level and the trapezoid family

On the Dirichlet box `[0, 1]` the constant potential `W = ((P + 1)π)²` has the exact form
certificate `e_k = √2 sin((k + 1)πy)`, `λ_k = ((k + 1)π)² - ((P + 1)π)²`, `k < P`: it is the
deflated Dirichlet inequality `sine_tail`. Its dual value at a density with `N = ∫₀¹ φ²` is
`π² F_P(N)`, `F_P(N) = (P + 1)² (N - P) + P (P + 1) (2P + 1)/6`, and
`F_{Q+1}(N) - F_Q(N) = (2Q + 3)(N - Q - 1)`: the dual value is stationary in the level at
`P = ⌊N⌋`, where `F_P(N)` is the chord of the convex cubic `N³/3 + N²/2 + N/6` and lies above
it. Hence every `1`-periodic `φ` with `φ 0 = 0` and `K₃^cl X³ ≤ π² (N⁵ + 3N⁴/2 + N³/2)`
satisfies `JointLattice φ`.

The trapezoid family `φ_{A,a}(y) = √A min(1, t/a, (1 - t)/a)`, `t = fract y`, `0 < a ≤ 1/2`,
has `N = A (1 - 4a/3)` and `X = A^{5/3} (1 - 20a/13)`; the soft box is `φ_{13, 3/26}`. One
certificate serves a whole region of the family: the stationary level for every `(A, a)` with
`K₃^cl A² q³ ≤ π² (A² p⁵ + 3A p⁴/2 + p³/2)`, `p = 1 - 4a/3`, `q = 1 - 20a/13` (in particular
for every member with `N ≤ 1`), and the soft box certificate for every `(A, a)`, `a ≤ 1/8`,
in its cone.

* `sineBox_certificate`: the certificate of the constant level for every `P`;
* `sineValue_succ_sub`, `sineValue_le_floor`: the stationary level;
* `jointLattice_of_sineLevel`, `jointLattice_of_cubic`;
* `trapPhi_sq_integral`, `trapPhi_rpow_integral`, `trapPhi_softW_integral`;
* `jointLattice_trapezoid`, `jointLattice_trapezoid_of_le_one`, `jointLattice_trapezoid_soft`;
* `softPhi_eq_trapPhi`, `jointLattice_softPhi_of_family`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- The constant level `((P + 1)π)²`. -/
noncomputable def sineLevel (P : ℕ) : ℝ := (((P : ℝ) + 1) * π) ^ 2

/-- The test functions `√2 sin((k + 1)πy)` on `[0, 1]`, extended by `0` through the clamp. -/
noncomputable def sineMode (P : ℕ) (k : Fin P) (x : ℝ) : ℂ :=
  ((√2 * Real.sin ((((k : ℕ) + 1 : ℕ) : ℝ) * π * max 0 (min x 1)) : ℝ) : ℂ)

/-- The levels `((k + 1)π)² - ((P + 1)π)²`. -/
noncomputable def sineLam (P : ℕ) (k : Fin P) : ℝ := ((((k : ℕ) : ℝ) + 1) * π) ^ 2 - sineLevel P

theorem sineMode_of_mem {P : ℕ} {k : Fin P} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    sineMode P k x = ((√2 * Real.sin ((((k : ℕ) + 1 : ℕ) : ℝ) * π * x) : ℝ) : ℂ) := by
  rw [sineMode, min_eq_left hx.2, max_eq_right hx.1]

theorem sineMode_continuous (P : ℕ) (k : Fin P) : Continuous (sineMode P k) := by
  have h : Continuous fun x : ℝ ↦
      √2 * Real.sin ((((k : ℕ) + 1 : ℕ) : ℝ) * π * max 0 (min x 1)) := by
    fun_prop
  exact Complex.continuous_ofReal.comp h

theorem sineMode_zero (P : ℕ) (k : Fin P) (x : ℝ) (hx : x ∉ Ioo (0 : ℝ) 1) :
    sineMode P k x = 0 := by
  rcases le_or_gt x 0 with h | h
  · have hc : max 0 (min x 1) = 0 := by
      rw [min_eq_left (by linarith), max_eq_left h]
    rw [sineMode, hc, mul_zero, Real.sin_zero, mul_zero, Complex.ofReal_zero]
  · have h1 : 1 ≤ x := by
      by_contra h'
      exact hx ⟨h, not_le.1 h'⟩
    have hc : max 0 (min x 1) = 1 := by
      rw [min_eq_right h1, max_eq_right zero_le_one]
    rw [sineMode, hc, mul_one, Real.sin_nat_mul_pi, mul_zero, Complex.ofReal_zero]

theorem sineMode_norm (P : ℕ) (k : Fin P) : ∫ x in (0 : ℝ)..1, ‖sineMode P k x‖ ^ 2 ≤ 1 := by
  have h : ∫ x in (0 : ℝ)..1, ‖sineMode P k x‖ ^ 2
      = ∫ x in (0 : ℝ)..1, 2 * (Real.sin ((((k : ℕ) + 1 : ℕ) : ℝ) * π * x)
          * Real.sin ((((k : ℕ) + 1 : ℕ) : ℝ) * π * x)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [sineMode_of_mem hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [h, intervalIntegral.integral_const_mul, integral_sin_mul_sin, if_pos rfl]
  norm_num

theorem sineMode_inner (P : ℕ) (k : Fin P) {v : ℝ → ℂ} :
    ∫ x in (0 : ℝ)..1, starRingEnd ℂ (sineMode P k x) * v x
      = ((√2 : ℝ) : ℂ) * sineCoeff v ((k : ℕ) + 1) := by
  have h : ∀ x ∈ uIcc (0 : ℝ) 1, starRingEnd ℂ (sineMode P k x) * v x
      = ((√2 : ℝ) : ℂ) * ((Real.sin ((((k : ℕ) + 1 : ℕ) : ℝ) * π * x) : ℂ) * v x) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    rw [sineMode_of_mem hx, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul, sineCoeff]

/-- The constant level `((P + 1)π)²` has the form certificate of the first `P` sine modes with the
levels `((k + 1)π)² - ((P + 1)π)²`, for every `P`. -/
theorem sineBox_certificate (P : ℕ) :
    BoxCertificate (fun _ ↦ sineLevel P) (sineMode P) (sineLam P) := by
  refine ⟨intervalIntegrable_const, sineMode_continuous P, sineMode_zero P, sineMode_norm P,
    fun k ↦ ?_, ?_⟩
  · have hk : (((k : ℕ) : ℝ) + 1) * π ≤ ((P : ℝ) + 1) * π := by
      have hkP : ((k : ℕ) : ℝ) ≤ P := by exact_mod_cast k.2.le
      nlinarith [Real.pi_pos]
    have h0 : 0 ≤ (((k : ℕ) : ℝ) + 1) * π := by positivity
    have h2 := pow_le_pow_left₀ h0 hk 2
    simp only [sineLam, sineLevel]
    linarith
  intro S v v' hS hv hd hi hi2 h0 h1
  beta_reduce
  have ht := sine_tail hS hv hd hi hi2 h0 h1 P
  rw [mul_sub] at ht
  have hterm : ∀ k : Fin P,
      sineLam P k * ‖∫ x in (0 : ℝ)..1, starRingEnd ℂ (sineMode P k x) * v x‖ ^ 2
        = ((((k : ℕ) : ℝ) + 1) * π) ^ 2 * (2 * ‖sineCoeff v ((k : ℕ) + 1)‖ ^ 2)
          - sineLevel P * (2 * ‖sineCoeff v ((k : ℕ) + 1)‖ ^ 2) := by
    intro k
    rw [sineMode_inner P k, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sineLam]
    ring
  have hsum : ∑ k : Fin P,
      sineLam P k * ‖∫ x in (0 : ℝ)..1, starRingEnd ℂ (sineMode P k x) * v x‖ ^ 2
        = ∑ k ∈ Finset.range P, ((((k : ℝ) + 1) * π) ^ 2 * (2 * ‖sineCoeff v (k + 1)‖ ^ 2)
          - sineLevel P * (2 * ‖sineCoeff v (k + 1)‖ ^ 2)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (((k : ℝ) + 1) * π) ^ 2
      * (2 * ‖sineCoeff v (k + 1)‖ ^ 2) - sineLevel P * (2 * ‖sineCoeff v (k + 1)‖ ^ 2)) P]
    exact Finset.sum_congr rfl fun k _ ↦ hterm k
  rw [hsum, intervalIntegral.integral_const_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [sineLevel]
  linarith

/-- `∑_{k < P} (k + 1)² = P (P + 1)(2P + 1)/6`. -/
theorem sum_sq_succ (P : ℕ) :
    ∑ k ∈ Finset.range P, ((k : ℝ) + 1) ^ 2 = (P : ℝ) * (P + 1) * (2 * P + 1) / 6 := by
  induction P with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The dual value of the constant level `((P + 1)π)²` at the particle number `N`:
`π² ((P + 1)² (N - P) + P (P + 1)(2P + 1)/6)`. -/
noncomputable def sineValue (P : ℕ) (N : ℝ) : ℝ :=
  π ^ 2 * (((P : ℝ) + 1) ^ 2 * (N - P) + (P : ℝ) * (P + 1) * (2 * P + 1) / 6)

theorem sineLam_sum (P : ℕ) (N : ℝ) :
    sineLevel P * N + ∑ k : Fin P, sineLam P k = sineValue P N := by
  have h := Fin.sum_univ_eq_sum_range (fun k ↦ (((k : ℝ) + 1) * π) ^ 2 - sineLevel P) P
  have e : ∑ k ∈ Finset.range P, (((k : ℝ) + 1) * π) ^ 2
      = π ^ 2 * ∑ k ∈ Finset.range P, ((k : ℝ) + 1) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [sineLam]
  rw [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, e,
    sum_sq_succ, sineLevel, sineValue]
  ring

/-- The step of the dual value in the level: `F_{Q+1}(N) - F_Q(N) = (2Q + 3)(N - Q - 1)`. -/
theorem sineValue_succ_sub (Q : ℕ) (N : ℝ) :
    sineValue (Q + 1) N - sineValue Q N = π ^ 2 * (2 * Q + 3) * (N - Q - 1) := by
  unfold sineValue
  push_cast
  ring

/-- The stationary level `P = ⌊N⌋` maximizes the dual value over all constant levels. -/
theorem sineValue_le_floor {N : ℝ} (hN : 0 ≤ N) (Q : ℕ) : sineValue Q N ≤ sineValue ⌊N⌋₊ N := by
  set P := ⌊N⌋₊ with hP
  have h1 : (P : ℝ) ≤ N := Nat.floor_le hN
  have h2 : N < P + 1 := Nat.lt_floor_add_one N
  have up : ∀ R : ℕ, R < P → sineValue R N ≤ sineValue (R + 1) N := by
    intro R hR
    have hR1 : (R : ℝ) + 1 ≤ P := by exact_mod_cast hR
    have hs := sineValue_succ_sub R N
    have hpos : 0 ≤ π ^ 2 * (2 * (R : ℝ) + 3) * (N - R - 1) :=
      mul_nonneg (mul_nonneg (sq_nonneg π) (by positivity)) (by linarith)
    linarith
  have down : ∀ R : ℕ, P ≤ R → sineValue (R + 1) N ≤ sineValue R N := by
    intro R hR
    have hR1 : (P : ℝ) ≤ R := by exact_mod_cast hR
    have hs := sineValue_succ_sub R N
    have hneg : π ^ 2 * (2 * (R : ℝ) + 3) * (N - R - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg π) (by positivity)) (by linarith)
    linarith
  rcases le_total Q P with hQ | hQ
  · have key : ∀ m : ℕ, sineValue (P - m) N ≤ sineValue P N := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rcases Nat.lt_or_ge m P with hm | hm
        · have e : P - m = P - (m + 1) + 1 := by omega
          have hu := up (P - (m + 1)) (by omega)
          rw [e] at ih
          linarith
        · have e : P - (m + 1) = P - m := by omega
          rw [e]
          exact ih
    have hk := key (P - Q)
    rwa [Nat.sub_sub_self hQ] at hk
  · induction Q, hQ using Nat.le_induction with
    | base => exact le_rfl
    | succ R hR ih => exact (down R hR).trans ih

/-- The dual law of the constant level: a `1`-periodic `φ` with `φ 0 = 0` and
`K₃^cl X³ ≤ 3 N² π² F_P(N)` for one level `P` satisfies `JointLattice φ`. -/
theorem jointLattice_of_sineLevel {φ : ℝ → ℝ} (hper : Function.Periodic φ 1) (hz : φ 0 = 0)
    (P : ℕ) (h : Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
      ≤ 3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2 * sineValue P (∫ x in (0 : ℝ)..1, φ x ^ 2)) :
    JointLattice φ := by
  refine jointLattice_of_boxCertificate hper hz (sineBox_certificate P) ?_
  have e : ∫ x in (0 : ℝ)..1, sineLevel P * φ x ^ 2
      = sineLevel P * ∫ x in (0 : ℝ)..1, φ x ^ 2 := intervalIntegral.integral_const_mul _ _
  rw [e, sineLam_sum]
  exact h

/-- The chord of the cubic: `N³/3 + N²/2 + N/6 ≤ F_P(N)` at the stationary level `P = ⌊N⌋`. -/
theorem cubic_le_sineValue {N : ℝ} (hN : 0 ≤ N) :
    π ^ 2 * (N ^ 3 / 3 + N ^ 2 / 2 + N / 6) ≤ sineValue ⌊N⌋₊ N := by
  set P := ⌊N⌋₊ with hP
  have h1 : (P : ℝ) ≤ N := Nat.floor_le hN
  have h2 : N < P + 1 := Nat.lt_floor_add_one N
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have e : ((P : ℝ) + 1) ^ 2 * (N - P) + (P : ℝ) * (P + 1) * (2 * P + 1) / 6
      - (N ^ 3 / 3 + N ^ 2 / 2 + N / 6)
      = (N - P) * (P + 1 - N) * (P + (2 * (N - P) + 5) / 6) := by ring
  have hprod : 0 ≤ (N - P) * (P + 1 - N) * (P + (2 * (N - P) + 5) / 6) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have key : N ^ 3 / 3 + N ^ 2 / 2 + N / 6
      ≤ ((P : ℝ) + 1) ^ 2 * (N - P) + (P : ℝ) * (P + 1) * (2 * P + 1) / 6 := by linarith
  unfold sineValue
  exact mul_le_mul_of_nonneg_left key (sq_nonneg π)

/-- The stationary level for every Dirichlet-separated density: a `1`-periodic `φ` with
`φ 0 = 0` and `K₃^cl X³ ≤ π² (N⁵ + 3N⁴/2 + N³/2)` satisfies `JointLattice φ`. -/
theorem jointLattice_of_cubic {φ : ℝ → ℝ} (hper : Function.Periodic φ 1) (hz : φ 0 = 0)
    (h : Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
      ≤ π ^ 2 * ((∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 5 + 3 / 2 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 4
        + 1 / 2 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 3)) :
    JointLattice φ := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, ∫ x in (0 : ℝ)..1, φ x ^ 2 = N := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    rw [← hN]
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _
  refine jointLattice_of_sineLevel hper hz ⌊N⌋₊ ?_
  rw [hN] at h ⊢
  have hc := cubic_le_sineValue hN0
  have hN2 : 0 ≤ 3 * N ^ 2 := by positivity
  calc _ ≤ _ := h
    _ = 3 * N ^ 2 * (π ^ 2 * (N ^ 3 / 3 + N ^ 2 / 2 + N / 6)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc hN2

/-- The trapezoid profile `min(1, t/a, (1 - t)/a)`. -/
noncomputable def trapProfile (a t : ℝ) : ℝ := min 1 (min (t / a) ((1 - t) / a))

/-- The trapezoid family of period `1`: `√A` times the profile of the fractional part. -/
noncomputable def trapPhi (A a y : ℝ) : ℝ := √A * trapProfile a (Int.fract y)

theorem trapProfile_continuous (a : ℝ) : Continuous (trapProfile a) := by
  unfold trapProfile
  fun_prop

theorem trapProfile_zero {a : ℝ} (ha : 0 < a) : trapProfile a 0 = 0 := by
  rw [trapProfile, zero_div, sub_zero, min_eq_left (by positivity : (0 : ℝ) ≤ 1 / a),
    min_eq_right zero_le_one]

theorem trapProfile_one {a : ℝ} (ha : 0 < a) : trapProfile a 1 = 0 := by
  rw [trapProfile, sub_self, zero_div, min_eq_right (by positivity : (0 : ℝ) ≤ 1 / a),
    min_eq_right zero_le_one]

theorem trapPhi_periodic (A a : ℝ) : Function.Periodic (trapPhi A a) 1 := fun y ↦ by
  simp only [trapPhi, Int.fract_add_one]

theorem trapPhi_zero {A a : ℝ} (ha : 0 < a) : trapPhi A a 0 = 0 := by
  rw [trapPhi, Int.fract_zero, trapProfile_zero ha, mul_zero]

theorem trapPhi_sq_of_mem {A a y : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hy : y ∈ Icc (0 : ℝ) 1) :
    trapPhi A a y ^ 2 = A * trapProfile a y ^ 2 := by
  have e : trapPhi A a y = √A * trapProfile a y := by
    rcases eq_or_lt_of_le hy.2 with h | h
    · rw [h, trapPhi, Int.fract_one, trapProfile_zero ha, trapProfile_one ha]
    · rw [trapPhi, Int.fract_eq_self.2 ⟨hy.1, h⟩]
  rw [e, mul_pow, Real.sq_sqrt hA]

theorem trapProfile_left {a t : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2) (ht : t ∈ Icc 0 a) :
    trapProfile a t = t / a := by
  have h1 : t / a ≤ (1 - t) / a := div_le_div_of_nonneg_right (by linarith [ht.2]) ha.le
  have h2 : t / a ≤ 1 := (div_le_one ha).2 ht.2
  rw [trapProfile, min_eq_left h1, min_eq_right h2]

theorem trapProfile_mid {a t : ℝ} (ha : 0 < a) (ht : t ∈ Icc a (1 - a)) : trapProfile a t = 1 := by
  have h1 : 1 ≤ t / a := (one_le_div ha).2 ht.1
  have h2 : 1 ≤ (1 - t) / a := (one_le_div ha).2 (by linarith [ht.2])
  rw [trapProfile, min_eq_left (le_min h1 h2)]

theorem trapProfile_right {a t : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2) (ht : t ∈ Icc (1 - a) 1) :
    trapProfile a t = (1 - t) / a := by
  have h1 : (1 - t) / a ≤ t / a := div_le_div_of_nonneg_right (by linarith [ht.1]) ha.le
  have h2 : (1 - t) / a ≤ 1 := (div_le_one ha).2 (by linarith [ht.1])
  rw [trapProfile, min_eq_right h1, min_eq_right h2]

/-- The integrals of `H ∘ g_a` over `[0, 1]` through the ramp integral `a ∫₀¹ H`. -/
theorem integral_trapProfile {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2) {H : ℝ → ℝ}
    (hH : Continuous H) :
    ∫ t in (0 : ℝ)..1, H (trapProfile a t)
      = 2 * (a * ∫ u in (0 : ℝ)..1, H u) + (1 - 2 * a) * H 1 := by
  have hc : Continuous fun t ↦ H (trapProfile a t) := hH.comp (trapProfile_continuous a)
  have ii : ∀ α β : ℝ, IntervalIntegrable (fun t ↦ H (trapProfile a t)) volume α β :=
    fun α β ↦ hc.intervalIntegrable α β
  have ramp : ∫ t in (0 : ℝ)..a, H (t / a) = a * ∫ u in (0 : ℝ)..1, H u := by
    rw [intervalIntegral.integral_comp_div H ha.ne', zero_div, div_self ha.ne', smul_eq_mul]
  have hleft : ∫ t in (0 : ℝ)..a, H (trapProfile a t) = a * ∫ u in (0 : ℝ)..1, H u := by
    rw [← ramp]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le ha.le] at ht
    simp only [trapProfile_left ha ha2 ht]
  have hmid : ∫ t in a..1 - a, H (trapProfile a t) = (1 - 2 * a) * H 1 := by
    have e : ∫ t in a..1 - a, H (trapProfile a t) = ∫ _ in a..1 - a, H 1 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by linarith)] at ht
      simp only [trapProfile_mid ha ht]
    rw [e, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hright : ∫ t in 1 - a..1, H (trapProfile a t) = a * ∫ u in (0 : ℝ)..1, H u := by
    have e : ∫ t in 1 - a..1, H (trapProfile a t) = ∫ t in 1 - a..1, H ((1 - t) / a) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by linarith)] at ht
      simp only [trapProfile_right ha ha2 ht]
    rw [e, intervalIntegral.integral_comp_sub_left (fun s ↦ H (s / a)) 1, sub_self,
      sub_sub_cancel, ramp]
  have h0 := intervalIntegral.integral_add_adjacent_intervals (ii 0 a) (ii a (1 - a))
  have h1 := intervalIntegral.integral_add_adjacent_intervals (ii 0 (1 - a)) (ii (1 - a) 1)
  linarith

/-- The zone integrals of `H ∘ g_a` over `[0, 1/8]` and `[7/8, 1]` for `a ≤ 1/8`. -/
theorem integral_trapProfile_zone {a : ℝ} (ha : 0 < a) (ha8 : a ≤ 1 / 8) {H : ℝ → ℝ}
    (hH : Continuous H) :
    (∫ t in (0 : ℝ)..1 / 8, H (trapProfile a t))
        = a * (∫ u in (0 : ℝ)..1, H u) + (1 / 8 - a) * H 1 ∧
      (∫ t in (7 / 8 : ℝ)..1, H (trapProfile a t))
        = a * (∫ u in (0 : ℝ)..1, H u) + (1 / 8 - a) * H 1 := by
  have ha2 : a ≤ 1 / 2 := by linarith
  have hc : Continuous fun t ↦ H (trapProfile a t) := hH.comp (trapProfile_continuous a)
  have ii : ∀ α β : ℝ, IntervalIntegrable (fun t ↦ H (trapProfile a t)) volume α β :=
    fun α β ↦ hc.intervalIntegrable α β
  have ramp : ∫ t in (0 : ℝ)..a, H (t / a) = a * ∫ u in (0 : ℝ)..1, H u := by
    rw [intervalIntegral.integral_comp_div H ha.ne', zero_div, div_self ha.ne', smul_eq_mul]
  have hleft : ∫ t in (0 : ℝ)..a, H (trapProfile a t) = a * ∫ u in (0 : ℝ)..1, H u := by
    rw [← ramp]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le ha.le] at ht
    simp only [trapProfile_left ha ha2 ht]
  have hmid : ∀ α β : ℝ, a ≤ α → α ≤ β → β ≤ 1 - a →
      ∫ t in α..β, H (trapProfile a t) = (β - α) * H 1 := by
    intro α β h1 h2 h3
    have e : ∫ t in α..β, H (trapProfile a t) = ∫ _ in α..β, H 1 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le h2] at ht
      simp only [trapProfile_mid (t := t) ha ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    rw [e, intervalIntegral.integral_const, smul_eq_mul]
  have hright : ∫ t in 1 - a..1, H (trapProfile a t) = a * ∫ u in (0 : ℝ)..1, H u := by
    have e : ∫ t in 1 - a..1, H (trapProfile a t) = ∫ t in 1 - a..1, H ((1 - t) / a) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by linarith)] at ht
      simp only [trapProfile_right ha ha2 ht]
    rw [e, intervalIntegral.integral_comp_sub_left (fun s ↦ H (s / a)) 1, sub_self,
      sub_sub_cancel, ramp]
  have h2 := intervalIntegral.integral_add_adjacent_intervals (ii 0 a) (ii a (1 / 8))
  have h3 := intervalIntegral.integral_add_adjacent_intervals (ii (7 / 8) (1 - a)) (ii (1 - a) 1)
  have m2 := hmid a (1 / 8) le_rfl ha8 (by linarith)
  have m3 := hmid (7 / 8) (1 - a) (by linarith) (by linarith) le_rfl
  refine ⟨by linarith, by linarith⟩

theorem trapPhi_sq_integral {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (ha2 : a ≤ 1 / 2) :
    ∫ x in (0 : ℝ)..1, trapPhi A a x ^ 2 = A * (1 - 4 * a / 3) := by
  have e : ∫ x in (0 : ℝ)..1, trapPhi A a x ^ 2 = ∫ x in (0 : ℝ)..1, A * trapProfile a x ^ 2 := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    exact trapPhi_sq_of_mem hA ha hy
  have hp := integral_trapProfile ha ha2 (H := fun s ↦ A * s ^ 2) (by fun_prop)
  have hu : ∫ u in (0 : ℝ)..1, A * u ^ 2 = A / 3 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  rw [e, hp, hu]
  ring

/-- `(A^{5/3})³ = A⁵` for `A ≥ 0`. -/
theorem rpow_five_thirds_pow_three {A : ℝ} (hA : 0 ≤ A) : (A ^ ((5 : ℝ) / 3)) ^ 3 = A ^ 5 := by
  rw [← Real.rpow_mul_natCast hA, show (5 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

theorem trapPhi_rpow_integral {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (ha2 : a ≤ 1 / 2) :
    ∫ x in (0 : ℝ)..1, (trapPhi A a x ^ 2) ^ ((5 : ℝ) / 3)
      = A ^ ((5 : ℝ) / 3) * (1 - 20 * a / 13) := by
  have e : ∫ x in (0 : ℝ)..1, (trapPhi A a x ^ 2) ^ ((5 : ℝ) / 3)
      = ∫ x in (0 : ℝ)..1, (A * trapProfile a x ^ 2) ^ ((5 : ℝ) / 3) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    simp only [trapPhi_sq_of_mem hA ha hy]
  have hH : Continuous fun s : ℝ ↦ (A * s ^ 2) ^ ((5 : ℝ) / 3) :=
    (continuous_const.mul (continuous_pow 2)).rpow_const fun _ ↦ Or.inr (by norm_num)
  have hp := integral_trapProfile ha ha2 hH
  have hu : ∫ u in (0 : ℝ)..1, (A * u ^ 2) ^ ((5 : ℝ) / 3) = A ^ ((5 : ℝ) / 3) * (3 / 13) := by
    have h : ∀ u ∈ uIcc (0 : ℝ) 1,
        (A * u ^ 2) ^ ((5 : ℝ) / 3) = A ^ ((5 : ℝ) / 3) * (u ^ 2) ^ ((5 : ℝ) / 3) :=
      fun u _ ↦ Real.mul_rpow hA (sq_nonneg u)
    rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul,
      integral_sq_rpow_unit]
  rw [e, hp, hu, one_pow, mul_one]
  ring

theorem trapPhi_softW_integral {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (ha8 : a ≤ 1 / 8) :
    ∫ x in (0 : ℝ)..1, softW x * trapPhi A a x ^ 2
      = 16731 / 10 * (A * (1 - 4 * a / 3)) - 5746 / 5 * (A * (1 / 4 - 4 * a / 3)) := by
  have e : ∫ x in (0 : ℝ)..1, softW x * trapPhi A a x ^ 2
      = ∫ x in (0 : ℝ)..1, softW x * (A * trapProfile a x ^ 2) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    simp only [trapPhi_sq_of_mem hA ha hy]
  obtain ⟨-, hW⟩ := integral_softW_mul (f := fun y ↦ A * trapProfile a y ^ 2)
    (continuous_const.mul ((trapProfile_continuous a).pow 2))
  have hp := integral_trapProfile ha (by linarith) (H := fun s ↦ A * s ^ 2) (by fun_prop)
  obtain ⟨z1, z2⟩ := integral_trapProfile_zone ha ha8 (H := fun s ↦ A * s ^ 2) (by fun_prop)
  have hu : ∫ u in (0 : ℝ)..1, A * u ^ 2 = A / 3 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  rw [e, hW, hp, z1, z2, hu]
  ring

/-- The stationary level on the trapezoid family: `JointLattice φ_{A,a}` whenever
`K₃^cl A² q³ ≤ π² (A² p⁵ + 3A p⁴/2 + p³/2)`, `p = 1 - 4a/3`, `q = 1 - 20a/13`. -/
theorem jointLattice_trapezoid {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    (h : Kcl3 * A ^ 2 * (1 - 20 * a / 13) ^ 3
      ≤ π ^ 2 * (A ^ 2 * (1 - 4 * a / 3) ^ 5 + 3 / 2 * A * (1 - 4 * a / 3) ^ 4
        + 1 / 2 * (1 - 4 * a / 3) ^ 3)) :
    JointLattice (trapPhi A a) := by
  refine jointLattice_of_cubic (trapPhi_periodic A a) (trapPhi_zero ha) ?_
  rw [trapPhi_sq_integral hA ha ha2, trapPhi_rpow_integral hA ha ha2, mul_pow,
    rpow_five_thirds_pow_three hA]
  have hA3 : 0 ≤ A ^ 3 := pow_nonneg hA 3
  calc Kcl3 * (A ^ 5 * (1 - 20 * a / 13) ^ 3)
      = A ^ 3 * (Kcl3 * A ^ 2 * (1 - 20 * a / 13) ^ 3) := by ring
    _ ≤ A ^ 3 * (π ^ 2 * (A ^ 2 * (1 - 4 * a / 3) ^ 5 + 3 / 2 * A * (1 - 4 * a / 3) ^ 4
        + 1 / 2 * (1 - 4 * a / 3) ^ 3)) := mul_le_mul_of_nonneg_left h hA3
    _ = _ := by ring

/-- Every member of the trapezoid family with at most one particle per period,
`N = A (1 - 4a/3) ≤ 1`, satisfies `JointLattice`: `13 q = 15 p - 2` and
`6561 p⁵ - (15 p - 2)³ = (3p - 1)² (729 p³ + 486 p² - 132 p + 8)` give `q³ ≤ 3 p⁵` on
`p ≥ 1/3`. -/
theorem jointLattice_trapezoid_of_le_one {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    (hN : A * (1 - 4 * a / 3) ≤ 1) : JointLattice (trapPhi A a) := by
  refine jointLattice_trapezoid hA ha ha2 ?_
  set p := 1 - 4 * a / 3 with hp
  set q := 1 - 20 * a / 13 with hq
  have hp3 : 1 / 3 ≤ p := by rw [hp]; linarith
  have hp0 : 0 < p := by linarith
  have hq13 : 13 * q = 15 * p - 2 := by rw [hp, hq]; ring
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  have hQ : 0 ≤ 729 * p ^ 3 + 486 * p ^ 2 - 132 * p + 8 := by
    nlinarith [mul_nonneg hp0.le (by linarith : (0 : ℝ) ≤ 486 * p - 132), pow_pos hp0 3]
  have hpoly : 2197 * q ^ 3 ≤ 6561 * p ^ 5 := by
    have h13 : 2197 * q ^ 3 = (15 * p - 2) ^ 3 := by rw [← hq13]; ring
    have e : 6561 * p ^ 5 - 2197 * q ^ 3
        = (3 * p - 1) ^ 2 * (729 * p ^ 3 + 486 * p ^ 2 - 132 * p + 8) := by
      rw [h13]
      ring
    have hm := mul_nonneg (sq_nonneg (3 * p - 1)) hQ
    linarith
  have hq3 : q ^ 3 ≤ 3 * p ^ 5 := by nlinarith [pow_pos hp0 5]
  have hK0 : 0 ≤ Kcl3 := by unfold Kcl3; positivity
  have hKq : Kcl3 * q ^ 3 ≤ π ^ 2 * (3 * p ^ 5) :=
    mul_le_mul Kcl3_lt_pi_sq.le hq3 (pow_nonneg hq0 3) (sq_nonneg π)
  have hx0 : 0 ≤ A * p := mul_nonneg hA hp0.le
  have hx2 : 2 * (A * p) ^ 2 ≤ 3 / 2 * (A * p) + 1 / 2 := by nlinarith
  have hstep1 : Kcl3 * (A * p) ^ 2 * q ^ 3 ≤ π ^ 2 * (3 * p ^ 5) * (A * p) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hKq (sq_nonneg (A * p))
    linarith
  have hstep2 : π ^ 2 * (3 * p ^ 5) * (A * p) ^ 2
      ≤ π ^ 2 * p ^ 5 * ((A * p) ^ 2 + 3 / 2 * (A * p) + 1 / 2) := by
    have hm := mul_le_mul_of_nonneg_left hx2 (mul_nonneg (sq_nonneg π) (pow_nonneg hp0.le 5))
    nlinarith [hm]
  have hp2 : 0 < p ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hp2
  calc p ^ 2 * (Kcl3 * A ^ 2 * q ^ 3) = Kcl3 * (A * p) ^ 2 * q ^ 3 := by ring
    _ ≤ π ^ 2 * (3 * p ^ 5) * (A * p) ^ 2 := hstep1
    _ ≤ π ^ 2 * p ^ 5 * ((A * p) ^ 2 + 3 / 2 * (A * p) + 1 / 2) := hstep2
    _ = p ^ 2 * (π ^ 2 * (A ^ 2 * p ^ 5 + 3 / 2 * A * p ^ 4 + 1 / 2 * p ^ 3)) := by ring

/-- The cone of the soft box certificate on the trapezoid family: for `a ≤ 1/8`,
`K₃^cl A³ q³ ≤ 3 p² (A (w₀ p - d (1/4 - 4a/3)) + ∑ λ)` gives `JointLattice φ_{A,a}`. -/
theorem jointLattice_trapezoid_soft {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (ha8 : a ≤ 1 / 8)
    (h : Kcl3 * A ^ 3 * (1 - 20 * a / 13) ^ 3
      ≤ 3 * (1 - 4 * a / 3) ^ 2 * (A * (16731 / 10 * (1 - 4 * a / 3)
        - 5746 / 5 * (1 / 4 - 4 * a / 3)) - 115258684 / 10000)) :
    JointLattice (trapPhi A a) := by
  have ha2 : a ≤ 1 / 2 := by linarith
  refine jointLattice_of_boxCertificate (trapPhi_periodic A a) (trapPhi_zero ha)
    softBox_certificate ?_
  rw [trapPhi_sq_integral hA ha ha2, trapPhi_rpow_integral hA ha ha2,
    trapPhi_softW_integral hA ha ha8, softLam_sum, mul_pow, rpow_five_thirds_pow_three hA]
  have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
  calc Kcl3 * (A ^ 5 * (1 - 20 * a / 13) ^ 3)
      = A ^ 2 * (Kcl3 * A ^ 3 * (1 - 20 * a / 13) ^ 3) := by ring
    _ ≤ A ^ 2 * (3 * (1 - 4 * a / 3) ^ 2 * (A * (16731 / 10 * (1 - 4 * a / 3)
        - 5746 / 5 * (1 / 4 - 4 * a / 3)) - 115258684 / 10000)) :=
      mul_le_mul_of_nonneg_left h hA2
    _ = _ := by ring

/-- The soft box is the member `(A, a) = (13, 3/26)` of the trapezoid family. -/
theorem softPhi_eq_trapPhi : softPhi = trapPhi 13 (3 / 26) := by
  funext y
  rw [softPhi, trapPhi, softProfile, trapProfile,
    show Int.fract y / (3 / 26) = 26 / 3 * Int.fract y by ring,
    show (1 - Int.fract y) / (3 / 26) = 26 / 3 * (1 - Int.fract y) by ring]

/-- The soft box lies in the cone of its certificate on the trapezoid family. -/
theorem jointLattice_softPhi_of_family : JointLattice softPhi := by
  rw [softPhi_eq_trapPhi]
  refine jointLattice_trapezoid_soft (by norm_num) (by norm_num) (by norm_num) ?_
  have hK := Kcl3_le
  nlinarith

end LiebThirringSum

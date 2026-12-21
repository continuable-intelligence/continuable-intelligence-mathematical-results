import Mathlib

/-!
# The Lambert fraction of `coth 1`

Adapted from the integrals of our value-one result, with `exp x` replaced by `exp (2 x)`.

* `J k = ∫₀¹ (x (1 - x))^k e^(2x) dx`, `J 0 = (e² - 1)/2`, `J 1 = 1/2`;
* `(k + 1)(k + 2) J k = (k + 2)(4k + 6) J (k + 1) + 4 J (k + 2)`;
* `seqK2 0 = e² + 1`, `seqK2 (n + 1) = 2^(n+1) J n / n!`, and
  `seqK2 n = (2n + 1) seqK2 (n + 1) + seqK2 (n + 2)`; `seqK2 0 / seqK2 1 = coth 1`.
-/

set_option autoImplicit false

open MeasureTheory intervalIntegral

namespace HarmonicIntervalTwo

/-- The integrand `(x (1 - x))^k e^(2x)`. -/
noncomputable def bump2 (k : ℕ) (x : ℝ) : ℝ := (x * (1 - x)) ^ k * Real.exp (2 * x)

/-- `J k = ∫₀¹ (x (1 - x))^k e^(2x) dx`. -/
noncomputable def J (k : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, bump2 k x

/-- The normalised integrals, preceded by `e² + 1`. -/
noncomputable def seqK2 : ℕ → ℝ
  | 0 => Real.exp 2 + 1
  | n + 1 => 2 ^ (n + 1) * J n / n.factorial

theorem continuous_bump2 (k : ℕ) : Continuous (bump2 k) := by
  unfold bump2
  fun_prop

theorem intervalIntegrable_bump2 (k : ℕ) : IntervalIntegrable (bump2 k) volume 0 1 :=
  (continuous_bump2 k).intervalIntegrable 0 1

theorem J_pos (k : ℕ) : 0 < J k := by
  refine intervalIntegral_pos_of_pos_on (intervalIntegrable_bump2 k) ?_ one_pos
  intro x hx
  have h1 : 0 < x := hx.1
  have h2 : 0 < 1 - x := sub_pos.2 hx.2
  unfold bump2
  positivity

theorem hasDerivAt_exp2 (x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (Real.exp (2 * x) * 2) x := by
  have := ((hasDerivAt_id x).const_mul 2).exp
  simpa using this

theorem J_zero : J 0 = (Real.exp 2 - 1) / 2 := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Real.exp (2 * x) / 2) (bump2 0 x) x := by
    intro x _
    convert! (hasDerivAt_exp2 x).div_const 2 using 1
    unfold bump2
    ring
  unfold J
  rw [integral_eq_sub_of_hasDerivAt h (intervalIntegrable_bump2 0)]
  norm_num
  ring

theorem J_one : J 1 = 1 / 2 := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => (x - x ^ 2 / 2 - 1 / 2) * Real.exp (2 * x)) (bump2 1 x) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2 - 1 / 2) (1 - x) x := by
      have := ((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).div_const 2)).sub_const (1 / 2)
      convert! this using 1
      simp
    convert! h1.mul (hasDerivAt_exp2 x) using 1
    unfold bump2
    ring
  unfold J
  rw [integral_eq_sub_of_hasDerivAt h (intervalIntegrable_bump2 1)]
  norm_num

theorem hasDerivAt_primitive2 (k : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (((k : ℝ) + 2) * (x * (1 - x)) ^ (k + 1) * (1 - 2 * x)
      - 2 * (x * (1 - x)) ^ (k + 2)) * Real.exp (2 * x))
      (((k : ℝ) + 1) * (k + 2) * bump2 k x - ((k : ℝ) + 2) * (4 * k + 6) * bump2 (k + 1) x
        - 4 * bump2 (k + 2) x) x := by
  have hw : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * x) x := by
    convert! (hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1) using 1
    simp only [id_eq]
    ring
  have hl : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) x := by
    convert! ((hasDerivAt_id x).const_mul 2).const_sub 1 using 1
    ring
  have h1 := ((hw.pow (k + 1)).const_mul ((k : ℝ) + 2)).mul hl
  have h2 := (h1.sub ((hw.pow (k + 2)).const_mul 2)).mul (hasDerivAt_exp2 x)
  convert! h2 using 1
  unfold bump2
  simp only [Nat.add_sub_cancel, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply,
    show k + 2 - 1 = k + 1 from rfl, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

theorem J_rec (k : ℕ) :
    ((k : ℝ) + 1) * (k + 2) * J k = ((k : ℝ) + 2) * (4 * k + 6) * J (k + 1) + 4 * J (k + 2) := by
  have i0 := (intervalIntegrable_bump2 k).const_mul (((k : ℝ) + 1) * (k + 2))
  have i1 := (intervalIntegrable_bump2 (k + 1)).const_mul (((k : ℝ) + 2) * (4 * k + 6))
  have i2 := (intervalIntegrable_bump2 (k + 2)).const_mul (4 : ℝ)
  have h := integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_primitive2 k x)
    ((i0.sub i1).sub i2)
  rw [integral_sub (i0.sub i1) i2, integral_sub i0 i1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  simp only [mul_zero, sub_zero, sub_self, zero_mul, mul_one, ne_eq, Nat.succ_ne_zero,
    not_false_eq_true, zero_pow] at h
  unfold J
  linarith

/-- The three-term recurrence: partial quotients `2n + 1`. -/
theorem seqK2_rec (n : ℕ) : seqK2 n = (2 * n + 1) * seqK2 (n + 1) + seqK2 (n + 2) := by
  cases n with
  | zero =>
    simp only [seqK2, J_zero, J_one]
    norm_num
    ring
  | succ k =>
    have h := J_rec k
    have h4 : (0 : ℝ) < k.factorial := by positivity
    simp only [seqK2, Nat.factorial_succ]
    push_cast
    field_simp
    linear_combination (2 : ℝ) ^ k * 2 * h

theorem seqK2_pos (n : ℕ) : 0 < seqK2 n := by
  cases n with
  | zero => simp only [seqK2]; positivity
  | succ n =>
    have := J_pos n
    simp only [seqK2]
    positivity

theorem seqK2_succ_lt (n : ℕ) : seqK2 (n + 1) < seqK2 n := by
  have h := seqK2_rec n
  have h1 := seqK2_pos (n + 1)
  have h2 := seqK2_pos (n + 2)
  have h3 : (1 : ℝ) ≤ 2 * n + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  nlinarith

/-- `coth 1 = (e² + 1)/(e² - 1)`. -/
noncomputable def cothOne : ℝ := (Real.exp 2 + 1) / (Real.exp 2 - 1)

theorem exp_two_gt : 7.389056 < Real.exp 2 := by
  have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_one_gt_d9
  rw [h]
  nlinarith

theorem exp_two_lt : Real.exp 2 < 7.389057 := by
  have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_one_gt_d9
  rw [h]
  nlinarith

theorem cothOne_eq_div : cothOne = seqK2 0 / seqK2 1 := by
  simp only [seqK2, J_zero, cothOne]
  norm_num
  have : Real.exp 2 - 1 ≠ 0 := by have := exp_two_gt; linarith
  field_simp

theorem cothOne_eq : cothOne = Real.cosh 1 / Real.sinh 1 := by
  have h1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h3 : Real.exp 1 * Real.exp 1 - 1 ≠ 0 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    nlinarith
  have h4 : Real.exp 1 - (Real.exp 1)⁻¹ ≠ 0 := by
    intro h
    apply h3
    field_simp at h
    linarith
  unfold cothOne
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, h2]
  field_simp

end HarmonicIntervalTwo

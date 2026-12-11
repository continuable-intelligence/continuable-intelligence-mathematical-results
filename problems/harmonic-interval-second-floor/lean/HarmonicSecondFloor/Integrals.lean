import Mathlib

set_option autoImplicit false

open MeasureTheory intervalIntegral

namespace HarmonicSecondFloor

/-- The integrand `(x (1 - x)) ^ n * exp x`. -/
noncomputable def bump (n : ℕ) (x : ℝ) : ℝ := (x * (1 - x)) ^ n * Real.exp x

/-- The integral of the integrand over the unit interval. -/
noncomputable def bumpInt (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, bump n x

/-- The normalised integrals, preceded by `e + 1`. -/
noncomputable def seqK : ℕ → ℝ
  | 0 => Real.exp 1 + 1
  | n + 1 => bumpInt n / n.factorial

theorem continuous_bump (n : ℕ) : Continuous (bump n) := by
  unfold bump
  fun_prop

theorem intervalIntegrable_bump (n : ℕ) : IntervalIntegrable (bump n) volume 0 1 :=
  (continuous_bump n).intervalIntegrable 0 1

theorem bumpInt_pos (n : ℕ) : 0 < bumpInt n := by
  refine intervalIntegral_pos_of_pos_on (intervalIntegrable_bump n) ?_ one_pos
  intro x hx
  have h1 : 0 < x := hx.1
  have h2 : 0 < 1 - x := sub_pos.2 hx.2
  unfold bump
  positivity

theorem bumpInt_succ_lt (n : ℕ) : bumpInt (n + 1) < bumpInt n := by
  rw [← sub_pos]
  unfold bumpInt
  rw [← integral_sub (intervalIntegrable_bump n) (intervalIntegrable_bump (n + 1))]
  refine intervalIntegral_pos_of_pos_on
    ((intervalIntegrable_bump n).sub (intervalIntegrable_bump (n + 1))) ?_ one_pos
  intro x hx
  have h1 : 0 < x := hx.1
  have h2 : 0 < 1 - x := sub_pos.2 hx.2
  have h3 : bump n x - bump (n + 1) x
      = (x * (1 - x)) ^ n * (1 - x + x * x) * Real.exp x := by
    unfold bump
    ring
  rw [h3]
  positivity

theorem bumpInt_zero : bumpInt 0 = Real.exp 1 - 1 := by
  unfold bumpInt
  have h : bump 0 = Real.exp := by
    funext x
    simp [bump]
  rw [h, integral_exp, Real.exp_zero]

theorem bumpInt_one : bumpInt 1 = 3 - Real.exp 1 := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => (-x ^ 2 + 3 * x - 3) * Real.exp x) (bump 1 x) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 + 3 * x - 3) (-(2 * x) + 3) x := by
      have := (((hasDerivAt_id x).pow 2).neg.add ((hasDerivAt_id x).const_mul 3)).sub_const 3
      convert! this using 1
      simp
    convert! h1.mul (Real.hasDerivAt_exp x) using 1
    unfold bump
    ring
  unfold bumpInt
  rw [integral_eq_sub_of_hasDerivAt h (intervalIntegrable_bump 1)]
  simp only [Real.exp_zero]
  ring

theorem hasDerivAt_primitive (k : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (((k : ℝ) + 2) * (x * (1 - x)) ^ (k + 1) * (1 - 2 * x)
      - (x * (1 - x)) ^ (k + 2)) * Real.exp x)
      (((k : ℝ) + 1) * (k + 2) * bump k x - ((k : ℝ) + 2) * (4 * k + 6) * bump (k + 1) x
        - bump (k + 2) x) x := by
  have hw : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * x) x := by
    convert! (hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1) using 1
    simp only [id_eq]
    ring
  have hl : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) x := by
    convert! ((hasDerivAt_id x).const_mul 2).const_sub 1 using 1
    ring
  have h1 := ((hw.pow (k + 1)).const_mul ((k : ℝ) + 2)).mul hl
  have h2 := (h1.sub (hw.pow (k + 2))).mul (Real.hasDerivAt_exp x)
  convert! h2 using 1
  unfold bump
  simp only [Nat.add_sub_cancel, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply,
    show k + 2 - 1 = k + 1 from rfl, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

theorem bumpInt_rec (k : ℕ) :
    ((k : ℝ) + 1) * (k + 2) * bumpInt k
      = ((k : ℝ) + 2) * (4 * k + 6) * bumpInt (k + 1) + bumpInt (k + 2) := by
  have i0 := (intervalIntegrable_bump k).const_mul (((k : ℝ) + 1) * (k + 2))
  have i1 := (intervalIntegrable_bump (k + 1)).const_mul (((k : ℝ) + 2) * (4 * k + 6))
  have i2 := intervalIntegrable_bump (k + 2)
  have h := integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_primitive k x)
    ((i0.sub i1).sub i2)
  rw [integral_sub (i0.sub i1) i2, integral_sub i0 i1,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  simp only [mul_zero, sub_zero, sub_self, zero_mul, mul_one, ne_eq, Nat.succ_ne_zero,
    not_false_eq_true, zero_pow] at h
  unfold bumpInt
  linarith

theorem seqK_pos (n : ℕ) : 0 < seqK n := by
  cases n with
  | zero => simp only [seqK]; positivity
  | succ n =>
    have := bumpInt_pos n
    simp only [seqK]
    positivity

theorem seqK_succ_lt (n : ℕ) : seqK (n + 1) < seqK n := by
  cases n with
  | zero => simp [seqK, bumpInt_zero]; linarith
  | succ n =>
    have h1 := bumpInt_succ_lt n
    have h2 := bumpInt_pos (n + 1)
    have h3 : (0 : ℝ) < n.factorial := by positivity
    simp only [seqK, Nat.factorial_succ, Nat.cast_mul]
    calc bumpInt (n + 1) / (((n + 1 : ℕ) : ℝ) * n.factorial)
        ≤ bumpInt (n + 1) / n.factorial := by
          refine div_le_div_of_nonneg_left h2.le h3 (le_mul_of_one_le_left h3.le ?_)
          exact_mod_cast Nat.le_add_left 1 n
      _ < bumpInt n / n.factorial := (div_lt_div_iff_of_pos_right h3).2 h1

/-- The three-term recurrence. -/
theorem seqK_rec (n : ℕ) : seqK n = (4 * n + 2) * seqK (n + 1) + seqK (n + 2) := by
  cases n with
  | zero =>
    simp [seqK, bumpInt_zero, bumpInt_one]
    ring
  | succ k =>
    have h := bumpInt_rec k
    have h3 : (n : ℕ) → (0 : ℝ) < n.factorial := fun n => by positivity
    have h4 := h3 k
    simp only [seqK, Nat.factorial_succ]
    push_cast
    field_simp
    linarith

end HarmonicSecondFloor

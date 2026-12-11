import QutritSuperactivation.Statement

/-! The integer inequality and its logarithmic form. -/

set_option autoImplicit false

open Real

namespace QutritSuperactivation

/-- `∏ n ^ n` over a list. -/
def powProd (l : List ℕ) : ℕ := (l.map fun n => n ^ n).prod

/-- `∑ n log n` over a list. -/
noncomputable def logSum (l : List ℕ) : ℝ := (l.map fun n : ℕ => (n : ℝ) * log n).sum

theorem powProd_pos (l : List ℕ) : 0 < powProd l := by
  induction l with
  | nil => simp [powProd]
  | cons a t ih =>
    have e : powProd (a :: t) = a ^ a * powProd t := by simp [powProd]
    rw [e]
    exact Nat.mul_pos Nat.pow_self_pos ih

theorem log_powProd (l : List ℕ) : log (powProd l : ℝ) = logSum l := by
  induction l with
  | nil => simp [powProd, logSum]
  | cons a t ih =>
    have e : powProd (a :: t) = a ^ a * powProd t := by simp [powProd]
    have h1 : ((a ^ a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.pow_self_pos (n := a)).ne'
    have h2 : ((powProd t : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (powProd_pos t).ne'
    rw [e, Nat.cast_mul, log_mul h1 h2, ih, Nat.cast_pow, log_pow]
    simp [logSum]

/-- The integer inequality behind the certificate. -/
theorem int_ineq :
    32 * powProd [756, 360, 27, 220, 216, 24, 291, 110, 108, 30, 144] ≤
      powProd [330, 324, 54, 435, 504, 240, 7, 252, 120, 20] := by
  decide +kernel

/-- The logarithmic form of the integer inequality. -/
theorem log_ineq :
    5 * log 2 + logSum [756, 360, 27, 220, 216, 24, 291, 110, 108, 30, 144] ≤
      logSum [330, 324, 54, 435, 504, 240, 7, 252, 120, 20] := by
  have h := int_ineq
  generalize [756, 360, 27, 220, 216, 24, 291, 110, 108, 30, 144] = l at h ⊢
  generalize [330, 324, 54, 435, 504, 240, 7, 252, 120, 20] = r at h ⊢
  have hl : ((powProd l : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (powProd_pos l).ne'
  have h' : ((32 : ℕ) : ℝ) * (powProd l : ℝ) ≤ (powProd r : ℝ) := by exact_mod_cast h
  have h3 := log_le_log (mul_pos (by norm_num) (by exact_mod_cast powProd_pos l)) h'
  rw [log_mul (by norm_num) hl, log_powProd, log_powProd] at h3
  have h4 : log ((32 : ℕ) : ℝ) = 5 * log 2 := by
    rw [show ((32 : ℕ) : ℝ) = 2 ^ 5 by norm_num, log_pow]
    norm_num
  linarith

end QutritSuperactivation

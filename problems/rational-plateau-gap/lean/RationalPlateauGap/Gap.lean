import RationalPlateauGap.Statement

/-!
# The Liouville gap between a rational number and a quadratic irrationality

`b² · A (a/b - e)(a/b - e') = A a² + B a b + C b²` is a nonzero integer, hence at least one in
absolute value.
-/

set_option autoImplicit false

namespace RationalPlateauGap

/-- Liouville gap between a rational `a/b` and the roots of an integer quadratic that does not
vanish at `a/b`. -/
theorem rat_quadratic_gap {A B C a : ℤ} {b : ℕ} (hb : 0 < b) {e e' : ℝ}
    (hfac : ∀ x : ℝ, (A : ℝ) * x ^ 2 + B * x + C = A * (x - e) * (x - e'))
    (hne : A * a ^ 2 + B * a * b + C * b ^ 2 ≠ 0) :
    1 ≤ (b : ℝ) ^ 2 * |(A : ℝ)| * |(a : ℝ) / b - e| * |(a : ℝ) / b - e'| := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have key : ((A * a ^ 2 + B * a * b + C * b ^ 2 : ℤ) : ℝ) =
      (b : ℝ) ^ 2 * (A * ((a : ℝ) / b - e) * ((a : ℝ) / b - e')) := by
    rw [← hfac]
    push_cast
    field_simp
  have h1 : (1 : ℝ) ≤ |((A * a ^ 2 + B * a * b + C * b ^ 2 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  rw [key] at h1
  calc (1 : ℝ) ≤ _ := h1
    _ = _ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (b : ℝ) ^ 2)]
      ring

theorem gapStatement : GapStatement :=
  fun _ _ _ _ _ hb _ _ hfac hne => rat_quadratic_gap hb hfac hne

end RationalPlateauGap

import QuadraticLine.Statement

/-!
# Satisfiability of the hypotheses
-/

set_option autoImplicit false

namespace QuadraticLine

open scoped QuadraticAlgebra

/-- The line `α_k = ω + k` of any ring `ℤ[ω]` is primitive of determinant `-1`. -/
theorem witness_line (a b : ℤ) :
    IsCoprime (1 : QuadraticAlgebra ℤ a b).re (1 : QuadraticAlgebra ℤ a b).im ∧
      IsCoprime (⟨0, 1⟩ : QuadraticAlgebra ℤ a b) 1 ∧
        lineDet (⟨0, 1⟩ : QuadraticAlgebra ℤ a b) 1 ≠ 0 := by
  refine ⟨?_, isCoprime_one_right, ?_⟩
  · simpa using isCoprime_one_left (x := (0 : ℤ))
  · simp [lineDet]

/-- The ring of discriminant `-3`. -/
theorem witness_disc_three : ¬ IsSquare ((1 : ℤ) ^ 2 + 4 * (-1)) := by
  rintro ⟨x, hx⟩
  nlinarith [mul_self_nonneg x]

/-- The ring of discriminant `-7`. -/
theorem witness_disc_seven : ¬ IsSquare ((1 : ℤ) ^ 2 + 4 * (-2)) := by
  rintro ⟨x, hx⟩
  nlinarith [mul_self_nonneg x]

/-- The real quadratic ring of discriminant `5`. -/
theorem witness_disc_five : ¬ IsSquare ((1 : ℤ) ^ 2 + 4 * 1) := by
  rintro ⟨x, hx⟩
  have h1 : x < 3 := by nlinarith
  have h2 : -3 < x := by nlinarith
  interval_cases x <;> omega

/-- A line with a nontrivial direction in the ring of discriminant `-7`. -/
theorem witness_line' :
    IsCoprime (⟨2, 1⟩ : QuadraticAlgebra ℤ (-2) 1).re (⟨2, 1⟩ : QuadraticAlgebra ℤ (-2) 1).im ∧
      IsCoprime (⟨1, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ⟨2, 1⟩ ∧
        lineDet (⟨1, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ⟨2, 1⟩ ≠ 0 := by
  refine ⟨isCoprime_one_right, ⟨-1, 1, ?_⟩, ?_⟩
  · ext <;> simp
  · simp [lineDet]

/-- The hypotheses of `Statement` are satisfiable. -/
theorem statement_witness : ∃ a b : ℤ, ∃ (_ : ¬ IsSquare (b ^ 2 + 4 * a)),
    ∃ α₀ δ : QuadraticAlgebra ℤ a b, ∃ (_ : IsCoprime δ.re δ.im) (_ : IsCoprime α₀ δ)
      (_ : lineDet α₀ δ ≠ 0), True :=
  ⟨-2, 1, witness_disc_seven, ⟨1, 1⟩, ⟨2, 1⟩, witness_line'.1, witness_line'.2.1,
    witness_line'.2.2, trivial⟩

end QuadraticLine

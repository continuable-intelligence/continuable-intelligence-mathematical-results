import Mathlib

set_option autoImplicit false

namespace HarmonicInterval

/-- The intervals `[a, b]` of positive integers for which the sum of the reciprocals and one more
unit fraction `1 / k` is equal to `1`, and for which `gcd (2 a - 1) (2 b + 1)` is at most `G`. -/
def solutions (G : ℕ) : Set (ℕ × ℕ) :=
  {x | 1 ≤ x.1 ∧ x.1 ≤ x.2 ∧ Nat.gcd (2 * x.1 - 1) (2 * x.2 + 1) ≤ G ∧
    ∃ k : ℕ, 1 ≤ k ∧ ∑ m ∈ Finset.Icc x.1 x.2, (1 : ℚ) / m + 1 / k = 1}

/-- For every bound `G` on the greatest common divisor there are only finitely many solutions. -/
def Statement : Prop :=
  ∀ G : ℕ, (solutions G).Finite

/-- The number of solutions with right end at most `X`, without any condition on the greatest
common divisor, is `O(√(log X / log log X))`. -/
def CountStatement : Prop :=
  ∃ C : ℝ, ∀ X : ℕ, 3 ≤ X →
    (({x : ℕ × ℕ | 1 ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ X ∧
      ∃ k : ℕ, 1 ≤ k ∧ ∑ m ∈ Finset.Icc x.1 x.2, (1 : ℚ) / m + 1 / k = 1}.ncard : ℕ) : ℝ)
      ≤ C * √(Real.log X / Real.log (Real.log X))

end HarmonicInterval

import Mathlib

set_option autoImplicit false

namespace HarmonicIntervalTwo

/-- The intervals `[a, b]` of positive integers for which the sum of the reciprocals and one more
unit fraction `1 / k` is equal to `2`, and for which `gcd (2 a - 1) (2 b + 1)` is at most `G`. -/
def solutions (G : ℕ) : Set (ℕ × ℕ) :=
  {x | 1 ≤ x.1 ∧ x.1 ≤ x.2 ∧ Nat.gcd (2 * x.1 - 1) (2 * x.2 + 1) ≤ G ∧
    ∃ k : ℕ, 1 ≤ k ∧ ∑ m ∈ Finset.Icc x.1 x.2, (1 : ℚ) / m + 1 / k = 2}

/-- For every bound `G` on the greatest common divisor there are only finitely many solutions. -/
def Statement : Prop :=
  ∀ G : ℕ, (solutions G).Finite

end HarmonicIntervalTwo

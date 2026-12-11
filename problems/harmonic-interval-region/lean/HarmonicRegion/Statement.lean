import Mathlib

set_option autoImplicit false

namespace HarmonicRegion

/-- The intervals `[a, b]` of positive integers for which the sum of the reciprocals and one more
unit fraction `1 / k` is equal to `1`. -/
def solutions : Set (ℕ × ℕ) :=
  {x | 1 ≤ x.1 ∧ x.1 ≤ x.2 ∧
    ∃ k : ℕ, 1 ≤ k ∧ ∑ m ∈ Finset.Icc x.1 x.2, (1 : ℚ) / m + 1 / k = 1}

/-- Every solution is one of the three known ones, or the logarithm of its right end exceeds
`10 ^ 1000`. -/
def Statement : Prop :=
  ∀ x ∈ solutions, x = (2, 2) ∨ x = (2, 3) ∨ x = (3, 6) ∨ (10 : ℝ) ^ 1000 < Real.log x.2

/-- The three known pairs are solutions. -/
def Converse : Prop :=
  (2, 2) ∈ solutions ∧ (2, 3) ∈ solutions ∧ (3, 6) ∈ solutions

end HarmonicRegion

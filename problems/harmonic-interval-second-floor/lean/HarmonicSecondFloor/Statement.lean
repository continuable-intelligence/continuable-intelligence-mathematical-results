import Mathlib

set_option autoImplicit false

namespace HarmonicSecondFloor

/-- The intervals `[a, b]` of positive integers for which the sum of the reciprocals and one more
unit fraction `1 / k` is equal to `1`. -/
def solutions : Set (ℕ × ℕ) :=
  {x | 1 ≤ x.1 ∧ x.1 ≤ x.2 ∧
    ∃ k : ℕ, 1 ≤ k ∧ ∑ m ∈ Finset.Icc x.1 x.2, (1 : ℚ) / m + 1 / k = 1}

/-- The number of solutions with right end at most `X` is `O(log log X)`. -/
def Statement : Prop :=
  ∃ C : ℝ, ∀ X : ℕ, 3 ≤ X →
    (({x : ℕ × ℕ | x ∈ solutions ∧ x.2 ≤ X}.ncard : ℕ) : ℝ) ≤ C * Real.log (Real.log X)

/-- For all but finitely many solutions `[a, b]` with `d = gcd (2 a - 1) (2 b + 1)` there is an
index `n` such that `(a + b) / (b - a + 1)` is the `n`-th convergent of `coth (1 / 2)` and
`d ^ 2 / (4 n + 6)` is a convergent of `sinh 1 / 6`. -/
def ConvergentStatement : Prop :=
  {x : ℕ × ℕ | x ∈ solutions ∧ ¬ ∃ n m : ℕ,
    ((x.1 + x.2 : ℚ) / ((x.2 : ℚ) - x.1 + 1) : ℚ) =
      (Real.cosh (1 / 2) / Real.sinh (1 / 2)).convergent n ∧
    ((Nat.gcd (2 * x.1 - 1) (2 * x.2 + 1) : ℚ) ^ 2 / (4 * n + 6) : ℚ) =
      (Real.sinh 1 / 6).convergent m}.Finite

end HarmonicSecondFloor

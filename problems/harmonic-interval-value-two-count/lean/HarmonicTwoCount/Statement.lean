import Mathlib

set_option autoImplicit false

/-!
# Intervals completed to the integer `2` by one unit fraction, with no condition on the gcd

Erdős and Graham (1980, p. 34) wrote that they "can not even show that `Σ_{a,b} + 1/n` is an
integer only a finite number of times", where `Σ_{a,b} = 1/a + 1/(a+1) + ⋯ + 1/b`. This file
states two results on the slice of that question at the integer value `2`, without any condition
on `gcd (2 a - 1) (2 b + 1)`:

* `Statement`: the number of intervals `[a, b]` with `b ≤ X` for which some unit fraction `1 / k`
  completes the sum to `2` is `O(log log X)`;
* `ConvergentStatement`: with `d = gcd (2 a - 1) (2 b + 1)`, the fraction `(a + b) / (b - a + 1)`
  is a convergent of `coth 1`, with index `n` say, and
  `(2 n + 3) ^ 3 (d ^ 2 - (sinh 2 / 6) (2 n + 3 + 2 / (2 n + 3))) → sinh 2`
  along the solutions: for every `ε > 0` all but finitely many solutions are within `ε`.
-/

namespace HarmonicTwoCount

/-- The intervals `[a, b]` of positive integers for which the sum of the reciprocals and one more
unit fraction `1 / k` is equal to `2`. -/
def solutions : Set (ℕ × ℕ) :=
  {x | 1 ≤ x.1 ∧ x.1 ≤ x.2 ∧
    ∃ k : ℕ, 1 ≤ k ∧ ∑ m ∈ Finset.Icc x.1 x.2, (1 : ℚ) / m + 1 / k = 2}

/-- The number of solutions with right end at most `X`, without any condition on the greatest
common divisor, is `O(log log X)`. -/
def Statement : Prop :=
  ∃ C : ℝ, ∀ X : ℕ, 3 ≤ X →
    (({x : ℕ × ℕ | x ∈ solutions ∧ x.2 ≤ X}.ncard : ℕ) : ℝ) ≤ C * Real.log (Real.log X)

/-- For every `ε > 0` and all but finitely many solutions `[a, b]`, with
`d = gcd (2 a - 1) (2 b + 1)`, there is an index `n` such that `(a + b) / (b - a + 1)` is the
`n`-th convergent of `coth 1` and
`|(2 n + 3) ^ 3 (d ^ 2 - (sinh 2 / 6) (2 n + 3 + 2 / (2 n + 3))) - sinh 2| ≤ ε`. -/
def ConvergentStatement : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {x : ℕ × ℕ | x ∈ solutions ∧ ¬ ∃ n : ℕ,
      ((x.1 + x.2 : ℚ) / ((x.2 : ℚ) - x.1 + 1) : ℚ) =
        (Real.cosh 1 / Real.sinh 1).convergent n ∧
      |(2 * (n : ℝ) + 3) ^ 3 * ((Nat.gcd (2 * x.1 - 1) (2 * x.2 + 1) : ℝ) ^ 2 -
          Real.sinh 2 / 6 * ((2 * n + 3) + 2 / (2 * n + 3))) - Real.sinh 2| ≤ ε}.Finite

end HarmonicTwoCount

import Mathlib

set_option autoImplicit false

/-!
# The column `m = 2` of Sheil-Small's valence problem from below

Source (Lundberg, arXiv:2201.00788v2, Sec. 1): "For each pair of integers n > m > 1, let
N(n, m) := max |{z ∈ C : p(z) + conj(q(z)) = 0}| denote the maximum valence, where the maximum is
taken over polynomials p of degree n and q of degree m. Then Wilmshurst's conjecture for the maximum
valence is N(n, m) = 3n − 2 + m(m − 1)." Lee, Lerario and Lundberg (arXiv:1308.6474v1, Sec. 1)
state the same conjecture as the bound `N_F ≤ 3n − 2 + m(m − 1)`.

A lower bound `N(n, m) ≥ k` says: there are `p` of degree `n` and `q` of degree `m` such that
`p + conj q` has at least `k` zeros. Wilmshurst's theorem makes the zero set finite when
`n > m`; the predicate below asks for finiteness explicitly, so that `Set.ncard` counts points
and never returns its value `0` on an infinite set.

`Statement` (ours, a part of the source question): in the column `m = 2`, Wilmshurst's value
`3n − 2 + m(m − 1) = 3n` is attained for every `n ≥ 3`. (Whether it is exceeded in the column
`m = 2` is treated separately.)
-/

namespace HarmonicValenceTwo

open Polynomial ComplexConjugate

/-- The zero set `{z ∈ ℂ : p(z) + conj(q(z)) = 0}` of the harmonic polynomial `p + conj q`. -/
def zeroSet (p q : ℂ[X]) : Set ℂ :=
  {z : ℂ | p.eval z + conj (q.eval z) = 0}

/-- Wilmshurst's conjectured value `3n − 2 + m(m − 1)` of `N(n, m)`. -/
def wilmshurst (n m : ℕ) : ℕ :=
  3 * n - 2 + m * (m - 1)

/-- `N(n, m) ≥ k`: some `p` of degree `n` and `q` of degree `m` give a finite zero set of
`p + conj q` with at least `k` points. -/
def ValenceAtLeast (n m k : ℕ) : Prop :=
  ∃ p q : ℂ[X], p.natDegree = n ∧ q.natDegree = m ∧
    (zeroSet p q).Finite ∧ k ≤ (zeroSet p q).ncard

/-- Column `m = 2`: Wilmshurst's value `3n` is attained for every `n ≥ 3`. -/
def Statement : Prop :=
  ∀ n : ℕ, 3 ≤ n → ValenceAtLeast n 2 (wilmshurst n 2)

end HarmonicValenceTwo

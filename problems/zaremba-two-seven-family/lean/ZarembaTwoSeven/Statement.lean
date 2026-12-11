import Mathlib

set_option autoImplicit false

namespace ZarembaTwoSeven

/-- The partial quotients of `a / q = [0; x₁, x₂, ...]` for `0 ≤ a < q`, by the Euclidean
algorithm. The last one is at least two if `0 < a < q`. -/
def quotients (a q : ℕ) : List ℕ :=
  if a = 0 then [] else q / a :: quotients (q % a) a
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero ‹_›)

/-- The integer `q` is the denominator of a reduced fraction whose partial quotients are at most
`A`. -/
def IsZaremba (A q : ℕ) : Prop :=
  ∃ a, a < q ∧ a.Coprime q ∧ ∀ x ∈ quotients a q, x ≤ A

/-- Zaremba's conjecture with the constant five holds for the integers `2 ^ (5 K - n) * 7 ^ n`,
where `K = 2 ^ k` is a power of two and `0 ≤ n < K`. In particular for every `n ≥ 1` the power
`7 ^ n` has a multiple `2 ^ m * 7 ^ n` with `4 n < m ≤ 9 n` (take the least `k` with `n < 2 ^ k`)
that satisfies the conjecture with the constant five. -/
def Statement : Prop :=
  ∀ k n : ℕ, n < 2 ^ k → IsZaremba 5 (2 ^ (5 * 2 ^ k - n) * 7 ^ n)

end ZarembaTwoSeven

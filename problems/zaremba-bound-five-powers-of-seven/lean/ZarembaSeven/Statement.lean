import Mathlib

set_option autoImplicit false

namespace ZarembaSeven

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

/-- Every power of seven with a positive exponent is the denominator of a reduced fraction whose
partial quotients are all at most five.

Zaremba's conjecture at bound 5 for the powers of seven, as T. B. Hughes asks it (Conjecture 5,
item 2, of his preprint on powers of seven, Edition 7, mathdiscoveries.org, 2026): "Prove (or
refute) Zaremba's conjecture at bound 5 for every 7^n (n ≥ 1) simultaneously." Zaremba's
conjecture at bound 5 for `q` asks for a numerator `a` prime to `q` with all partial quotients of
`a / q` at most 5.

Reading, clause by clause:
* "for every 7^n (n ≥ 1)": the binder `n : ℕ` with the hypothesis `1 ≤ n`.
* "a numerator a prime to 7^n": the clauses `a < q ∧ a.Coprime q` of
  `IsZaremba` at `q = 7 ^ n`. For `1 ≤ n` coprimality with `7 ^ n` is equivalent to
  `Nat.gcd a 7 = 1` and excludes `a = 0` (lemmas `coprime_pow_seven_iff`,
  `one_le_of_coprime_pow_seven`, `isZaremba_pow_seven_iff`, `statement_iff_source` in Sanity).
* "all partial quotients of a / 7^n at most 5": the clause
  `∀ x ∈ quotients a q, x ≤ 5`. For `0 < a < q`, `quotients a q` is the list `[a₁, ..., a_L]`
  of `a / q = [0; a₁, ..., a_L]` produced by the Euclidean algorithm (the regular expansion,
  `a_L ≥ 2`); the omitted `a₀ = 0` is at most five. -/
def Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsZaremba 5 (7 ^ n)

end ZarembaSeven

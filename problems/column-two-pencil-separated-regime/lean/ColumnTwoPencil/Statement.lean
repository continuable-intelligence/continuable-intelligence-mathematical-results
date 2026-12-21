import Mathlib
import HarmonicValenceTwo.Statement

set_option autoImplicit false

/-!
# The column `m = 2` of the harmonic valence problem: a quadratic `q` with slope four

The question: "Determine lim_{n→∞} N(n, 2)/n for harmonic
polynomials p(z) + conj(q(z)) (deg p = n, deg q = 2): either construct a quadratic
q(z) = αz² + βz + γ giving N(n, 2) ≥ (3 + δ)n for some fixed δ > 0 [...], or prove the universal
upper bound N(n, 2) ≤ 3n + C (or Lee–Lerario–Lundberg's N(n, 2) ≤ 5n − 4)." Here
`N(n, m) := max |{z ∈ C : p(z) + conj(q(z)) = 0}|` over `p` of degree `n` and `q` of degree `m`
(Lundberg, arXiv:2201.00788v2, Sec. 1); the zero set `zeroSet` is the copied definition of our
formalization of `N(n, 2) ≥ 3n`, imported unchanged.

`Statement` is the construction branch of the question with its quantifier prefix: one quadratic
`q`, fixed for all `n`, and for every `n ≥ 3` a polynomial `p` of degree `n` such that the zero set
of `p + conj q` is finite and has at least `3n − 2 + 2⌊(n − 1)/2⌋` points (`4n − 3` for odd `n`,
`4n − 4` for even `n`). The finiteness clause makes `Set.ncard` count points.

`ExplicitStatement` names the member: `q = (i/2) z²`, `p = εT_n + q` with
`T_n = ∏_{k=1}^{n} (z − k)` and every real `ε` in `(0, ε₀)` for some `ε₀ > 0` depending on `n`.
It implies `Statement` (`statement_of_explicitStatement` in `Sanity.lean`).

Neither definition asserts anything; the limit of `N(n, 2)/n` is not claimed.
-/

namespace ColumnTwoPencil

open Polynomial

/-- `T_n = ∏_{k=1}^{n} (X − k)`, written over `k < n` as `∏ (X − (k + 1))`. -/
noncomputable def Tn (n : ℕ) : ℂ[X] := ∏ k ∈ Finset.range n, (X - C ((k : ℂ) + 1))

/-- The quadratic `q = (i/2) X²`; then `q(z) + conj (q(z)) = −2 Re z Im z`. -/
noncomputable def qY : ℂ[X] := C (Complex.I / 2) * X ^ 2

/-- Construction branch: one quadratic `q` and, for every `n ≥ 3`, a `p` of degree `n` whose
harmonic polynomial `p + conj q` has a finite zero set with at least
`3n − 2 + 2⌊(n − 1)/2⌋` points. -/
def Statement : Prop :=
  ∃ q : ℂ[X], q.natDegree = 2 ∧
    ∀ n : ℕ, 3 ≤ n → ∃ p : ℂ[X], p.natDegree = n ∧
      (HarmonicValenceTwo.zeroSet p q).Finite ∧
      3 * n - 2 + 2 * ((n - 1) / 2) ≤ (HarmonicValenceTwo.zeroSet p q).ncard

/-- The explicit member: for every `n ≥ 3` there is `ε₀ > 0` such that for every real `ε` with
`0 < ε < ε₀` the zero set of `εT_n + q + conj q`, `q = (i/2) z²`, is finite and has at least
`3n − 2 + 2⌊(n − 1)/2⌋` points. -/
def ExplicitStatement : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    (HarmonicValenceTwo.zeroSet (C (ε : ℂ) * Tn n + qY) qY).Finite ∧
    3 * n - 2 + 2 * ((n - 1) / 2) ≤ (HarmonicValenceTwo.zeroSet (C (ε : ℂ) * Tn n + qY) qY).ncard

end ColumnTwoPencil

import ColumnTwoPencil.Statement

set_option autoImplicit false

/-!
# Objects compared with the statement

Definitions only; this file asserts nothing. The bridges are in `Sanity.lean`.

* The two branches of the full question, read word for word: `ConstructionBranch` ("construct a
  quadratic q [...] giving N(n, 2) ≥ (3 + δ)n for some fixed δ > 0") and `UpperBranch` ("the
  universal upper bound N(n, 2) ≤ 3n + C"); `SlopeHalf` is `ConstructionBranch` at `δ = 1/2`.
* The no-form of the separated regime of a pencil `p = εT + q`, the candidate cap for small
  complex `ε ≠ 0`: `RegimeCap` (at most `3n + 2` zeros for small `ε`), its negation written out
  `RegimeExcess`, and `RegimeSlopeAboveThree`.
-/

namespace ColumnTwoPencil

open Polynomial

/-- The list's construction branch: a quadratic `q` and a fixed `δ > 0` such that, from some `N`
on, every `n` has a `p` of degree `n` with a finite zero set of at least `(3 + δ)n` points. -/
def ConstructionBranch : Prop :=
  ∃ q : ℂ[X], q.natDegree = 2 ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ p : ℂ[X], p.natDegree = n ∧ (HarmonicValenceTwo.zeroSet p q).Finite ∧
      (3 + δ) * (n : ℝ) ≤ ((HarmonicValenceTwo.zeroSet p q).ncard : ℝ)

/-- The construction branch at the fixed `δ = 1/2`, from `n = 7` on. -/
def SlopeHalf : Prop :=
  ∃ q : ℂ[X], q.natDegree = 2 ∧ ∀ n : ℕ, 7 ≤ n →
    ∃ p : ℂ[X], p.natDegree = n ∧ (HarmonicValenceTwo.zeroSet p q).Finite ∧
      (3 + 1 / 2 : ℝ) * (n : ℝ) ≤ ((HarmonicValenceTwo.zeroSet p q).ncard : ℝ)

/-- The list's upper branch: `N(n, 2) ≤ 3n + C` for one constant `C` and all `n ≥ 3`. -/
def UpperBranch : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, 3 ≤ n → ∀ p q : ℂ[X], p.natDegree = n → q.natDegree = 2 →
    (HarmonicValenceTwo.zeroSet p q).Finite → (HarmonicValenceTwo.zeroSet p q).ncard ≤ 3 * n + c

/-- The earlier negative form (separated regime of the pencil `εT + q`): for every `n ≥ 3`,
`T` of degree `n` and `q` of degree `2`, some `ε₀ > 0` bounds by `3n + 2` the number of zeros of
`εT + q + conj q` for every complex `ε ≠ 0` with `‖ε‖ < ε₀` and a finite zero set. -/
def RegimeCap : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ T q : ℂ[X], T.natDegree = n → q.natDegree = 2 →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < ε₀ →
      (HarmonicValenceTwo.zeroSet (C ε * T + q) q).Finite →
      (HarmonicValenceTwo.zeroSet (C ε * T + q) q).ncard ≤ 3 * n + 2

/-- Violation of `3n + 2` in the regime: one pencil with more than `3n + 2` zeros for arbitrarily
small `ε ≠ 0`. -/
def RegimeExcess : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ ∃ T q : ℂ[X], T.natDegree = n ∧ q.natDegree = 2 ∧
    ∀ ε₀ : ℝ, 0 < ε₀ → ∃ ε : ℂ, ε ≠ 0 ∧ ‖ε‖ < ε₀ ∧
      (HarmonicValenceTwo.zeroSet (C ε * T + q) q).Finite ∧
      3 * n + 2 < (HarmonicValenceTwo.zeroSet (C ε * T + q) q).ncard

/-- Slope above three in the regime: a fixed `δ > 0` and arbitrarily large `n`, each with a pencil
carrying at least `(3 + δ)n` zeros for arbitrarily small `ε ≠ 0`. -/
def RegimeSlopeAboveThree : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 3 ≤ n ∧
    ∃ T q : ℂ[X], T.natDegree = n ∧ q.natDegree = 2 ∧
      ∀ ε₀ : ℝ, 0 < ε₀ → ∃ ε : ℂ, ε ≠ 0 ∧ ‖ε‖ < ε₀ ∧
        (HarmonicValenceTwo.zeroSet (C ε * T + q) q).Finite ∧
        (3 + δ) * (n : ℝ) ≤ ((HarmonicValenceTwo.zeroSet (C ε * T + q) q).ncard : ℝ)

end ColumnTwoPencil

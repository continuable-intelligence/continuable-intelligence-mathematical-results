import Mathlib
import HarmonicValenceTwo.Statement

set_option autoImplicit false

/-!
# Lundberg's family `ε z^n + q + conj q` in the column `m = 2`: the slope question for even `n`

Source (Lundberg, arXiv:2201.00788v2, Sec. 4.1-4.2): the polynomials "of the form
εz^n + q(z) + conj(q(z))" restrict to the `n` lines `{Im z^n = 0}`; "This yields by Descartes' rule
of signs that there are at most m + 2 many zeros on each of the n lines for a total of at most
n(m + 2) many zeros." Sec. 4.2: "it would be interesting to find examples that saturate the above
upper bound coming from Descartes' rule of signs, i.e., construct examples of the form
h(z) = εz^n + q(z) + conj(q(z)) having asymptotically m · n many zeros."

Column `m = 2` (our restriction): `q(z) = αz² + βz + γ` with `α ≠ 0`, `ε` real and nonzero, so that
`p = εz^n + q` has degree `n` and `q` degree `2`, as in the source's `N(n, m)`; the zero set is that
of `p + conj q` (the definitions `zeroSet` and `wilmshurst` are those of our formalization of
`N(n, 2) ≥ 3n`, imported unchanged). The question taken here: is
`lim sup_n max |Z(h)| / n > 3` inside the family? Only even `n` are taken.

* yes-object `SlopeAboveThree`: some `δ > 0` and arbitrarily large even `n` carry a member with
  at least `(3 + δ)n` zeros.
* no-object `Statement` (the cap): for every even `n ≥ 3` every member with a finite zero set has
  at most `3n + 2` zeros when `n ≡ 2 (mod 4)` and at most `3n` when `n ≡ 0 (mod 4)`.

`Statement` excludes `SlopeAboveThree` (`statement_not_slopeAboveThree` in `Sanity.lean`). The
decision rule of the two objects is written in the accompanying note; this file asserts nothing.
-/

namespace LundbergFamilyCap

open Polynomial

/-- The quadratic `q = αX² + βX + γ` of the family. -/
noncomputable def familyQ (α β γ : ℂ) : ℂ[X] := C α * X ^ 2 + C β * X + C γ

/-- The analytic part `p = εX^n + q` of the family, `ε` real. -/
noncomputable def familyP (n : ℕ) (ε : ℝ) (α β γ : ℂ) : ℂ[X] :=
  C (ε : ℂ) * X ^ n + familyQ α β γ

/-- The cap of the no-object: Wilmshurst's value `3n` in the column `m = 2`, plus `2` when
`n ≡ 2 (mod 4)`. -/
def capValue (n : ℕ) : ℕ :=
  HarmonicValenceTwo.wilmshurst n 2 + if n % 4 = 2 then 2 else 0

/-- yes-object: there are `δ > 0` and arbitrarily large even `n ≥ 3` with a member
`εz^n + q + conj q` (`ε ≠ 0`, `α ≠ 0`) whose zero set is finite and has at least `(3 + δ)n`
points. -/
def SlopeAboveThree : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 3 ≤ n ∧ n % 2 = 0 ∧
    ∃ (ε : ℝ) (α β γ : ℂ), ε ≠ 0 ∧ α ≠ 0 ∧
      (HarmonicValenceTwo.zeroSet (familyP n ε α β γ) (familyQ α β γ)).Finite ∧
      (3 + δ) * (n : ℝ) ≤
        ((HarmonicValenceTwo.zeroSet (familyP n ε α β γ) (familyQ α β γ)).ncard : ℝ)

/-- no-object (the cap): for every even `n ≥ 3`, every member `εz^n + q + conj q` of Lundberg's
family with `ε ≠ 0`, `α ≠ 0` and a finite zero set has at most `capValue n` zeros. -/
def Statement : Prop :=
  ∀ n : ℕ, 3 ≤ n → n % 2 = 0 → ∀ (ε : ℝ) (α β γ : ℂ), ε ≠ 0 → α ≠ 0 →
    (HarmonicValenceTwo.zeroSet (familyP n ε α β γ) (familyQ α β γ)).Finite →
    (HarmonicValenceTwo.zeroSet (familyP n ε α β γ) (familyQ α β γ)).ncard ≤ capValue n

end LundbergFamilyCap

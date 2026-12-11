import SwitchedLyapunovPieces.Base

set_option autoImplicit false

/-!
# Maxima of `m` forms against maxima of `m'` forms

The price of replacing a certificate with `m` pieces by a maximum of `m'` quadratic forms, for `m`
at most the dimension: the factor is `⌈m / m'⌉` and the time span is `log ⌈m / m'⌉ / (2 a)`.
-/

namespace SwitchedLyapunovPieces

open Matrix

/-- The system has a maximum of `m` positive definite quadratic forms that decays at the rate `a`
along all its solutions up to the factor `κ`. -/
def HasMaxQuadFactor {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (κ a : ℝ) : Prop :=
  ∃ Q : Fin m → Matrix (Fin n) (Fin n) ℝ, (∀ i, (Q i).PosDef) ∧
    ∀ t Φ, Transition A t Φ → ∀ x,
      maxQuad Q (Φ *ᵥ x) ≤ κ * (Real.exp (-2 * a * t) * maxQuad Q x)

/-- The system has a maximum of `m` positive definite quadratic forms that does not increase along
its solutions over any time span of length at least `τ`. -/
def HasSpanMaxQuad {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (τ : ℝ) : Prop :=
  ∃ Q : Fin m → Matrix (Fin n) (Fin n) ℝ, (∀ i, (Q i).PosDef) ∧
    ∀ t Φ, Transition A t Φ → τ ≤ t → ∀ x, maxQuad Q (Φ *ᵥ x) ≤ maxQuad Q x

/-- The least factor `κ` with which a certificate with `m ≤ n` pieces can always be replaced by a
maximum of `m'` quadratic forms of the same rate is `⌈m / m'⌉`. -/
def PiecesStatement : Prop :=
  ∀ n m m' N : ℕ, 1 ≤ m → 1 ≤ m' → m ≤ n → 2 ≤ N → ∀ a : ℝ,
    IsLeast {κ : ℝ | ∀ A : Fin N → Matrix (Fin n) (Fin n) ℝ,
      HasMaxQuad A m a → HasMaxQuadFactor A m' κ a} ⌈(m : ℝ) / m'⌉₊

/-- The least time span `τ` over which some maximum of `m'` quadratic forms never increases, for
every system with a certificate with `m ≤ n` pieces of rate `a > 0`, is `log ⌈m / m'⌉ / (2 a)`. -/
def PiecesSpanStatement : Prop :=
  ∀ n m m' N : ℕ, 1 ≤ m → 1 ≤ m' → m ≤ n → 2 ≤ N → ∀ a : ℝ, 0 < a →
    IsLeast {τ : ℝ | 0 ≤ τ ∧ ∀ A : Fin N → Matrix (Fin n) (Fin n) ℝ,
      HasMaxQuad A m a → HasSpanMaxQuad A m' τ} (Real.log ⌈(m : ℝ) / m'⌉₊ / (2 * a))

end SwitchedLyapunovPieces

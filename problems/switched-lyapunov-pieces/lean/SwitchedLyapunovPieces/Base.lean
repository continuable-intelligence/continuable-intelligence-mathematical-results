import Mathlib

set_option autoImplicit false

/-!
# One quadratic form against a maximum of quadratic forms

A switched linear system in continuous time has `N` real `n × n` matrices `A i`; the switching is
arbitrary. A transition of duration `t` is a product of matrices `exp (s • A i)`, `s ≥ 0`, whose
durations `s` add up to `t`.

A certificate with `m` pieces of rate `a` is a maximum `V` of `m` positive definite quadratic forms
with `V (Φ x) ≤ exp (-2 a t) V x` for every transition `Φ` of duration `t`. The three statements
determine the price of replacing it by one quadratic form `P`:

* the least `κ` such that always `P (Φ x) ≤ κ exp (-2 a t) P x` for some `P` is `min m n`;
* the least `τ` such that some `P` never increases over a time span of length at least `τ` is
  `log (min m n) / (2 a)`;
* if the certificate is replaced by the bound `‖Φ x‖ ≤ C exp (-a t) ‖x‖` with some `C`, the least
  `κ` is `n`.

Each holds for every number `N ≥ 2` of matrices.
-/

namespace SwitchedLyapunovPieces

open Matrix

/-- The quadratic form `xᵀ P x`. -/
def quad {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ (P *ᵥ x)

/-- The maximum of the quadratic forms `xᵀ (Q i) x`. -/
noncomputable def maxQuad {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ⨆ i, quad (Q i) x

/-- The transitions of the switched system `x' = A i x`: `Transition A t Φ` means that `Φ` is a
product of matrices `exp (s • A i)`, `s ≥ 0`, whose durations `s` add up to `t`. -/
inductive Transition {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    ℝ → Matrix (Fin n) (Fin n) ℝ → Prop
  | nil : Transition A 0 1
  | arc {t : ℝ} {Φ : Matrix (Fin n) (Fin n) ℝ} (i : Fin N) {s : ℝ} : 0 ≤ s → Transition A t Φ →
      Transition A (t + s) (NormedSpace.exp (s • A i) * Φ)

/-- The system has a maximum of `m` positive definite quadratic forms that decays at the rate `a`
along all its solutions. -/
def HasMaxQuad {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (a : ℝ) : Prop :=
  ∃ Q : Fin m → Matrix (Fin n) (Fin n) ℝ, (∀ i, (Q i).PosDef) ∧
    ∀ t Φ, Transition A t Φ → ∀ x,
      maxQuad Q (Φ *ᵥ x) ≤ Real.exp (-2 * a * t) * maxQuad Q x

/-- The system has one positive definite quadratic form that decays at the rate `a` along all its
solutions up to the factor `κ`. For `κ = 1` this is a common quadratic Lyapunov function. -/
def HasQuad {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (κ a : ℝ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧
    ∀ t Φ, Transition A t Φ → ∀ x, quad P (Φ *ᵥ x) ≤ κ * (Real.exp (-2 * a * t) * quad P x)

/-- The system has one positive definite quadratic form that does not increase along its solutions
over any time span of length at least `τ`. -/
def HasDwellQuad {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧
    ∀ t Φ, Transition A t Φ → τ ≤ t → ∀ x, quad P (Φ *ᵥ x) ≤ quad P x

/-- The solutions of the system are bounded by a multiple of `exp (-a t)`. -/
def ExpBounded {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (a : ℝ) : Prop :=
  ∃ C : ℝ, ∀ t Φ, Transition A t Φ → ∀ x, ‖Φ *ᵥ x‖ ≤ C * Real.exp (-a * t) * ‖x‖

/-- The least factor `κ` with which a certificate with `m` pieces can always be replaced by one
quadratic form of the same rate is `min m n`. -/
def RatioStatement : Prop :=
  ∀ n m N : ℕ, 1 ≤ n → 1 ≤ m → 2 ≤ N → ∀ a : ℝ,
    IsLeast {κ : ℝ | ∀ A : Fin N → Matrix (Fin n) (Fin n) ℝ, HasMaxQuad A m a → HasQuad A κ a}
      (min m n : ℕ)

/-- The least time span `τ` over which some quadratic form never increases, for every system with a
certificate with `m` pieces of rate `a > 0`, is `log (min m n) / (2 a)`. -/
def DwellStatement : Prop :=
  ∀ n m N : ℕ, 1 ≤ n → 1 ≤ m → 2 ≤ N → ∀ a : ℝ, 0 < a →
    IsLeast {τ : ℝ | 0 ≤ τ ∧
      ∀ A : Fin N → Matrix (Fin n) (Fin n) ℝ, HasMaxQuad A m a → HasDwellQuad A τ}
      (Real.log (min m n : ℕ) / (2 * a))

/-- The least factor `κ` with which every bound of rate `a` on the solutions can be replaced by one
quadratic form of the same rate is `n`. -/
def StableStatement : Prop :=
  ∀ n N : ℕ, 1 ≤ n → 2 ≤ N → ∀ a : ℝ,
    IsLeast {κ : ℝ | ∀ A : Fin N → Matrix (Fin n) (Fin n) ℝ, ExpBounded A a → HasQuad A κ a} n

end SwitchedLyapunovPieces

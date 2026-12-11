import Mathlib

set_option autoImplicit false

/-!
# Reconstruction in the unit ball from one-bit measurements

A point `x` of the unit ball of `ℝⁿ` is measured by the signs of `⟪a i, x⟫ + τ i`, `i < m`. The
statement gives the smallest worst-case error of reconstruction over all choices of the vectors, of
the thresholds and of the decoder, for `m ≤ n`.
-/

namespace HyperplaneCells

open scoped RealInnerProductSpace

/-- The Euclidean space of dimension `n`. -/
abbrev Space (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The one-bit measurements of `x`: the `i`-th bit tells whether `0 ≤ ⟪a i, x⟫ + τ i`. -/
noncomputable def bits {n m : ℕ} (a : Fin m → Space n) (τ : Fin m → ℝ) (x : Space n) :
    Fin m → Bool :=
  fun i => decide (0 ≤ ⟪a i, x⟫ + τ i)

/-- Some decoder reconstructs every point of the unit ball from its bits with error at most `ρ`. -/
def Recovers {n m : ℕ} (a : Fin m → Space n) (τ : Fin m → ℝ) (ρ : ℝ) : Prop :=
  ∃ Δ : (Fin m → Bool) → Space n, ∀ x : Space n, ‖x‖ ≤ 1 → ‖x - Δ (bits a τ x)‖ ≤ ρ

/-- The worst-case errors that are achieved by `m` one-bit measurements on the unit ball of `ℝⁿ`. -/
def errors (n m : ℕ) : Set ℝ :=
  {ρ | ∃ (a : Fin m → Space n) (τ : Fin m → ℝ), Recovers a τ ρ}

/-- For `n ≥ 2` the smallest worst-case error on the unit ball of `ℝⁿ` is `√(1 - 1 / n)` for `n`
one-bit measurements, and `1` for fewer than `n` measurements. -/
def Statement : Prop :=
  ∀ n : ℕ, 2 ≤ n → IsLeast (errors n n) √(1 - 1 / (n : ℝ)) ∧
    ∀ m : ℕ, m < n → IsLeast (errors n m) 1

end HyperplaneCells

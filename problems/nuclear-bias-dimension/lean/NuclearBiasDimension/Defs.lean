import Mathlib

set_option autoImplicit false

/-!
# Gradient flow of symmetric matrix factorisation

For symmetric matrices `A_1, …, A_m` of size `n` and `y ∈ ℝ^m` the gradient flow of
`U ↦ ¼ ∑ (⟨A_i, U Uᵀ⟩ - y_i)²` moves `X = U Uᵀ` by `X' = M X + X M`, `M = ∑ (y_i - ⟨A_i, X⟩) A_i`.
-/

namespace NuclearBiasDimension

/-- Real `n × n` matrices. -/
abbrev Mat (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℝ

variable {n m : ℕ}

/-- The measurements `⟨A_i, X⟩ = tr (A_i X)` (the `A_i` are symmetric). -/
def observe (A : Fin m → Mat n) (X : Mat n) : Fin m → ℝ := fun i => (A i * X).trace

/-- The symmetric matrix `M = ∑ (y_i - ⟨A_i, X⟩) A_i`, minus the gradient of
`X ↦ ½ ∑ (⟨A_i, X⟩ - y_i)²`. -/
def force (A : Fin m → Mat n) (y : Fin m → ℝ) (X : Mat n) : Mat n :=
  ∑ i, (y i - observe A X i) • A i

/-- `X` solves `X' = M X + X M` for `t ≥ 0` (entry by entry) and starts at `X₀`. -/
def IsFlow (A : Fin m → Mat n) (y : Fin m → ℝ) (X₀ : Mat n) (X : ℝ → Mat n) : Prop :=
  X 0 = X₀ ∧ ∀ t : ℝ, 0 ≤ t → ∀ i j, HasDerivWithinAt (fun s => X s i j)
    ((force A y (X t) * X t + X t * force A y (X t)) i j) (Set.Ici 0) t

open scoped MatrixOrder in
/-- The nuclear norm `tr √(Zᵀ Z)`, the sum of the singular values. -/
noncomputable def nuclearNorm (Z : Mat n) : ℝ := (CFC.sqrt (Z.conjTranspose * Z)).trace

end NuclearBiasDimension

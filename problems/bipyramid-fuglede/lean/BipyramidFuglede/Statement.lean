import Mathlib

set_option autoImplicit false

/-!
# The exact Fuglede constant of the triangular bipyramid

All matrix norms are operator norms of Euclidean spaces; `star A` is the conjugate transpose.
-/

namespace BipyramidFuglede

open ComplexConjugate
open scoped Matrix.Norms.L2Operator

/-- The constants `c` with `‖A*X - XA*‖ ≤ c ‖AX - XA‖` for all normal matrices `A` of order `n`
whose eigenvalues lie in `S` and all matrices `X`. -/
def spectrumConstants (S : Set ℂ) (n : ℕ) : Set ℝ :=
  {c | ∀ A X : Matrix (Fin n) (Fin n) ℂ, IsStarNormal A → spectrum ℂ A ⊆ S →
    ‖star A * X - X * star A‖ ≤ c * ‖A * X - X * A‖}

/-- The constants `c` with `‖A*X - XA*‖ ≤ c ‖AX - XA‖` for one matrix `A` and all matrices `X`. -/
def matrixConstants {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Set ℝ :=
  {c | ∀ X : Matrix (Fin n) (Fin n) ℂ,
    ‖star A * X - X * star A‖ ≤ c * ‖A * X - X * A‖}

/-- The fractional linear map `z ↦ (a z + b) / (c z + d)`. -/
noncomputable def mobius (a b c d z : ℂ) : ℂ :=
  (a * z + b) / (c * z + d)

/-- The points `0, 1, -1, i√3, -i√3`, the image of the triangular bipyramid
`{0, ∞, 1, ω, ω²}` under a fractional linear map. -/
noncomputable def bipyramidSet : Set ℂ :=
  {0, 1, -1, √3 * Complex.I, -(√3 * Complex.I)}

/-- 1. `(1 + √33) / 4` is the least constant for normal matrices of all orders with eigenvalues in
`{0, 1, -1, i√3, -i√3}`.
2. Every constant for these eigenvalues in order five is at least `(1 + √33) / 4`.
3. For every fractional linear map `T` that is finite on these points, `(1 + √33) / 4` is also the
least constant for the eigenvalues in their image under `T` and for the eigenvalues in the complex
conjugate of that image. -/
def Statement : Prop :=
  IsLeast {c : ℝ | ∀ n, c ∈ spectrumConstants bipyramidSet n} ((1 + √33) / 4) ∧
  (∀ c ∈ spectrumConstants bipyramidSet 5, (1 + √33) / 4 ≤ c) ∧
  ∀ a b c d : ℂ, a * d - b * c ≠ 0 → (∀ z ∈ bipyramidSet, c * z + d ≠ 0) →
    IsLeast {k : ℝ | ∀ n, k ∈ spectrumConstants (mobius a b c d '' bipyramidSet) n}
        ((1 + √33) / 4) ∧
      IsLeast {k : ℝ | ∀ n, k ∈ spectrumConstants (conj '' (mobius a b c d '' bipyramidSet)) n}
        ((1 + √33) / 4)

end BipyramidFuglede

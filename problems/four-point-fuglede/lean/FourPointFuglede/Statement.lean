import Mathlib

set_option autoImplicit false

/-!
# The Fuglede inequality for normal operators with at most four eigenvalues

All matrix norms are operator norms of Euclidean spaces; `star A` is the conjugate transpose.
-/

namespace FourPointFuglede

open scoped Matrix.Norms.L2Operator

/-- The constants `c` with `‖A*X - XA*‖ ≤ c ‖AX - XA‖` for all normal matrices `A` of order `n` with
at most four distinct eigenvalues and all matrices `X`. -/
def fourConstants (n : ℕ) : Set ℝ :=
  {c | ∀ A X : Matrix (Fin n) (Fin n) ℂ, IsStarNormal A → (spectrum ℂ A).ncard ≤ 4 →
    ‖star A * X - X * star A‖ ≤ c * ‖A * X - X * A‖}

/-- The constants `c` with `‖A*X - XA*‖ ≤ c ‖AX - XA‖` for all normal matrices `A` of order `n`
whose eigenvalues lie in `S` and all matrices `X`. -/
def spectrumConstants (S : Set ℂ) (n : ℕ) : Set ℝ :=
  {c | ∀ A X : Matrix (Fin n) (Fin n) ℂ, IsStarNormal A → spectrum ℂ A ⊆ S →
    ‖star A * X - X * star A‖ ≤ c * ‖A * X - X * A‖}

/-- The constants `c` with `‖A*X - XA*‖ ≤ c ‖AX - XA‖` for one matrix `A` and all matrices `X`. -/
def matrixConstants {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Set ℝ :=
  {c | ∀ X : Matrix (Fin n) (Fin n) ℂ,
    ‖star A * X - X * star A‖ ≤ c * ‖A * X - X * A‖}

/-- The sides of the Ptolemy triangle of four points, as complex numbers. -/
def side (a : Fin 4 → ℂ) : Fin 3 → ℂ :=
  ![(a 0 - a 1) * (a 2 - a 3), (a 0 - a 2) * (a 3 - a 1), (a 0 - a 3) * (a 1 - a 2)]

/-- The sum of the sines of the half-angles of the Ptolemy triangle; the angle between two
consecutive sides `u`, `v` of a triangle is the angle between the vectors `u` and `-v`. -/
noncomputable def ptolemyConstant (a : Fin 4 → ℂ) : ℝ :=
  Real.sin (InnerProductGeometry.angle (side a 0) (-side a 1) / 2) +
    Real.sin (InnerProductGeometry.angle (side a 1) (-side a 2) / 2) +
      Real.sin (InnerProductGeometry.angle (side a 2) (-side a 0) / 2)

/-- A unitarily invariant seminorm on square matrices. -/
def UnitarilyInvariant {n : ℕ} (N : Seminorm ℂ (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∀ X, N (U * X) = N X ∧ N (X * U) = N X

/-- 1. `3 / 2` is the least constant for normal matrices of all orders with at most four distinct
eigenvalues, and for normal matrices of order four.
2. For four distinct points, the sum of the sines of the half-angles of their Ptolemy triangle is
the least constant for normal matrices of all orders with eigenvalues among these points, and for
the diagonal matrix of order four with these entries.
3. The constant `3 / 2` holds in every unitarily invariant seminorm, for pairs of normal matrices
with at most four distinct eigenvalues together.
4. The constant `3 / 2` holds for pairs of bounded normal operators of a Hilbert space with at most
four points in the union of the spectra. -/
def Statement : Prop :=
  (IsLeast {c : ℝ | ∀ n, c ∈ fourConstants n} (3 / 2) ∧ IsLeast (fourConstants 4) (3 / 2)) ∧
  (∀ a : Fin 4 → ℂ, Function.Injective a →
    IsLeast {c : ℝ | ∀ n, c ∈ spectrumConstants (Set.range a) n} (ptolemyConstant a) ∧
      IsLeast (matrixConstants (Matrix.diagonal a)) (ptolemyConstant a)) ∧
  (∀ (n : ℕ) (N : Seminorm ℂ (Matrix (Fin n) (Fin n) ℂ)), UnitarilyInvariant N →
    ∀ A B X : Matrix (Fin n) (Fin n) ℂ, IsStarNormal A → IsStarNormal B →
      (spectrum ℂ A ∪ spectrum ℂ B).ncard ≤ 4 →
        N (star A * X - X * star B) ≤ 3 / 2 * N (A * X - X * B)) ∧
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B X : H →L[ℂ] H), IsStarNormal A → IsStarNormal B →
      (spectrum ℂ A ∪ spectrum ℂ B).encard ≤ 4 →
        ‖star A * X - X * star B‖ ≤ 3 / 2 * ‖A * X - X * B‖

end FourPointFuglede

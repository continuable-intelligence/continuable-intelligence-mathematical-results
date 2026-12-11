import Mathlib

set_option autoImplicit false

/-!
# The two-paving parameters of triangular matrices tend to one

The question is the one of G. Weiss and V. Zarikian, *Paving small matrices and the Kadison-Singer
extension problem*, Operators and Matrices 4 (2010), Remark 1.4.6 (3), first sentence: is the limit
of the suprema of `β₂` over the strictly upper triangular matrices of order `n` equal to one? Here
`β₂(A)` is the minimum of `max (‖A_S‖, ‖A_{Sᶜ}‖) / ‖A‖` over the partitions `{S, Sᶜ}` of the
indices, and the norms are operator norms on Euclidean spaces.
-/

namespace TriangularLimit

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

/-- The compression `A_S` of a matrix to the coordinates in `S`: the principal submatrix with rows
and columns in `S`. -/
def compress {ι : Type*} (A : Matrix ι ι ℂ) (S : Finset ι) : Matrix S S ℂ :=
  A.submatrix (fun i => (i : ι)) (fun i => (i : ι))

/-- The number `β₂(A)`: the least value of `max ‖A_S‖ ‖A_{Sᶜ}‖ / ‖A‖` over the sets `S` of indices.
Norms are operator norms on Euclidean spaces. -/
noncomputable def beta₂ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun S : Finset (Fin n) => max ‖compress A S‖ ‖compress A Sᶜ‖) / ‖A‖

/-- Strictly upper triangular matrices. -/
def IsStrictUpper {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ i j, j ≤ i → A i j = 0

/-- The supremum of `β₂` over the nonzero strictly upper triangular matrices of order `n`. -/
noncomputable def supBeta₂ (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ A : Matrix (Fin n) (Fin n) ℂ, IsStrictUpper A ∧ A ≠ 0 ∧ beta₂ A = r}

/-- The suprema tend to one. -/
def Statement : Prop := Tendsto supBeta₂ atTop (𝓝 1)

end TriangularLimit

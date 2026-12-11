import Mathlib

set_option autoImplicit false

/-!
# The Fuglede inequality for normal operators with five eigenvalues

All matrix norms are operator norms of Euclidean spaces; `star A` is the conjugate transpose.
-/

namespace FivePointFuglede

open ComplexConjugate
open scoped Matrix.Norms.L2Operator

/-- The constants `c` with `‖A*X - XA*‖ ≤ c ‖AX - XA‖` for all normal matrices `A` of order `n` with
at most five distinct eigenvalues and all matrices `X`. -/
def fiveConstants (n : ℕ) : Set ℝ :=
  {c | ∀ A X : Matrix (Fin n) (Fin n) ℂ, IsStarNormal A → (spectrum ℂ A).ncard ≤ 5 →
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

/-- The bordering function `s ↦ (s + √(s² + 4)) / 2`, the largest eigenvalue of
`[[0, 1], [1, s]]`. -/
noncomputable def bordering (s : ℝ) : ℝ :=
  (s + √(s ^ 2 + 4)) / 2

/-- The fractional linear map `z ↦ (a z + b) / (c z + d)`. -/
noncomputable def mobius (a b c d z : ℂ) : ℂ :=
  (a * z + b) / (c * z + d)

/-- The vertices of the regular `n`-gon inscribed in the unit circle, with its centre. -/
def centredPolygon (n : ℕ) : Set ℂ :=
  insert 0 {z | z ^ n = 1}

/-- The points `0, 1, -1, i√3, -i√3`. -/
noncomputable def bipyramid : Fin 5 → ℂ :=
  ![0, 1, -1, √3 * Complex.I, -(√3 * Complex.I)]

/-- 1. `2` is a constant for normal matrices of all orders with at most five distinct eigenvalues,
and the least such constant `c₅` lies between `(1 + √33) / 4` and `2`.
2. `(1 + √33) / 4` is a lower bound for the constants of the diagonal matrix with entries
`0, 1, -1, i√3, -i√3`.
3. Bordering: if `c ≥ 0` is a constant for the eigenvalues in `S` and `p` is a point, then
`(c + √(c² + 4)) / 2` is a constant for the eigenvalues in `S ∪ {p}`, in every order.
4. The constants of a set of eigenvalues do not change under a fractional linear map that is
defined on the set.
5. The constants of a set of eigenvalues do not change under complex conjugation.
6. For `n ≥ 4`, `(1 + √5) / 2` is the least constant for normal matrices of all orders with
eigenvalues among the vertices and the centre of the regular `n`-gon, and it is a lower bound
already in order `n + 1`. -/
def Statement : Prop :=
  ((∀ n, (2 : ℝ) ∈ fiveConstants n) ∧
    ∃ c₅ : ℝ, IsLeast {c : ℝ | ∀ n, c ∈ fiveConstants n} c₅ ∧ (1 + √33) / 4 ≤ c₅ ∧ c₅ ≤ 2) ∧
  (∀ c ∈ matrixConstants (Matrix.diagonal bipyramid), (1 + √33) / 4 ≤ c) ∧
  (∀ (S : Set ℂ) (p : ℂ) (c : ℝ) (n : ℕ), 0 ≤ c → c ∈ spectrumConstants S n →
    bordering c ∈ spectrumConstants (insert p S) n) ∧
  (∀ (S : Set ℂ) (a b c d : ℂ) (n : ℕ), a * d - b * c ≠ 0 → (∀ z ∈ S, c * z + d ≠ 0) →
    spectrumConstants (mobius a b c d '' S) n = spectrumConstants S n) ∧
  (∀ (S : Set ℂ) (n : ℕ), spectrumConstants (conj '' S) n = spectrumConstants S n) ∧
  ∀ n, 4 ≤ n →
    IsLeast {c : ℝ | ∀ m, c ∈ spectrumConstants (centredPolygon n) m} ((1 + √5) / 2) ∧
      ∀ c ∈ spectrumConstants (centredPolygon n) (n + 1), (1 + √5) / 2 ≤ c

end FivePointFuglede

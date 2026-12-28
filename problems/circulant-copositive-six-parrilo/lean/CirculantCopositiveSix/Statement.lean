import Mathlib

/-!
# Laurent-Vargas Question 5.1 for circulant matrices

M. Laurent and L. F. Vargas, *On the exactness of sum-of-squares approximations for the cone of
5 × 5 copositive matrices*, arXiv:2205.05381v1, Section 5:

> Question 5.1. Let M ∈ COP6 with an all-ones diagonal. Does it hold that M ∈ ⋃_{r≥0} K6^(r)?

`COP_n` is the cone of real symmetric `n × n` matrices `M` with `xᵀ M x ≥ 0` for every `x ≥ 0`;
Parrilo's cone `K_n^(r)` is the set of real symmetric `n × n` matrices `M` such that
`(∑ xᵢ²)^r · ∑ Mᵢⱼ xᵢ² xⱼ²` is a sum of squares of real polynomials. The definitions below are those
of the package `copositive-hierarchy-strictness`, copied verbatim.

`Statement` gives the uniform level `r = 2` for circulant matrices with an all-ones diagonal
(`Matrix.circulant v i j = v (i - j)`, indices in `ℤ/6`). `ExistenceStatement` is the corresponding
restriction of the affirmative answer to Question 5.1.
-/

set_option autoImplicit false

namespace CirculantCopositiveSix

open MvPolynomial Matrix

/-- The form `∑ xᵢ²` in `n` variables. -/
noncomputable def sqNorm (n : ℕ) : MvPolynomial (Fin n) ℝ := ∑ i, X i ^ 2

/-- The form `∑ Mᵢⱼ xᵢ² xⱼ²`. -/
noncomputable def biquadratic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, ∑ j, C (M i j) * (X i ^ 2 * X j ^ 2)

/-- The copositive cone `COP_n`. -/
def copositive (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {M | M.IsSymm ∧ ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ x ⬝ᵥ M *ᵥ x}

/-- Parrilo's cone `K_n^{(r)}`. -/
def parrilo (n r : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {M | M.IsSymm ∧ IsSumSq (sqNorm n ^ r * biquadratic M)}

/-- Every circulant `M ∈ COP_6` with an all-ones diagonal lies in `K_6^{(2)}`.
The level is independent of `M`. -/
def Statement : Prop :=
  ∀ M : Matrix (Fin 6) (Fin 6) ℝ, (∃ v : Fin 6 → ℝ, M = Matrix.circulant v) →
    M ∈ copositive 6 → (∀ i, M i i = 1) → M ∈ parrilo 6 2

/-- Question 5.1 of arXiv:2205.05381v1, affirmative form, for circulant matrices: every circulant
`M ∈ COP_6` with an all-ones diagonal lies in `K_6^{(r)}` for some `r`. -/
def ExistenceStatement : Prop :=
  ∀ M : Matrix (Fin 6) (Fin 6) ℝ, (∃ v : Fin 6 → ℝ, M = Matrix.circulant v) →
    M ∈ copositive 6 → (∀ i, M i i = 1) → ∃ r : ℕ, M ∈ parrilo 6 r

end CirculantCopositiveSix

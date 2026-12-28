import Mathlib

/-!
# Laurent-Vargas Question 5.1 for the bordered Horn matrices

M. Laurent and L. F. Vargas, *On the exactness of sum-of-squares approximations for the cone of
5 × 5 copositive matrices*, arXiv:2205.05381v1, Section 5:

> The case n = 6 remains open. Question 5.1. Let M ∈ COP6 with an all-ones diagonal. Does it hold
> that M ∈ ⋃_{r≥0} K6^(r)?

(first asked as Question 3.5 of arXiv:2109.12876v1: "Is it true that any 6 × 6 copositive
matrix with an all-ones diagonal belongs to K6^(r) for some r ∈ N?").

`COP_n` is the cone of real symmetric `n × n` matrices `M` with `xᵀ M x ≥ 0` for every `x ≥ 0`;
Parrilo's cone `K_n^(r)` is the set of real symmetric `n × n` matrices `M` such that
`(∑ xᵢ²)^r · ∑ Mᵢⱼ xᵢ² xⱼ²` is a sum of squares of real polynomials. The definitions `sqNorm`,
`biquadratic`, `copositive`, `parrilo` and `horn` are those of the package
`copositive-hierarchy-strictness`, copied verbatim (the first four are also those of the package
`circulant-copositive-six-parrilo`).

`horn` is the 5 × 5 Horn matrix, written with the index order in which its entries `-1` sit at
cyclic distance two (the order `0, 2, 4, 1, 3` gives the usual form with `-1` next to the
diagonal). `borderedHorn b` is the 6 × 6 matrix `[[H, b], [bᵀ, 1]]`; its diagonal is all ones.

`Statement` gives the uniform level `r = 1` for copositive matrices with leading Horn block
and last row and column `(b, 1)`. `ExistenceStatement` is the corresponding restriction of
the affirmative answer to Question 5.1.
-/

set_option autoImplicit false

namespace BorderedHornSix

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

/-- The Horn matrix: `1` on the diagonal and for neighbours on the 5-cycle, `-1` otherwise. -/
def horn : Matrix (Fin 5) (Fin 5) ℝ :=
  !![ 1,  1, -1, -1,  1;
      1,  1,  1, -1, -1;
     -1,  1,  1,  1, -1;
     -1, -1,  1,  1,  1;
      1, -1, -1,  1,  1]

/-- The bordered Horn matrix `[[H, b], [bᵀ, 1]]`. -/
def borderedHorn (b : Fin 5 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![  1,   1,  -1,  -1,   1, b 0;
       1,   1,   1,  -1,  -1, b 1;
      -1,   1,   1,   1,  -1, b 2;
      -1,  -1,   1,   1,   1, b 3;
       1,  -1,  -1,   1,   1, b 4;
     b 0, b 1, b 2, b 3, b 4,   1]

/-- Every copositive bordered Horn matrix `[[H, b], [bᵀ, 1]]` lies in `K_6^{(1)}`.
The level is independent of `b`. -/
def Statement : Prop :=
  ∀ b : Fin 5 → ℝ, borderedHorn b ∈ copositive 6 → borderedHorn b ∈ parrilo 6 1

/-- Question 5.1 of arXiv:2205.05381v1, affirmative form, for the bordered Horn matrices: every
`M = [[H, b], [bᵀ, 1]] ∈ COP_6` lies in `K_6^{(r)}` for some `r`. -/
def ExistenceStatement : Prop :=
  ∀ b : Fin 5 → ℝ, borderedHorn b ∈ copositive 6 → ∃ r : ℕ, borderedHorn b ∈ parrilo 6 r

end BorderedHornSix

import Mathlib

set_option autoImplicit false

/-!
# The quadratic von Neumann constant of triples of real Varopoulos operators

The operators and the constant are those of Gupta, Ray, *On a question of N. Th. Varopoulos and the
constant `C₂(n)`*, arXiv:1611.06726v3. Definition 2.5 (`T_x = T_{x,x}`, `x` in a separable Hilbert
space `H`), used in Section 3.1 for real vectors: the operator `T_x` on `ℂ ⊕ H ⊕ ℂ` has the block
matrix `[[0, xᵀ, 0], [0, 0, x], [0, 0, 0]]`. Section 3.1: `C₂(δ_n)` is the supremum of `‖p(T)‖` over
`T = (T_{x₁}, …, T_{xₙ})` with real `‖x_j‖ ≤ 1` and over homogeneous quadratic polynomials `p` with
`|p| ≤ 1` on the polydisc.

The statement: for `n = 3` this constant is `√((35 + 13 √13) / 54) = 1.2313…`; it is attained on
`4 × 4` matrices; the same number is the polarization constant of homogeneous quadratic polynomials
on the complex space `ℓ_∞³`.
-/

namespace VaropoulosConstant

open scoped Matrix.Norms.L2Operator

/-! ## Varopoulos operators -/

/-- Coordinates of `ℂ ⊕ ℂᵐ ⊕ ℂ`: `m + 2` indices. -/
abbrev Coord (m : ℕ) : Type := Unit ⊕ Fin m ⊕ Unit

/-- The Varopoulos operator of a real vector, with block matrix
`[[0, xᵀ, 0], [0, 0, x], [0, 0, 0]]` on `ℂ ⊕ ℂᵐ ⊕ ℂ`. Matrices carry the operator norm of
Euclidean spaces. -/
def varopoulos {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : Matrix (Coord m) (Coord m) ℂ :=
  Matrix.fromBlocks 0 (Matrix.fromCols (Matrix.of fun _ j => (x j : ℂ)) 0)
    0 (Matrix.fromBlocks 0 (Matrix.of fun i _ => (x i : ℂ)) 0 0)

/-! ## Homogeneous quadratic polynomials in three variables -/

/-- The symmetric bilinear form `∑ A_jk z_j w_k`. -/
def bilin (A : Matrix (Fin 3) (Fin 3) ℂ) (z w : Fin 3 → ℂ) : ℂ :=
  ∑ j, ∑ k, A j k * (z j * w k)

/-- The homogeneous quadratic polynomial `p_A(z) = ∑ A_jk z_j z_k`. -/
def quad (A : Matrix (Fin 3) (Fin 3) ℂ) (z : Fin 3 → ℂ) : ℂ := bilin A z z

/-- `M` is a bound of `|p_A|` on the closed unit polydisc. -/
def BoundedBy (A : Matrix (Fin 3) (Fin 3) ℂ) (M : ℝ) : Prop :=
  ∀ z : Fin 3 → ℂ, (∀ j, ‖z j‖ ≤ 1) → ‖quad A z‖ ≤ M

/-- The value `p_A(T) = ∑ A_jk T_j T_k` on a triple of square matrices. -/
def quadOp {ι : Type} [Fintype ι] (A : Matrix (Fin 3) (Fin 3) ℂ)
    (T : Fin 3 → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ j, ∑ k, A j k • (T j * T k)

/-! ## The constants -/

/-- The numbers `c` with `‖p_A(T)‖ ≤ c ‖p_A‖` for all triples `T` of Varopoulos operators of real
vectors of `ℝᵐ` of norm at most one and all homogeneous quadratic polynomials `p_A`. -/
def vonNeumannConstants (m : ℕ) : Set ℝ :=
  {c | ∀ x : Fin 3 → EuclideanSpace ℝ (Fin m), (∀ j, ‖x j‖ ≤ 1) →
    ∀ A : Matrix (Fin 3) (Fin 3) ℂ, A.IsSymm → ∀ M : ℝ, BoundedBy A M →
      ‖quadOp A fun j => varopoulos (x j)‖ ≤ c * M}

/-- The numbers `c` with `|∑ A_jk z_j w_k| ≤ c ‖p_A‖` for all `z`, `w` in the closed unit polydisc
and all homogeneous quadratic polynomials `p_A`. -/
def polarizationConstants : Set ℝ :=
  {c | ∀ A : Matrix (Fin 3) (Fin 3) ℂ, A.IsSymm → ∀ M : ℝ, BoundedBy A M →
    ∀ z w : Fin 3 → ℂ, (∀ j, ‖z j‖ ≤ 1) → (∀ j, ‖w j‖ ≤ 1) → ‖bilin A z w‖ ≤ c * M}

/-- The number `√((35 + 13 √13) / 54)`. -/
noncomputable def cStar : ℝ := √((35 + 13 * √13) / 54)

/-! ## The statement -/

/-- 1. `cStar` is the least constant which is good for the triples of Varopoulos operators of all
sizes `m + 2`.
2. It is the least constant already for `m = 2`, that is, for `4 × 4` matrices.
3. It is the polarization constant of homogeneous quadratic polynomials on `ℓ_∞³`. -/
def Statement : Prop :=
  IsLeast {c | ∀ m, c ∈ vonNeumannConstants m} cStar ∧
    IsLeast (vonNeumannConstants 2) cStar ∧
    IsLeast polarizationConstants cStar

end VaropoulosConstant

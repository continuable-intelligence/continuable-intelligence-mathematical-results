import Mathlib

/-!
# Optimal column subset selection of the worst case matrix and volume sampling

The definitions follow Amsel et al., *Linear Systems and Eigenvalue Problems: Open Questions from a
Simons Workshop*, arXiv:2602.05394v3, Section 4.2, Problem 4.7, formulas (15) and (16).

`x k lam` is (15) and `y k lam` is (16). `Statement` concerns `k = n - 2`; `StatementR42` is the
value of the constant `R_{4,2}` of Holden (OpenProblemsInNLA, TR-03), stated separately.
-/

set_option autoImplicit false

namespace SeidelVolumeSampling

open Matrix Finset

section Definitions

variable {n : ℕ}

/-- The principal block `K_{I,I}`. -/
def block (K : Matrix (Fin n) (Fin n) ℝ) (I : Finset (Fin n)) : Matrix I I ℝ :=
  K.submatrix Subtype.val Subtype.val

/-- The trace error of the columns `I`: `Tr[K - K_{:,I} K_{I,I}⁻¹ K_{I,:}]`. -/
noncomputable def error (K : Matrix (Fin n) (Fin n) ℝ) (I : Finset (Fin n)) : ℝ :=
  (K - K.submatrix id (Subtype.val : I → Fin n) * (block K I)⁻¹ *
    K.submatrix (Subtype.val : I → Fin n) id).trace

/-- The error of the best `k` columns: `min_{I ⊆ [n], |I| = k}`. -/
noncomputable def bestError (k : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⨅ I : {I : Finset (Fin n) // I.card = k}, error K I.1

/-- `Vᵀ diag(lam) V`. -/
def conj (V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Vᵀ * diagonal lam * V

/-- The values `min_{|I| = k} Tr[K - K_{:,I} K_{I,I}⁻¹ K_{I,:}]`, where `K = Vᵀ diag(lam) V` and `V`
runs over the real orthogonal matrices. -/
def bestErrors (k : ℕ) (lam : Fin n → ℝ) : Set ℝ :=
  {r | ∃ V ∈ orthogonalGroup (Fin n) ℝ, bestError k (conj V lam) = r}

/-- `x_k(lam)`, formula (15). The maximum is attained for positive `lam` and `k ≤ n`
(`isGreatest_x`). -/
noncomputable def x (k : ℕ) (lam : Fin n → ℝ) : ℝ :=
  sSup (bestErrors k lam)

/-- The mean of the trace error over the `k`-DPP of `K`, in which the probability of `I` is
proportional to `det K_{I,I}`. -/
noncomputable def samplingMean (k : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ I ∈ powersetCard k univ, (block K I).det * error K I) /
    ∑ I ∈ powersetCard k univ, (block K I).det

/-- `y_k(lam)`, formula (16): the mean at `K = diag(lam)`. It is `(k + 1) e_{k+1}(lam) / e_k(lam)`
(`y_eq`). -/
noncomputable def y (k : ℕ) (lam : Fin n → ℝ) : ℝ :=
  samplingMean k (diagonal lam)

/-- A Seidel matrix: symmetric, with zero diagonal and with off-diagonal entries `1` or `-1`. -/
def IsSeidel (S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  S.IsSymm ∧ (∀ i, S i i = 0) ∧ ∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1

/-- Every principal `2 × 2` block of `L` has trace equal to `c` times its determinant. -/
def IsBalanced (L : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) : Prop :=
  ∀ i j, i ≠ j → L i i + L j j = c * (L i i * L j j - L i j * L j i)

end Definitions

/-- For positive definite `K` the errors of all sets of `n - 2` columns are equal to `c` exactly
when `K⁻¹` is balanced with the constant `c`. -/
def EqualErrors : Prop :=
  ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ), K.PosDef → ∀ c : ℝ,
    (∀ I : Finset (Fin n), I.card + 2 = n → error K I = c) ↔ IsBalanced K⁻¹ c

/-- The spectra with `x_{n-2} = y_{n-2}` are the spectra of the inverses of balanced matrices. -/
def EqualityCase : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ lam : Fin n → ℝ, (∀ i, 0 < lam i) →
    (x (n - 2) lam = y (n - 2) lam ↔
      ∃ V ∈ orthogonalGroup (Fin n) ℝ, ∃ c : ℝ, IsBalanced (conj V lam)⁻¹ c)

/-- For a Seidel matrix `S` with `a I + b S` positive definite, all errors of `n - 2` columns of
`(a I + b S)⁻¹` are equal to `2 a / (a² - b²)`, and `x_{n-2} = y_{n-2}` at its spectrum. -/
def SeidelCase : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (S : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ), IsSeidel S →
    (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • S).PosDef →
      (∀ I : Finset (Fin n), I.card + 2 = n →
        error (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • S)⁻¹ I = 2 * a / (a ^ 2 - b ^ 2)) ∧
      ∀ V ∈ orthogonalGroup (Fin n) ℝ, ∀ lam : Fin n → ℝ,
        conj V lam = (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • S)⁻¹ →
          x (n - 2) lam = y (n - 2) lam

/-- For every `n ≥ 3` there are `n` distinct positive numbers with `x_{n-2} = y_{n-2}`. -/
def SimpleSpectra : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ lam : Fin n → ℝ, (∀ i, 0 < lam i) ∧ Function.Injective lam ∧
    x (n - 2) lam = y (n - 2) lam

/-- For every even `n ≥ 4` such a spectrum is the spectrum of `(a I + b S)⁻¹` with `S` Seidel. -/
def SeidelSimpleSpectra : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∃ (S : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ), IsSeidel S ∧
      (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • S).PosDef ∧ V ∈ orthogonalGroup (Fin n) ℝ ∧
        conj V lam = (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • S)⁻¹ ∧ Function.Injective lam

/-- Equality in the case `k = n - 2`. -/
def Statement : Prop :=
  EqualErrors ∧ EqualityCase ∧ SeidelCase ∧ SimpleSpectra ∧ SeidelSimpleSpectra

/-- The set of the ratios `y_k(lam) / x_k(lam)` over `lam ∈ (0, ∞)^n`. Its supremum is `R_{n,k}`. -/
def ratios (n k : ℕ) : Set ℝ :=
  {r | ∃ lam : Fin n → ℝ, (∀ i, 0 < lam i) ∧ y k lam / x k lam = r}

/-- The exact value `R_{4,2} = 6 / (3 + √5)`, that is, `inf x_2 / y_2 = (3 + √5) / 6`. -/
def StatementR42 : Prop :=
  IsLUB (ratios 4 2) (6 / (3 + √5))

end SeidelVolumeSampling

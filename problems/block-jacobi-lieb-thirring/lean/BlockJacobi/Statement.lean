import Mathlib

set_option autoImplicit false

/-!
# The sharp Hundertmark-Simon eigenvalue inequality for block Jacobi matrices

Laptev, Loss, Schimmer (arXiv:2012.13793v2, Theorem 1.1) prove for scalar Jacobi operators
`∑ (E_j² - 4)^{1/2} ≤ ∑ |b_n| + 4 ∑ (a_n - 1)_+`, the sum over the eigenvalues outside `[-2, 2]`;
this was a conjecture of Hundertmark and Simon (arXiv:math-ph/0112027v1, Section 3). The statement
below is the same inequality for matrix entries `A_n`, `B_n` of order `q`, with
`∑ tr |B_n| + 4 ∑ tr (|A_n| - 1)_+` on the right, `|A| = (A* A)^{1/2}`.

The statement covers finite block Jacobi matrices with `N` diagonal blocks and block Jacobi
operators on `ℓ²(ℤ; ℂ^q)`, and says that the constants `1` and `4` are the least possible on
the line (Hundertmark, Simon, Examples 4.1 and 4.2, for scalar entries).
-/

namespace BlockJacobi

open Finset

/-! ## Block Jacobi matrices -/

/-- The finite block Jacobi matrix with diagonal blocks `B 0, …, B (N - 1)` and off-diagonal blocks
`A 0, …, A (N - 2)` above the diagonal, `(A 0)ᴴ, …, (A (N - 2))ᴴ` below it. -/
def jacobi {q : ℕ} (N : ℕ) (A B : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin N × Fin q) (Fin N × Fin q) ℂ :=
  Matrix.of fun i j =>
    if (j.1 : ℕ) = i.1 then B i.1 i.2 j.2
    else if (j.1 : ℕ) = i.1 + 1 then A i.1 i.2 j.2
    else if (i.1 : ℕ) = j.1 + 1 then (A j.1).conjTranspose i.2 j.2
    else 0

/-- A block Jacobi matrix with Hermitian diagonal blocks is Hermitian. -/
theorem isHermitian_jacobi {q : ℕ} (N : ℕ) (A : ℕ → Matrix (Fin q) (Fin q) ℂ)
    {B : ℕ → Matrix (Fin q) (Fin q) ℂ} (hB : ∀ n, (B n).IsHermitian) :
    (jacobi N A B).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, jacobi, Matrix.of_apply]
  by_cases h₁ : (j.1 : ℕ) = i.1
  · rw [if_pos h₁, if_pos h₁.symm, h₁]
    exact (hB _).apply _ _
  · rw [if_neg h₁, if_neg (Ne.symm h₁)]
    by_cases h₂ : (j.1 : ℕ) = i.1 + 1
    · rw [if_neg (by omega), if_pos h₂, if_pos h₂]
      simp
    · by_cases h₃ : (i.1 : ℕ) = j.1 + 1
      · rw [if_pos h₃, if_neg h₂, if_pos h₃]
      · simp [h₂, h₃]

/-! ## The right hand side -/

/-- `tr |B|` of a Hermitian matrix: the sum of the absolute values of its eigenvalues. -/
noncomputable def traceAbs {q : ℕ} {B : Matrix (Fin q) (Fin q) ℂ} (hB : B.IsHermitian) : ℝ :=
  ∑ i, |hB.eigenvalues i|

/-- `tr B₊` of a Hermitian matrix: the sum of its positive eigenvalues. -/
noncomputable def tracePos {q : ℕ} {B : Matrix (Fin q) (Fin q) ℂ} (hB : B.IsHermitian) : ℝ :=
  ∑ i, max (hB.eigenvalues i) 0

/-- `tr B₋` of a Hermitian matrix: minus the sum of its negative eigenvalues. -/
noncomputable def traceNeg {q : ℕ} {B : Matrix (Fin q) (Fin q) ℂ} (hB : B.IsHermitian) : ℝ :=
  ∑ i, max (-hB.eigenvalues i) 0

/-- `tr (|A| - 1)₊`: the sum of `s - 1` over the singular values `s > 1` of `A`, the singular values
being the square roots of the eigenvalues of `Aᴴ A`. -/
noncomputable def excess {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ) : ℝ :=
  ∑ i, max (√((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i) - 1) 0

/-! ## The statement -/

/-- Finite block Jacobi matrices: the sum over all eigenvalues, with multiplicity. -/
def FiniteBound : Prop :=
  ∀ (N q : ℕ) (A B : ℕ → Matrix (Fin q) (Fin q) ℂ) (hB : ∀ n, (B n).IsHermitian),
    ∑ i, √(max ((isHermitian_jacobi N A hB).eigenvalues i ^ 2 - 4) 0) ≤
      ∑ n ∈ range N, traceAbs (hB n) + 4 * ∑ n ∈ range (N - 1), excess (A n)

/-- Finite block Jacobi matrices, one sign: the eigenvalues above `2`, then those below `-2`. -/
def OneSidedBound : Prop :=
  ∀ (N q : ℕ) (A B : ℕ → Matrix (Fin q) (Fin q) ℂ) (hB : ∀ n, (B n).IsHermitian),
    (∑ i with 2 < (isHermitian_jacobi N A hB).eigenvalues i,
        √((isHermitian_jacobi N A hB).eigenvalues i ^ 2 - 4) ≤
      ∑ n ∈ range N, tracePos (hB n) + 2 * ∑ n ∈ range (N - 1), excess (A n)) ∧
    (∑ i with (isHermitian_jacobi N A hB).eigenvalues i < -2,
        √((isHermitian_jacobi N A hB).eigenvalues i ^ 2 - 4) ≤
      ∑ n ∈ range N, traceNeg (hB n) + 2 * ∑ n ∈ range (N - 1), excess (A n))

/-- The whole line, blocks of order `q`, constants `c₁` and `c₂`. `ℓ²(ℤ; ℂ^q)` is
`lp (fun _ : ℤ => EuclideanSpace ℂ (Fin q)) 2`; the block Jacobi operator acts by
`(J u)(n) = (A_{n-1})ᴴ u(n-1) + B_n u(n) + A_n u(n+1)`. For every finite orthonormal family of
eigenvectors, with real eigenvalues `E i`, the sum of `(E_i² - 4)^{1/2}` over `|E_i| > 2` is at most
`c₁ ∑ tr |B_n| + c₂ ∑ tr (|A_n| - 1)₊`. -/
def LineBound (q : ℕ) (c₁ c₂ : ℝ) : Prop :=
  ∀ (A B : ℤ → Matrix (Fin q) (Fin q) ℂ) (hB : ∀ n, (B n).IsHermitian),
    (Summable fun n => traceAbs (hB n)) → (Summable fun n => excess (A n)) →
    ∀ (k : ℕ) (E : Fin k → ℝ) (u : Fin k → lp (fun _ : ℤ => EuclideanSpace ℂ (Fin q)) 2),
      Orthonormal ℂ u →
      (∀ i n, (A (n - 1)).conjTranspose.mulVec (u i (n - 1)) + (B n).mulVec (u i n) +
          (A n).mulVec (u i (n + 1)) = (E i : ℂ) • (u i n : Fin q → ℂ)) →
      ∑ i, √(max (E i ^ 2 - 4) 0) ≤ c₁ * ∑' n, traceAbs (hB n) + c₂ * ∑' n, excess (A n)

/-- 1. The inequality for finite block Jacobi matrices, with the constants `1` and `4`.
2. Its one-sided forms.
3. The inequality on the whole line, for blocks of every order, with the same constants.
4. The constants are the least possible on the whole line, already for scalar entries. -/
def Statement : Prop :=
  FiniteBound ∧ OneSidedBound ∧ (∀ q, LineBound q 1 4) ∧
    ∀ c₁ c₂, LineBound 1 c₁ c₂ → 1 ≤ c₁ ∧ 4 ≤ c₂

end BlockJacobi

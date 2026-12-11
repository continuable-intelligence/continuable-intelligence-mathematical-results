import BlockJacobi.Main

set_option autoImplicit false

/-!
# Checks of the definitions
-/

namespace BlockJacobi

open Finset Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {N q : ℕ}

/-! ## The entries of a block Jacobi matrix -/

theorem jacobi_diag (A B : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : Fin N) (a b : Fin q) :
    jacobi N A B (n, a) (n, b) = B n a b := by
  simp [jacobi]

theorem jacobi_upper (A B : ℕ → Matrix (Fin q) (Fin q) ℂ) {n m : Fin N} (h : (m : ℕ) = n + 1)
    (a b : Fin q) : jacobi N A B (n, a) (m, b) = A n a b := by
  simp [jacobi, h]

theorem jacobi_lower (A B : ℕ → Matrix (Fin q) (Fin q) ℂ) {n m : Fin N} (h : (m : ℕ) = n + 1)
    (a b : Fin q) : jacobi N A B (m, a) (n, b) = (A n)ᴴ a b := by
  simp only [jacobi, of_apply]
  rw [if_neg (by omega), if_neg (by omega), if_pos h]

theorem jacobi_far (A B : ℕ → Matrix (Fin q) (Fin q) ℂ) {n m : Fin N} (h₁ : (m : ℕ) ≠ n)
    (h₂ : (m : ℕ) ≠ n + 1) (h₃ : (n : ℕ) ≠ m + 1) (a b : Fin q) :
    jacobi N A B (n, a) (m, b) = 0 := by
  simp [jacobi, h₁, h₂, h₃]

/-! ## The right hand side in the functional calculus -/

theorem trace_cfc {M : Matrix (Fin q) (Fin q) ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    (cfc f M).trace = ((∑ i, f (hM.eigenvalues i) : ℝ) : ℂ) := by
  rw [hM.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_comm, ← Matrix.mul_assoc,
    Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]
  simp

/-- `traceAbs` is the trace of `|B|`. -/
theorem traceAbs_eq {B : Matrix (Fin q) (Fin q) ℂ} (hB : B.IsHermitian) :
    (CFC.abs B).trace = (traceAbs hB : ℂ) := by
  rw [CFC.abs_eq_cfc_norm B hB, trace_cfc hB]
  rfl

/-- `tracePos` is the trace of the positive part, `traceNeg` of the negative part. -/
theorem tracePos_eq {B : Matrix (Fin q) (Fin q) ℂ} (hB : B.IsHermitian) :
    (cfc (fun x : ℝ => max x 0) B).trace = (tracePos hB : ℂ) ∧
      (cfc (fun x : ℝ => max (-x) 0) B).trace = (traceNeg hB : ℂ) :=
  ⟨trace_cfc hB _, trace_cfc hB _⟩

/-- `excess A` is the trace of `(|A| - 1)₊`, `|A| = (Aᴴ A)^{1/2}`. -/
theorem excess_eq (A : Matrix (Fin q) (Fin q) ℂ) :
    (cfc (fun x : ℝ => max (x - 1) 0) (CFC.abs A)).trace = (excess A : ℂ) := by
  have hH := isHermitian_conjTranspose_mul_self A
  have h1 : CFC.abs A = cfc Real.sqrt (Aᴴ * A) := by
    rw [CFC.abs, CFC.sqrt_eq_real_sqrt _ (star_mul_self_nonneg A), cfcₙ_eq_cfc]
    rfl
  have h2 : cfc (fun x : ℝ => max (x - 1) 0) (cfc Real.sqrt (Aᴴ * A)) =
      cfc (fun x : ℝ => max (√x - 1) 0) (Aᴴ * A) :=
    (cfc_comp' (fun x : ℝ => max (x - 1) 0) Real.sqrt (Aᴴ * A) (by fun_prop) (by fun_prop)
      hH.isSelfAdjoint).symm
  rw [h1, h2, trace_cfc hH]
  rfl

/-! ## Degenerate data -/

/-- A contraction has no excess: for `A_n` contractions and `B_n = 0` the right side vanishes. -/
theorem excess_eq_zero {A : Matrix (Fin q) (Fin q) ℂ}
    (h : ∀ i, (isHermitian_conjTranspose_mul_self A).eigenvalues i ≤ 1) : excess A = 0 :=
  sum_eq_zero fun i _ => max_eq_right (sub_nonpos.mpr (Real.sqrt_le_one.mpr (h i)))

/-- For one block the finite inequality is about the eigenvalues of `B 0` alone. -/
theorem finite_one (A B : ℕ → Matrix (Fin q) (Fin q) ℂ) (hB : ∀ n, (B n).IsHermitian) :
    ∑ i, √(max ((isHermitian_jacobi 1 A hB).eigenvalues i ^ 2 - 4) 0) ≤ traceAbs (hB 0) := by
  simpa using finiteBound 1 q A B hB

/-- The whole-line inequality fails when a constant is lowered, so its hypotheses are satisfied by
operators with eigenvalues outside `[-2, 2]`. -/
theorem not_lineBound {c₁ c₂ : ℝ} (h : c₁ < 1 ∨ c₂ < 4) : ¬LineBound 1 c₁ c₂ := by
  intro h'
  have h1 := one_le_of_lineBound h'
  have h2 := four_le_of_lineBound h'
  rcases h with h | h <;> linarith

/-- Objects satisfying the hypotheses of the four parts of `Statement`: on the line, the scalar
operator with `b_0 = 1` and its eigenvalue `√5`. -/
theorem statement_witness :
    (∃ (_ q : ℕ) (_ B : ℕ → Matrix (Fin q) (Fin q) ℂ) (_ : ∀ n, (B n).IsHermitian), True) ∧
    (∃ (_ q : ℕ) (_ B : ℕ → Matrix (Fin q) (Fin q) ℂ) (_ : ∀ n, (B n).IsHermitian), True) ∧
    (∃ (q : ℕ) (A B : ℤ → Matrix (Fin q) (Fin q) ℂ) (hB : ∀ n, (B n).IsHermitian)
      (_ : Summable fun n => traceAbs (hB n)) (_ : Summable fun n => excess (A n))
      (k : ℕ) (E : Fin k → ℝ) (u : Fin k → lp (fun _ : ℤ => EuclideanSpace ℂ (Fin q)) 2)
      (_ : Orthonormal ℂ u)
      (_ : ∀ i n, (A (n - 1)).conjTranspose.mulVec (u i (n - 1)) + (B n).mulVec (u i n) +
        (A n).mulVec (u i (n + 1)) = (E i : ℂ) • (u i n : Fin q → ℂ)), True) ∧
    ∃ (c₁ c₂ : ℝ) (_ : LineBound 1 c₁ c₂), True := by
  obtain ⟨u, hu, heig⟩ := point_eigenvector
  refine ⟨⟨2, 1, fun _ => sc 2, fun _ => sc 1, fun _ => isHermitian_sc 1, trivial⟩,
    ⟨2, 1, fun _ => sc 2, fun _ => sc 1, fun _ => isHermitian_sc 1, trivial⟩,
    ⟨1, fun _ => sc 1, fun n => sc (point n), fun n => isHermitian_sc (point n), summable_point,
      ?_, 1, fun _ => √5, fun _ => u,
      ⟨fun _ => hu, fun i j hij => absurd (Subsingleton.elim i j) hij⟩, fun _ n => heig n, trivial⟩,
    1, 4, lineBound 1, trivial⟩
  simp only [excess_one]
  exact summable_zero

end BlockJacobi

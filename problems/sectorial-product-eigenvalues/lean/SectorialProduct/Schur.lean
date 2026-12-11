import SectorialProduct.Wedge

set_option autoImplicit false

/-!
# Unitary triangularization
-/

namespace SectorialProduct

open Matrix

/-- There is a unitary matrix `U` whose first column is an eigenvector of `M`; the first column of
`Uᴴ * M * U` is zero below the diagonal. -/
lemma exists_unitary_column {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, Uᴴ * U = 1 ∧
      ∀ i : Fin n, (Uᴴ * M * U) i.succ 0 = 0 := by
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (K := ℂ) (toEuclideanLin M)
  obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
  have hw0 : w ≠ 0 := hw.2
  set v : EuclideanSpace ℂ (Fin (n + 1)) := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have hMv : toEuclideanLin M v = z • v := by
    rw [map_smul, hw.apply_eq_smul, smul_comm]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℂ)
    (E := EuclideanSpace ℂ (Fin (n + 1))) (ι := Fin (n + 1)) (by simp)
    (v := fun _ => v) (s := {0}) (by
      constructor
      · intro i
        exact hv
      · intro i j hij
        exact absurd (Subsingleton.elim i j) hij)
  have hb0 : b 0 = v := hb 0 rfl
  refine ⟨of fun i j => b j i, ?_, fun i => ?_⟩
  · ext i j
    have h := b.inner_eq_ite i j
    rw [PiLp.inner_apply] at h
    rw [mul_apply, one_apply, ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  · have h := b.inner_eq_ite i.succ 0
    rw [if_neg (Fin.succ_ne_zero i), PiLp.inner_apply] at h
    have hM : ∀ k, (M * of fun i j => b j i) k 0 = z * b 0 k := by
      intro k
      have := congrArg (fun x : EuclideanSpace ℂ (Fin (n + 1)) => x k) hMv
      simp only [PiLp.smul_apply, smul_eq_mul] at this
      rw [hb0, ← this]
      simp [mul_apply, hb0, toLpLin_apply, mulVec, dotProduct]
    rw [Matrix.mul_assoc, mul_apply]
    simp only [hM]
    calc ∑ k, (of fun i j => b j i)ᴴ i.succ k * (z * b 0 k)
        = z * ∑ k, inner ℂ (b i.succ k) (b 0 k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [conjTranspose_apply, of_apply, RCLike.inner_apply, RCLike.star_def]
          ring
      _ = 0 := by rw [h, mul_zero]

/-- The block matrix `1 ⊕ V`. -/
def border {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (V i') j) i

/-- Every complex square matrix is unitarily similar to an upper triangular matrix. -/
theorem exists_unitary_upperTriangular (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ * U = 1 ∧ ∀ i j, j < i → (Uᴴ * M * U) i j = 0 := by
  induction n with
  | zero => exact ⟨1, by simp, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨U, hU, hM⟩ := exists_unitary_column M
    set N := Uᴴ * M * U
    obtain ⟨V, hV, hN⟩ := ih (N.submatrix Fin.succ Fin.succ)
    have hB : (border V)ᴴ * border V = 1 := by
      ext i j
      rw [mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [border]
      · simp [border, one_apply, (Fin.succ_ne_zero j').symm]
      · simp [border, one_apply]
      · have h := congrFun (congrFun hV i') j'
        rw [mul_apply] at h
        simpa [border, one_apply] using h
    refine ⟨U * border V, ?_, ?_⟩
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul, hB]
    · have hE : (U * border V)ᴴ * M * (U * border V) = (border V)ᴴ * N * border V := by
        simp only [N, conjTranspose_mul, Matrix.mul_assoc]
      rw [hE]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro h
        exact absurd h (Fin.not_lt_zero j)
      · refine Fin.cases (fun _ => ?_) (fun j' hj => ?_) j
        · rw [mul_apply, Fin.sum_univ_succ]
          simp [border, mul_apply, Fin.sum_univ_succ, hM]
        · have h := hN i' j' (Fin.succ_lt_succ_iff.mp hj)
          rw [mul_apply, Fin.sum_univ_succ]
          simp only [mul_apply, submatrix_apply, conjTranspose_apply] at h
          simpa [border, mul_apply, Fin.sum_univ_succ] using h

end SectorialProduct

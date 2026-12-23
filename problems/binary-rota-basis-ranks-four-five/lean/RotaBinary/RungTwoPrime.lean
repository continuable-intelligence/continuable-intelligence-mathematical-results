import RotaBinary.RungTwo

/-!
# Property `R2` without prescriptions, and the column replacement identity

* `R2'`: property `R2` with the empty prescription, the only case `vectorStatementAt_of_r2` uses;
  `r2'_of_r2`, `vectorStatementAt_of_r2'`.
* `det_columnNormal_replace`: replacing the entries of one column `c0` changes the
  determinant of the normal matrix to the determinant of the new column completed by the vector
  `z = adjugate H *ᵥ e c0` (the common kernel vector of the other normals).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- Property `R2` with the empty prescription: `n` bases of `𝔽₂ⁿ⁺¹` admit a placement whose column
normals are linearly independent. -/
def R2' (n : ℕ) : Prop :=
  ∀ A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2, (∀ i, LinearIndependent (ZMod 2) (A i)) →
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ)

theorem r2'_of_r2 {n : ℕ} (h : R2 n) : R2' n := by
  intro A hA
  obtain ⟨σ, -, hσ⟩ := h A hA (fun _ => none) (fun _ _ _ _ h1 => by simp at h1)
  exact ⟨σ, hσ⟩

/-- The reduction needs only the empty prescription. -/
theorem vectorStatementAt_of_r2' {n : ℕ} (h : R2' n) : VectorStatementAt (n + 1) := by
  intro B hB
  obtain ⟨σ, hσ⟩ := h (fun i => B i.castSucc) (fun i => hB _)
  obtain ⟨τ, hτ⟩ := exists_matching_of_normals _ σ hσ (B (Fin.last n)) (hB _)
  refine ⟨Fin.snoc (α := fun _ => Equiv.Perm (Fin (n + 1))) σ τ, fun j => ?_⟩
  convert hτ j using 1
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp

/-- **Column replacement.** If `A'` agrees with `A` on every column of the placement `σ` except
`c0`, the normal determinant of `A'` is the determinant of the new column `c0` completed by
`z = adjugate H *ᵥ e c0`, where `H` is the normal matrix of `A`. -/
theorem det_columnNormal_replace {n : ℕ} (A A' : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (σ : Fin n → Equiv.Perm (Fin (n + 1))) (c0 : Fin (n + 1))
    (h : ∀ c, c ≠ c0 → ∀ i, A' i (σ i c) = A i (σ i c)) :
    (Matrix.of (columnNormal A' σ)).det =
      (snocRows (fun i => A' i (σ i c0))
        ((Matrix.of (columnNormal A σ)).adjugate *ᵥ Pi.single c0 1)).det := by
  set H : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) := Matrix.of (columnNormal A σ) with hH
  have hupd : Matrix.of (columnNormal A' σ) = H.updateRow c0 (columnNormal A' σ c0) := by
    ext c j
    by_cases hc : c = c0
    · subst hc; simp
    · rw [updateRow_ne hc, hH, of_apply, of_apply, columnNormal, columnNormal]
      congr 2
      funext i
      exact h c hc i
  have hT : H.updateRow c0 (columnNormal A' σ c0) = (Hᵀ.updateCol c0 (columnNormal A' σ c0))ᵀ := by
    rw [← updateRow_transpose, transpose_transpose]
  rw [hupd, hT, det_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose,
    det_snocRows]
  simp only [mulVec, dotProduct, transpose_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

end RotaBinary

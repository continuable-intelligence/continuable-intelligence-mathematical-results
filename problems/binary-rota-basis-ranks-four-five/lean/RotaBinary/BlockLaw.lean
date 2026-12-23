import RotaBinary.ColumnCoord

/-!
# Block-diagonal normal matrices (first lemma of the block law)

`blockDiag_coord`: if the coordinates of `𝔽₂ⁿ⁺¹` are read through an equivalence
`e : Fin (n + 1) ≃ ι × o` with blocks indexed by `o`, and the block-diagonal matrix of invertible
blocks `g j` (reindexed by `e`) sends every entry placed in column `c` to a vector with coordinate
`c` zero, then the column normals of the placement are linearly independent, as soon as every
column is independent.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

variable {n : ℕ}

/-- The determinant of a reindexed block-diagonal matrix is the product of the block
determinants. -/
theorem det_blockDiagonal_reindex {ι o : Type} [Fintype ι] [DecidableEq ι] [Fintype o]
    [DecidableEq o] (e : Fin (n + 1) ≃ ι × o) (g : o → Matrix ι ι (ZMod 2)) :
    ((blockDiagonal g).submatrix e e).det = ∏ j, (g j).det := by
  rw [det_submatrix_equiv_self, det_blockDiagonal]

/-- **Block-diagonal coordinate certificate.** -/
theorem blockDiag_coord {ι o : Type} [Fintype ι] [DecidableEq ι] [Finite o] [DecidableEq o]
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (σ : Fin n → Equiv.Perm (Fin (n + 1)))
    (e : Fin (n + 1) ≃ ι × o) (g : o → Matrix ι ι (ZMod 2)) (hg : ∀ j, (g j).det ≠ 0)
    (hz : ∀ i c, ((blockDiagonal g).submatrix e e *ᵥ A i (σ i c)) c = 0)
    (hcol : ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c)) :
    LinearIndependent (ZMod 2) (columnNormal A σ) := by
  have : Fintype o := Fintype.ofFinite o
  rw [linearIndependent_columnNormal_iff_coord]
  refine ⟨hcol, (blockDiagonal g).submatrix e e, ?_, hz⟩
  rw [det_blockDiagonal_reindex]
  exact Finset.prod_ne_zero_iff.2 fun j _ => hg j

/-- The vanishing condition of `blockDiag_coord` read inside one block: the coordinate `c`, in
block `(e c).2` at slot `(e c).1`, sees only the entries of that block. -/
theorem blockDiagonal_reindex_mulVec_apply {ι o : Type} [Fintype ι] [Finite o]
    [DecidableEq o] (e : Fin (n + 1) ≃ ι × o) (g : o → Matrix ι ι (ZMod 2))
    (v : Fin (n + 1) → ZMod 2) (c : Fin (n + 1)) :
    ((blockDiagonal g).submatrix e e *ᵥ v) c =
      ∑ r, g (e c).2 (e c).1 r * v (e.symm (r, (e c).2)) := by
  have : Fintype o := Fintype.ofFinite o
  simp only [mulVec, dotProduct, submatrix_apply]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, blockDiagonal_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single (e c).2]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

end RotaBinary

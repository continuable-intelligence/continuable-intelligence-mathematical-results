import Mathlib

/-!
# The PPT moment matrix and the diagonal moment matrix `diag(4, 2, 1, 1, 1, 1, 1)`

A state of the symmetric class on `ℂ² ⊗ ℂᴺ` is `Δ H Δ*` with `Δ e_p = ∑_{a+i=p} e_a ⊗ e_i`
and `H ≥ 0` an `(N+1) × (N+1)` moment matrix. Its partial transpose on the qubit is the PPT
moment matrix `M(H)[(a,i),(b,j)] = H (i+b) (j+a)` (`pptMoment`). This file proves that for
`Hsix = diag(4, 2, 1, 1, 1, 1, 1)` both `Hsix` and `M(Hsix)` are positive semidefinite, the
latter by an explicit factor `M(Hsix) = Aᴴ A` (`pptMoment_hsix`).
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QubitPPTExtension
/-- The PPT moment map: `M(H)[(a,i),(b,j)] = H (i+b) (j+a)`, i.e. the block matrix
`[[H00, H10], [H01, H11]]` with `Hab = ι_aᴴ H ι_b`. -/
def pptMoment {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℂ :=
  of fun s t =>
    H ⟨s.2.1 + t.1.1, by have := s.2.isLt; have := t.1.isLt; omega⟩
      ⟨t.2.1 + s.1.1, by have := t.2.isLt; have := s.1.isLt; omega⟩

/-- The diagonal of the counterexample. -/
def mSix : Fin 7 → ℂ := ![4, 2, 1, 1, 1, 1, 1]

/-- The counterexample moment matrix `diag(4, 2, 1, 1, 1, 1, 1)`. -/
def Hsix : Matrix (Fin 7) (Fin 7) ℂ := diagonal mSix

/-- Entries of the factor `A` with `M(Hsix) = Aᴴ A` (rows: the 2 x 2 blocks of `M(Hsix)`). -/
def aval : ℕ → ℕ → ℕ → ℂ
  | 0, 0, 0 => 2 | 0, 1, 1 => 1
  | 1, 0, 1 => 1 | 1, 1, 2 => 1
  | 2, 0, 1 => 1
  | 3, 0, 2 => 1 | 3, 1, 3 => 1
  | 4, 0, 3 => 1 | 4, 1, 4 => 1
  | 5, 0, 4 => 1 | 5, 1, 5 => 1
  | 6, 0, 5 => 1
  | 7, 1, 0 => 1
  | 8, 1, 0 => 1
  | _, _, _ => 0

/-- The factor `A`. -/
def Asix : Matrix (Fin 9) (Fin 2 × Fin 6) ℂ := of fun r s => aval r.1 s.1.1 s.2.1

theorem hsix_posSemidef : Hsix.PosSemidef := by
  rw [Hsix, posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> simp [mSix]

set_option maxHeartbeats 4000000 in
-- 144 fixed entries of a 12 x 12 matrix, each a sum of 9 products, are checked one by one.
theorem pptMoment_hsix : pptMoment Hsix = Asixᴴ * Asix := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases i <;> fin_cases b <;> fin_cases j <;>
    simp [pptMoment, Hsix, mSix, Asix, aval, Matrix.mul_apply, Fin.sum_univ_succ, diagonal,
      map_ofNat] <;>
    norm_num

theorem pptMoment_hsix_posSemidef : (pptMoment Hsix).PosSemidef := by
  rw [pptMoment_hsix]
  exact posSemidef_conjTranspose_mul_self Asix

end QubitPPTExtension

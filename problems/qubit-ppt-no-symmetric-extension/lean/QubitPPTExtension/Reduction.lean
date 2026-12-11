import Mathlib

/-!
# Qubit partial transpose and the reduction map

For an operator `M` on `ℂ² ⊗ ℂⁿ` (first factor the qubit `A`), the partial transpose on `A` is the
reduction map `M ↦ 1 ⊗ tr_A M - M` conjugated by `σ_y ⊗ 1`. Consequently a state on `ℂ² ⊗ ℂⁿ` has a
positive partial transpose iff `M ≤ 1 ⊗ tr_A M`. The dimension `n` is an arbitrary finite type.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace QubitPPTExtension

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The partial transpose on the first (qubit) factor. -/
def ptA (M : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) : Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
  of fun s t => M (t.1, s.2) (s.1, t.2)

/-- The partial trace over the first (qubit) factor. -/
def trA (M : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) : Matrix n n ℂ :=
  of fun i j => ∑ x, M (x, i) (x, j)

/-- The Pauli matrix `σ_y`. -/
def sy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- The reduction map on the qubit factor: `M ↦ 1 ⊗ tr_A M - M`. -/
def red (M : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) : Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ trA M - M

theorem sy_conjTranspose : syᴴ = sy := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [sy]

theorem sy_mul_sy : sy * sy = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [sy, Matrix.mul_apply, Fin.sum_univ_two]

/-- The qubit partial transpose is the reduction map up to the unitary `σ_y ⊗ 1`. -/
theorem ptA_eq (M : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    ptA M = (sy ⊗ₖ (1 : Matrix n n ℂ)) * red M * (sy ⊗ₖ (1 : Matrix n n ℂ)) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [ptA, red, trA, of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    kroneckerMap_apply, Matrix.sub_apply, Matrix.one_apply]
  fin_cases a <;> fin_cases b <;>
    simp [sy, Finset.sum_ite_eq, Finset.sum_ite_eq'] <;> ring_nf <;>
    simp [Complex.I_sq]

omit [Fintype n] in
theorem kron_sy_conjTranspose :
    (sy ⊗ₖ (1 : Matrix n n ℂ))ᴴ = sy ⊗ₖ (1 : Matrix n n ℂ) := by
  rw [conjTranspose_kronecker, sy_conjTranspose, conjTranspose_one]

theorem kron_sy_mul_self :
    (sy ⊗ₖ (1 : Matrix n n ℂ)) * (sy ⊗ₖ (1 : Matrix n n ℂ)) = 1 := by
  rw [← mul_kronecker_mul, sy_mul_sy, Matrix.one_mul, one_kronecker_one]

set_option linter.unusedFintypeInType false in
set_option linter.unusedDecidableInType false in
/-- Positive partial transpose on a qubit factor is the reduction criterion `M ≤ 1 ⊗ tr_A M`. -/
theorem ptA_posSemidef_iff (M : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    (ptA M).PosSemidef ↔ (red M).PosSemidef := by
  set U := sy ⊗ₖ (1 : Matrix n n ℂ)
  have hU : Uᴴ = U := kron_sy_conjTranspose
  have hUU : U * U = 1 := kron_sy_mul_self
  constructor
  · intro h
    have h2 := h.mul_mul_conjTranspose_same U
    rw [hU, ptA_eq] at h2
    have : U * (U * red M * U) * U = red M := by
      calc U * (U * red M * U) * U = (U * U) * red M * (U * U) := by simp only [Matrix.mul_assoc]
        _ = red M := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    rwa [this] at h2
  · intro h
    have h2 := h.mul_mul_conjTranspose_same U
    rw [hU, ← ptA_eq] at h2
    exact h2

end QubitPPTExtension

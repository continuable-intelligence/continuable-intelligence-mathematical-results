import QubitPPTExtension.Statement

/-!
# Checks of the definitions

* `statement_witness`: the side condition `6 ≤ n` is satisfiable.
* The refuted predicate is not empty: a product `α ⊗ β` of states has the symmetric extension
  `α ⊗ β ⊗ β` (`hasSymmetricExtension_kronecker`), and for every `n ≥ 1` there is a PPT state on
  `ℂ² ⊗ ℂⁿ` with a symmetric extension (`extendible_ppt_state`).
* Degenerate dimension: for `n = 1` every positive semidefinite operator has a symmetric extension
  (`hasSymmetricExtension_of_one`), so the statement fails at `n = 1`; the bound `6 ≤ n` is not
  decorative.
* The PPT condition does not depend on the transposed factor (`partialTransposeB_posSemidef_iff`).
-/

set_option autoImplicit false

namespace QubitPPTExtension

open Matrix
open scoped Kronecker ComplexOrder

/-- The side condition `6 ≤ n` has a model, `n = 6`. -/
theorem statement_witness : ∃ (n : ℕ) (_ : 6 ≤ n), True := ⟨6, le_rfl, trivial⟩

/-- The partial transpose on the qudit `B`. -/
def partialTransposeB {n : ℕ} (ρ : Op n) : Op n :=
  Matrix.of fun s t => ρ (s.1, t.2) (t.1, s.2)

theorem partialTransposeB_eq {n : ℕ} (ρ : Op n) :
    partialTransposeB ρ = (partialTransposeA ρ)ᵀ := by
  ext s t
  rfl

/-- Transposing `B` instead of `A` gives an equivalent PPT condition. -/
theorem partialTransposeB_posSemidef_iff {n : ℕ} (ρ : Op n) :
    (partialTransposeB ρ).PosSemidef ↔ (partialTransposeA ρ).PosSemidef := by
  rw [partialTransposeB_eq]
  refine ⟨fun h => ?_, fun h => h.transpose⟩
  simpa using h.transpose

/-- The partial transpose of a product is the product with the transposed first factor. -/
theorem partialTransposeA_kronecker {n : ℕ} (α : Matrix (Fin 2) (Fin 2) ℂ)
    (β : Matrix (Fin n) (Fin n) ℂ) : partialTransposeA (α ⊗ₖ β) = αᵀ ⊗ₖ β := by
  ext s t
  simp [partialTransposeA, kroneckerMap_apply]

/-- A product of positive semidefinite matrices of trace one is a PPT state. -/
theorem isState_ppt_kronecker {n : ℕ} {α : Matrix (Fin 2) (Fin 2) ℂ}
    {β : Matrix (Fin n) (Fin n) ℂ} (hα : α.PosSemidef) (hβ : β.PosSemidef)
    (tα : α.trace = 1) (tβ : β.trace = 1) :
    IsState (α ⊗ₖ β) ∧ (partialTransposeA (α ⊗ₖ β)).PosSemidef := by
  refine ⟨⟨hα.kronecker hβ, ?_⟩, ?_⟩
  · rw [trace_kronecker, tα, tβ, one_mul]
  · rw [partialTransposeA_kronecker]
    exact hα.transpose.kronecker hβ

/-- A product `α ⊗ β` with `β` of trace one has the symmetric extension `α ⊗ β ⊗ β`. -/
theorem hasSymmetricExtension_kronecker {n : ℕ} {α : Matrix (Fin 2) (Fin 2) ℂ}
    {β : Matrix (Fin n) (Fin n) ℂ} (hα : α.PosSemidef) (hβ : β.PosSemidef)
    (tβ : β.trace = 1) : HasSymmetricExtension (α ⊗ₖ β) := by
  refine ⟨(α ⊗ₖ β) ⊗ₖ β, (hα.kronecker hβ).kronecker hβ, ?_, ?_⟩
  · ext x y
    simp only [swapBB', of_apply, kroneckerMap_apply]
    ring
  · ext s t
    have h : ∑ l, β l l = 1 := tβ
    simp only [traceB', of_apply, kroneckerMap_apply, ← Finset.mul_sum, h, mul_one]

/-- The basis state `|0⟩⟨0|` on `ℂᵐ`, `m ≥ 1`. -/
def basisState (m : ℕ) (h : 1 ≤ m) : Matrix (Fin m) (Fin m) ℂ :=
  diagonal fun i => if i = ⟨0, h⟩ then 1 else 0

theorem basisState_posSemidef (m : ℕ) (h : 1 ≤ m) : (basisState m h).PosSemidef := by
  rw [basisState, posSemidef_diagonal_iff]
  intro i
  split_ifs <;> simp

theorem basisState_trace (m : ℕ) (h : 1 ≤ m) : (basisState m h).trace = 1 := by
  simp [basisState, trace_diagonal]

/-- For every `n ≥ 1` there is a PPT state on `ℂ² ⊗ ℂⁿ` with a symmetric extension on `ℂⁿ`
(the product basis state `|0⟩⟨0| ⊗ |0⟩⟨0|`). -/
theorem extendible_ppt_state (n : ℕ) (hn : 1 ≤ n) :
    ∃ ρ : Op n, IsState ρ ∧ (partialTransposeA ρ).PosSemidef ∧ HasSymmetricExtension ρ := by
  have h2 : 1 ≤ 2 := by norm_num
  obtain ⟨hs, hp⟩ := isState_ppt_kronecker (basisState_posSemidef 2 h2)
    (basisState_posSemidef n hn) (basisState_trace 2 h2) (basisState_trace n hn)
  exact ⟨_, hs, hp, hasSymmetricExtension_kronecker (basisState_posSemidef 2 h2)
    (basisState_posSemidef n hn) (basisState_trace n hn)⟩

/-- For `n = 1` every positive semidefinite operator on `ℂ² ⊗ ℂ¹` has a symmetric extension:
`B'` is one-dimensional and `σ = ρ ⊗ 1` works. -/
theorem hasSymmetricExtension_of_one (ρ : Op 1) (hρ : ρ.PosSemidef) :
    HasSymmetricExtension ρ := by
  refine ⟨ρ.submatrix Prod.fst Prod.fst, hρ.submatrix _, ?_, ?_⟩
  · ext x y
    simp only [swapBB', of_apply, submatrix_apply]
    rw [Subsingleton.elim x.2 x.1.2, Subsingleton.elim y.2 y.1.2]
  · ext s t
    simp [traceB']

end QubitPPTExtension

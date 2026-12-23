import RotaBinary.SparsePatterns
import RotaBinary.MixedTransport

/-!
# The sparse-edge case: the frame in pivot coordinates

* `edgeSparse_mulVec`: sparse edges are kept by an invertible change of coordinates.
* **`esHyp_flatCoord`** (the transport): on a frame of three bases with sparse edges, a vector
  `A 1 (β 0)` of row 1 on the pivot edge `span (A 0 (α 0), A 0 (α 1))` of row 0 makes the frame,
  read in the coordinates of row 0 ordered by `α` (`flatCoord`), satisfy every hypothesis of the
  sparse-edge Y-lemma (`ESHyp`): both rows bases, the occupant in `P = span (e 0, e 1)`, the
  other seven vectors off `P` (a second labelled vector on the pivot edge is refused by sparse
  edges), and sparse edges of the frame `![coordRow, B, C]`. No shared-plane hypothesis is used.
* `flatCoord_mul`: reordering row 0 by `τ` permutes the coordinates by `τ`.

## decide sites

Inequalities of fixed indices of Fin 3 and Fin 4 only.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- Sparse edges are kept by an invertible change of coordinates. -/
theorem edgeSparse_mulVec (A : Fin 3 → Fin 4 → Fin 4 → ZMod 2)
    {M N : Matrix (Fin 4) (Fin 4) (ZMod 2)} (hMN : M * N = 1) (h : EdgeSparse A) :
    EdgeSparse (fun i k => N *ᵥ A i k) := by
  intro i k l hkl j m j' m' hji hj'i hor hmem
  exact h i k l hkl j m j' m' hji hj'i hor
    ⟨mem_span_of_mulVec hMN hmem.1, mem_span_of_mulVec hMN hmem.2⟩

/-- **The transport of a sparse-edge frame into pivot coordinates.** -/
theorem esHyp_flatCoord (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (hE : EdgeSparse A) (α β : Equiv.Perm (Fin 4))
    (hocc : A 1 (β 0) ∈ Submodule.span (ZMod 2) {A 0 (α 0), A 0 (α 1)}) :
    ESHyp (fun k => flatCoord A α 1 (β k)) (flatCoord A α 2) := by
  set M := colMat fun k => A 0 (α k) with hMdef
  have hM : M.det ≠ 0 := det_colMat_ne_zero ((hA 0).comp α α.injective)
  have hNM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hM)
  have hMN : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hM)
  have hMa : ∀ k, M *ᵥ Pi.single k 1 = A 0 (α k) := fun k => colMat_mulVec_single _ k
  have hNa : ∀ k, M⁻¹ *ᵥ A 0 (α k) = Pi.single k 1 := by
    intro k
    rw [← hMa k, mulVec_mulVec, hNM, one_mulVec]
  have hα01 : α 0 ≠ α 1 := α.injective.ne (by decide)
  have hB0 := coord23_of_mem (a := fun k => A 0 (α k)) hNa hocc
  refine ⟨li_mulVec hMN ((hA 1).comp β β.injective), li_mulVec hMN (hA 2), hB0.1, hB0.2, ?_, ?_,
    ?_⟩
  · rintro k ⟨e2, e3⟩
    have hne : β 0 ≠ β k.succ := β.injective.ne (Fin.succ_ne_zero k).symm
    exact hE 0 (α 0) (α 1) hα01 1 (β 0) 1 (β k.succ) (by decide) (by decide) (Or.inr hne)
      ⟨hocc, mem_span01_of (a := fun k => A 0 (α k)) hMN hMa e2 e3⟩
  · rintro k ⟨e2, e3⟩
    exact hE 0 (α 0) (α 1) hα01 1 (β 0) 2 k (by decide) (by decide) (Or.inl (by decide))
      ⟨hocc, mem_span01_of (a := fun k => A 0 (α k)) hMN hMa e2 e3⟩
  · have e : (![coordRow, fun k => flatCoord A α 1 (β k), flatCoord A α 2] :
        Fin 3 → Fin 4 → Fin 4 → ZMod 2) =
        fun i k => (fun i k => M⁻¹ *ᵥ A i k) i
          ((![α, β, Equiv.refl (Fin 4)] : Fin 3 → Equiv.Perm (Fin 4)) i k) := by
      funext i k
      fin_cases i
      · change coordRow k = M⁻¹ *ᵥ A 0 (α k)
        rw [hNa k]
        rfl
      · rfl
      · rfl
    have h := edgeSparse_comp (fun i k => M⁻¹ *ᵥ A i k)
      (![α, β, Equiv.refl (Fin 4)] : Fin 3 → Equiv.Perm (Fin 4)) (edgeSparse_mulVec A hMN hE)
    rw [← e] at h
    exact h

/-- Reordering row 0 by `τ` permutes the coordinates by `τ`. -/
theorem flatCoord_mul (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (α τ : Equiv.Perm (Fin 4)) (i : Fin 3)
    (k : Fin 4) : flatCoord A (α * τ) i k = fun r => flatCoord A α i k (τ r) := by
  set M := colMat fun k => A 0 (α k) with hMdef
  set M' := colMat fun k => A 0 ((α * τ) k) with hM'def
  have hM : M.det ≠ 0 := det_colMat_ne_zero ((hA 0).comp α α.injective)
  have hM' : M'.det ≠ 0 := det_colMat_ne_zero ((hA 0).comp (α * τ) (α * τ).injective)
  have hMN : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hM)
  have hNM' : M'⁻¹ * M' = 1 := Matrix.nonsing_inv_mul M' (isUnit_iff_ne_zero.2 hM')
  have hc : M' *ᵥ (fun r => (M⁻¹ *ᵥ A i k) (τ r)) = A i k := by
    have h := colMat_mulVec_comp (fun k => A 0 (α k)) τ (M⁻¹ *ᵥ A i k)
    rw [← hMdef, mulVec_mulVec, hMN, one_mulVec] at h
    exact h
  have key : ∀ v, M'⁻¹ *ᵥ (M' *ᵥ v) = v := fun v => by rw [mulVec_mulVec, hNM', one_mulVec]
  change M'⁻¹ *ᵥ A i k = _
  calc M'⁻¹ *ᵥ A i k = M'⁻¹ *ᵥ (M' *ᵥ (fun r => (M⁻¹ *ᵥ A i k) (τ r))) := by rw [hc]
    _ = _ := key _

end RotaBinary

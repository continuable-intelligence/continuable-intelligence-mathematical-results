import RotaBinary.BidiagonalChain
import RotaBinary.GradedArrangement
import RotaBinary.BlockTriangularArrangement
import RotaBinary.BlockSumArrangement

/-!
# The remainder of `R2' 5` after the chain law

A frame of `n` bases of `𝔽₂^(n+1)` has a **cyclic chain of codimension two** at the row `i0`
when, for one invertible `Φ` with rows `φ c` and orders `σ0`, every column of the rows other than
`i0` is independent and lies in the kernels of `φ c` and `φ (c + 1)` (`CodimTwoChain`). This is
the hypothesis of the chain law, so every basis in row `i0` is then placed
(`exists_columnNormal_of_codimTwoChain`), and a change of coordinates is absorbed by `Φ`
(`codimTwoChain_of_mulVec`).

At order six the frames outside the remainder `RemainderSix` (a common three-space, a flag
`2 < 4 < 6`, three rows equal to one basis) are covered by the placement theorem
(`exists_columnNormal_of_not_remainderSix`). Removing the frames with a chain at some row leaves
`ChainRemainderSix`, and `R2' 5` is exactly the placement of its members
(`r2'_five_iff_chainRemainderSix`). The fixed member `complementTransvectionFrame` of the remainder
has a chain at its complement row, so it lies outside `ChainRemainderSix`.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- **Cyclic chain of codimension two** at the row `i0`: the other rows are placed by `σ0` with
every column independent and inside the kernels of the rows `c` and `c + 1` of one invertible
`Φ`. -/
def CodimTwoChain {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (i0 : Fin n) :
    Prop :=
  ∃ (Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) (σ0 : Fin n → Equiv.Perm (Fin (n + 1))),
    Φ.det ≠ 0 ∧
    (∀ c i, i ≠ i0 → (Φ *ᵥ A i (σ0 i c)) c = 0 ∧ (Φ *ᵥ A i (σ0 i c)) (c + 1) = 0) ∧
    ∀ c, LinearIndependent (ZMod 2) fun i : {i // i ≠ i0} => A i.1 (σ0 i.1 c)

/-- **Chain law in predicate form**: a chain at `i0` and any basis in row `i0` give a placement
with independent column normals. -/
theorem exists_columnNormal_of_codimTwoChain {n : ℕ}
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (i0 : Fin n) (h : CodimTwoChain A i0)
    (hA0 : LinearIndependent (ZMod 2) (A i0)) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  obtain ⟨Φ, σ0, hΦ, hker, hind⟩ := h
  exact exists_columnNormal_of_chain A i0 σ0 Φ hΦ hker hind hA0

/-- A chain of the frame in the coordinates `P` is a chain of the frame, with `Φ * P`. -/
theorem codimTwoChain_of_mulVec {n : ℕ}
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (i0 : Fin n)
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) (hP : P.det ≠ 0)
    (h : CodimTwoChain (fun i k => P *ᵥ A i k) i0) : CodimTwoChain A i0 := by
  obtain ⟨Φ, σ0, hΦ, hker, hind⟩ := h
  refine ⟨Φ * P, σ0, ?_, fun c i hi => ?_, fun c => ?_⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero hΦ hP
  · rw [← Matrix.mulVec_mulVec]
    exact hker c i hi
  · have e : (⇑(Matrix.mulVecLin P) ∘ fun i : {i // i ≠ i0} => A i.1 (σ0 i.1 c)) =
        fun i : {i // i ≠ i0} => P *ᵥ A i.1 (σ0 i.1 c) :=
      funext fun i => by rw [Function.comp_apply, Matrix.mulVecLin_apply]
    exact LinearIndependent.of_comp (Matrix.mulVecLin P) (by rw [e]; exact hind c)

/-- **The remainder of `R2' 5`**: independent rows, no common three-space after a
change of coordinates, no flag `2 < 4 < 6` for any grading, no three rows equal to one basis. -/
def RemainderSix (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2) : Prop :=
  (∀ i, LinearIndependent (ZMod 2) (A i)) ∧
    (∀ P : Matrix (Fin 6) (Fin 6) (ZMod 2), P.det ≠ 0 → ∀ π : Fin 5 → Equiv.Perm (Fin 6),
      ¬ ∀ i (t s : Fin 3), (P *ᵥ A i (π i (Fin.castAdd 3 t))) (Fin.natAdd 3 s) = 0) ∧
    (∀ (e : Fin 6 ≃ Fin 3 × Fin 2) (P : Matrix (Fin 6) (Fin 6) (ZMod 2)), P.det ≠ 0 →
      ∀ π : Fin 5 → Equiv.Perm (Fin 6), ¬ ∀ i (j : Fin 3) (t : Fin 2) x, j < (e x).1 →
        (P *ᵥ A i (π i (e.symm (j, t)))) x = 0) ∧
    (∀ (e : Fin 2 → Fin 5) (b : Fin 6 → Fin 6 → ZMod 2) (π : Fin 5 → Equiv.Perm (Fin 6)),
      ¬ ∀ i, (∀ j, e j ≠ i) → ∀ t, A i (π i t) = b t)

/-- **The remainder after the chain law**: members of the remainder with no chain at any row. -/
def ChainRemainderSix (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2) : Prop :=
  RemainderSix A ∧ ∀ i0, ¬ CodimTwoChain A i0

/-- **Outside the remainder every frame is placed**: by the block law with `R2' 2`, by the graded
law with `R2' 1`, or by the law of two free rows at `n = 5`. -/
theorem exists_columnNormal_of_not_remainderSix (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (h : ¬ RemainderSix A) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  classical
  by_contra hno
  refine h ⟨hA, fun P hP π hW => hno ?_, fun e P hP π hW => hno ?_, fun e b π hb => hno ?_⟩
  · exact exists_columnNormal_of_blockTriangular_mulVec (a := 2) r2'_two A hA P hP π hW
  · exact exists_columnNormal_of_graded_mulVec (n := 5) (q := 2) (m := 1) r2'_one e
      ((finSumFinEquiv (m := 1) (n := 4)).symm.trans
        (Equiv.sumCongr (Equiv.refl (Fin 1)) (finProdFinEquiv (m := 2) (n := 2)).symm))
      A hA P hP π hW
  · set i0 : Fin 5 := e 0 with hi0
    set i1 : Fin 5 := if e 1 = e 0 then e 0 + 1 else e 1 with hi1
    have h10 : i1 ≠ i0 := by
      rw [hi1, hi0]
      split_ifs with he
      · intro h'
        have h1 : (1 : Fin 5) = 0 := add_left_cancel (h'.trans (add_zero (e 0)).symm)
        exact one_ne_zero h1
      · exact he
    have hout : ∀ i, i ≠ i0 → i ≠ i1 → ∀ j, e j ≠ i := by
      intro i h0 h1
      refine Fin.forall_fin_two.2 ⟨fun hj => h0 (by rw [hi0, hj]), fun hj => ?_⟩
      by_cases he : e 1 = e 0
      · exact h0 (by rw [hi0, ← he, hj])
      · exact h1 (by rw [hi1, if_neg he, hj])
    obtain ⟨r, hr⟩ : ((Finset.univ.erase i0).erase i1).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := Finset.pred_card_le_card_erase (s := Finset.univ.erase i0) (a := i1)
      have h2 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin 5))) (a := i0)
      rw [Finset.card_univ, Fintype.card_fin] at h2
      omega
    have hr1 := (Finset.mem_erase.1 hr).1
    have hr0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1
    have hbr : A r ∘ π r = b := funext (hb r (hout r hr0 hr1))
    have hbli : LinearIndependent (ZMod 2) b := by
      rw [← hbr]
      exact (hA r).comp (π r) (π r).injective
    exact exists_columnNormal_of_rows_eq_but_two (n := 5) (by norm_num) (by norm_num) A i0 i1
      h10 b hbli π (fun i h0 h1 k => hb i (hout i h0 h1) k) (hA i0) (hA i1)

/-- **`R2' 5` is the placement of the remainder after the chain law.** -/
theorem r2'_five_iff_chainRemainderSix :
    R2' 5 ↔ ∀ A : Fin 5 → Fin 6 → Fin 6 → ZMod 2, ChainRemainderSix A →
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  constructor
  · intro h A hA
    exact h A hA.1.1
  · intro h A hA
    by_cases hR : RemainderSix A
    · by_cases hc : ∃ i0, CodimTwoChain A i0
      · obtain ⟨i0, hi0⟩ := hc
        exact exists_columnNormal_of_codimTwoChain A i0 hi0 (hA i0)
      · exact h A ⟨hR, fun i0 hi0 => hc ⟨i0, hi0⟩⟩
    · exact exists_columnNormal_of_not_remainderSix A hA hR

/-- **The chain predicate is not empty**: the fixed member of the remainder has a chain at its
complement row, with `Φ = 1`. -/
theorem codimTwoChain_complementTransvectionFrame :
    CodimTwoChain complementTransvectionFrame 1 :=
  ⟨1, complementTransvectionPlacement, by rw [Matrix.det_one]; exact one_ne_zero,
    complementTransvectionFrame_chain.1, complementTransvectionFrame_chain.2⟩

theorem remainderSix_complementTransvectionFrame : RemainderSix complementTransvectionFrame :=
  complementTransvectionFrame_mem_remainder

/-- The fixed member of the remainder lies outside the remainder after the chain law. -/
theorem not_chainRemainderSix_complementTransvectionFrame :
    ¬ ChainRemainderSix complementTransvectionFrame :=
  fun h => h.2 1 codimTwoChain_complementTransvectionFrame

end RotaBinary

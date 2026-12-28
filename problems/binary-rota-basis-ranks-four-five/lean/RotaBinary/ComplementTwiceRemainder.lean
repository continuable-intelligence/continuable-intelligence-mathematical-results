import RotaBinary.DoubleZeroGraph

/-!
# Frames with two complement rows lie outside the remainder after the chain law

The frame `twoWindowFrame complementBasis complementBasis W` has the rows `e, e, J - I, J - I, W`.
It is the frame `doubleComplementFrame W` (`twoWindowFrame_complementBasis_complementBasis`),
which has a chain of codimension two at row `4` for every `W`. So it is placed for every basis
`W` (`exists_columnNormal_twoWindowFrame_complementBasis`) and lies outside the remainder after
the chain law (`not_chainRemainderSix_twoWindowFrame_complementBasis`).

The same holds when the second complement row stands in row `3` or in row `4`, its vectors in
any order (`not_chainRemainderSix_twoWindowFrame_complement_left`,
`not_chainRemainderSix_twoWindowFrame_complement_right`). Hence `R2' 5` is the
placement of the remainder after the chain law with these frames removed
(`r2'_five_iff_chainRemainderSix_off_complementTwice`).

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- The frame `(e, e, J - I, J - I, W)` is the frame with two coordinate rows and two complement
rows. -/
theorem twoWindowFrame_complementBasis_complementBasis (W : Fin 6 → Fin 6 → ZMod 2) :
    twoWindowFrame complementBasis complementBasis W = doubleComplementFrame W := by
  funext i t s
  fin_cases i <;> simp [twoWindowFrame, doubleComplementFrame, complementBasis, Pi.single_apply]

/-- **The frame `(e, e, J - I, J - I, W)` is placed for every basis `W`.** -/
theorem exists_columnNormal_twoWindowFrame_complementBasis (W : Fin 6 → Fin 6 → ZMod 2)
    (hW : LinearIndependent (ZMod 2) W) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2)
        (columnNormal (twoWindowFrame complementBasis complementBasis W) σ) := by
  rw [twoWindowFrame_complementBasis_complementBasis]
  exact exists_columnNormal_doubleComplementFrame W hW

/-- **No frame `(e, e, J - I, J - I, W)` lies in the remainder after the chain law.** -/
theorem not_chainRemainderSix_twoWindowFrame_complementBasis (W : Fin 6 → Fin 6 → ZMod 2) :
    ¬ ChainRemainderSix (twoWindowFrame complementBasis complementBasis W) := by
  rw [twoWindowFrame_complementBasis_complementBasis]
  exact not_chainRemainderSix_doubleComplementFrame W

/-- The rows `e, e, J - I` and the complement basis in any order in row `3` form a chain at
row `4`, so the frame lies outside the remainder after the chain law for every row `4`. -/
theorem not_chainRemainderSix_twoWindowFrame_complement_left (ρ : Equiv.Perm (Fin 6))
    (W : Fin 6 → Fin 6 → ZMod 2) :
    ¬ ChainRemainderSix (twoWindowFrame complementBasis (fun k => complementBasis (ρ k)) W) := by
  refine not_chainRemainderSix_of_doubleComplement_rows _ (Equiv.refl _) 1
    (by rw [Matrix.det_one]; exact one_ne_zero) (fun i => if i = 3 then ρ.symm else 1) ?_
  intro i hi k
  rw [Matrix.one_mulVec]
  funext s
  fin_cases i <;>
    simp_all [twoWindowFrame, doubleComplementFrame, complementBasis, Pi.single_apply]

/-- The rows `e, e, J - I` and the complement basis in any order in row `4` form a chain at
row `3`, so the frame lies outside the remainder after the chain law for every row `3`. -/
theorem not_chainRemainderSix_twoWindowFrame_complement_right (ρ : Equiv.Perm (Fin 6))
    (V : Fin 6 → Fin 6 → ZMod 2) :
    ¬ ChainRemainderSix (twoWindowFrame complementBasis V (fun k => complementBasis (ρ k))) := by
  refine not_chainRemainderSix_of_doubleComplement_rows _ (Equiv.swap 3 4) 1
    (by rw [Matrix.det_one]; exact one_ne_zero) (fun i => if i = 3 then ρ.symm else 1) ?_
  intro i hi k
  rw [Matrix.one_mulVec]
  funext s
  fin_cases i <;>
    simp_all [twoWindowFrame, doubleComplementFrame, complementBasis, Pi.single_apply,
      Equiv.swap_apply_def]

/-- **`R2' 5` without the frames with two complement rows.** Placing the members of
the remainder after the chain law that are not of the form `(e, e, J - I, J - I ∘ ρ, W)` or
`(e, e, J - I, V, J - I ∘ ρ)` is `R2' 5` itself. -/
theorem r2'_five_iff_chainRemainderSix_off_complementTwice :
    R2' 5 ↔ ∀ A : Fin 5 → Fin 6 → Fin 6 → ZMod 2, ChainRemainderSix A →
      (∀ (ρ : Equiv.Perm (Fin 6)) (W : Fin 6 → Fin 6 → ZMod 2),
        A ≠ twoWindowFrame complementBasis (fun k => complementBasis (ρ k)) W ∧
          A ≠ twoWindowFrame complementBasis W (fun k => complementBasis (ρ k))) →
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  rw [r2'_five_iff_chainRemainderSix]
  constructor
  · intro h A hA _
    exact h A hA
  · intro h A hA
    refine h A hA fun ρ W => ⟨fun e => ?_, fun e => ?_⟩
    · exact not_chainRemainderSix_twoWindowFrame_complement_left ρ W (e ▸ hA)
    · exact not_chainRemainderSix_twoWindowFrame_complement_right ρ W (e ▸ hA)

end RotaBinary

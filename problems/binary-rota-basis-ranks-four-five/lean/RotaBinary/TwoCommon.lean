import RotaBinary.ClassShadow

/-!
# A negative case: a frame with two common vectors where every admissible choice has
# zero mixed pairing

  Every admissible half choice has zero mixed pairing
(`twoCommon_mu_zero`). Hence a law that closes the sparse-edge Y-lemma through the mixed pairing
must use the uniqueness of a common vector (`es_common_unique`), i.e. `EdgeSparse` beyond the bases
and the class conditions. The conclusion `ESGood` itself still holds at the frame
(`twoCommon_esGood`): the frame bounds the mixed-pairing laws, it is not a counterexample to the
sparse-edge Y-lemma.

## decide sites

All on the one fixed frame (constant size): the bases (coefficients over `ZMod 2`), the class
conditions, the two common vectors, and `twoCommon_mu_zero`,
`twoCommon_esGood` over the orderings of `Fin 4`.
-/

set_option autoImplicit false

namespace RotaBinary

/-- Row 1 of the frame: `B 0 = e 1`, then `(1,0,1,0)`, `(1,0,0,1)`, `(1,0,1,1)`. -/
def twoCommonB : Fin 4 → Fin 4 → ZMod 2 :=
  ![![0, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1], ![1, 0, 1, 1]]

/-- Row 2 of the frame: `(1,0,1,0)`, `(1,1,1,0)`, `(0,0,0,1)`, `(1,0,0,1)`. -/
def twoCommonC : Fin 4 → Fin 4 → ZMod 2 :=
  ![![1, 0, 1, 0], ![1, 1, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 1]]

/-- The frame satisfies every hypothesis of the sparse-edge Y-lemma except `EdgeSparse`. -/
theorem twoCommon_hyp :
    LinearIndependent (ZMod 2) twoCommonB ∧ LinearIndependent (ZMod 2) twoCommonC ∧
      twoCommonB 0 2 = 0 ∧ twoCommonB 0 3 = 0 ∧
      (∀ k : Fin 3, ¬ (twoCommonB k.succ 2 = 0 ∧ twoCommonB k.succ 3 = 0)) ∧
      (∀ k, ¬ (twoCommonC k 2 = 0 ∧ twoCommonC k 3 = 0)) := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩ <;>
  · rw [Fintype.linearIndependent_iff]
    decide

/-- Two common vectors of rows 1 and 2. -/
theorem twoCommon_common : twoCommonB 1 = twoCommonC 0 ∧ twoCommonB 2 = twoCommonC 3 := by
  decide

/-- The frame is not edge-sparse: the edge `span (B 1, B 2)` holds `C 0` and `C 3`. -/
theorem twoCommon_not_sparse : ¬ EdgeSparse ![coordRow, twoCommonB, twoCommonC] := by
  intro hE
  refine hE 1 1 2 (by decide) 2 0 2 3 (by decide) (by decide) (Or.inr (by decide)) ⟨?_, ?_⟩
  · change twoCommonC 0 ∈ Submodule.span (ZMod 2) {twoCommonB 1, twoCommonB 2}
    rw [← twoCommon_common.1]
    exact Submodule.subset_span (Set.mem_insert _ _)
  · change twoCommonC 3 ∈ Submodule.span (ZMod 2) {twoCommonB 1, twoCommonB 2}
    rw [← twoCommon_common.2]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

/-- **Case N1.** Every admissible half choice of the frame has zero mixed pairing. -/
theorem twoCommon_mu_zero : ∀ β γ : Equiv.Perm (Fin 4), β 0 = 0 →
    cls (twoCommonC (γ 1)) = cls (twoCommonB (β 1)) → twoCommonB (β 1) ≠ twoCommonC (γ 1) →
    twoCommonC (γ 0) 3 * twoCommonB (β 1) 2 + twoCommonC (γ 0) 2 * twoCommonB (β 1) 3 ≠ 0 →
    mixedPairing (twoCommonB (β 2)) (twoCommonB (β 3)) (twoCommonC (γ 2)) (twoCommonC (γ 3)) =
      0 := by
  unfold mixedPairing minor2 cls
  decide

/-- The conclusion of the sparse-edge Y-lemma still holds at the frame: the zero mixed pairing of
every admissible choice does not make each ordering of columns 2, 3 vanish (`flatY_swap_sum` only
gives their sum). So this frame bounds laws through the mixed pairing, not the sparse-edge Y-lemma
itself. -/
theorem twoCommon_esGood : ESGood twoCommonB twoCommonC := by
  unfold ESGood flatY minor2 cls
  decide

end RotaBinary

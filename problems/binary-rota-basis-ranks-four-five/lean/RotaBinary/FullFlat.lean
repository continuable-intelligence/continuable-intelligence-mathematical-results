import RotaBinary.FullPXQAsm
import RotaBinary.RungTwoPrime

/-!
# The rank-five step reduced to frames without a full flat

A two-way split of the frames. A *full flat* of a frame of four bases
of `𝔽₂⁵` is a subspace `P` of finrank three holding at least three vectors of three rows and at
least two vectors of the fourth: on such a frame `fullPXq_full` (the full-flat law with a short row,
which contains the full-flat law) gives a placement with independent column normals. Every other
frame, in particular the strata (some flat with two rows of occupancy at least two, no full flat)
and the strata of `SinglyOccupiedStatement` (occupancy at most one), is a frame without a full flat;
`NoFullFlatStatement` is the one open formula of the step.

* `HasFullFlat A`: the frame `A` has a full flat.
* `NoFullFlatStatement`: every frame of four bases of `𝔽₂⁵` without a full flat has
  a placement with independent column normals.
* **`r2'_four_of_noFullFlat`**: `NoFullFlatStatement → R2' 4` (classical split; full flat by
  `fullPXq_full`).
* **`vectorStatementAt_five_of_noFullFlat`**: `NoFullFlatStatement → VectorStatementAt 5`.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Module

open Classical in
/-- A full flat: a subspace of finrank three holding at least three vectors of every row other than
`s` and at least two vectors of the row `s`. -/
def HasFullFlat (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2) : Prop :=
  ∃ (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (s : Fin 4), finrank (ZMod 2) P = 3 ∧
    (∀ r, r ≠ s → 3 ≤ (Finset.univ.filter fun k => A r k ∈ P).card) ∧
      2 ≤ (Finset.univ.filter fun k => A s k ∈ P).card

/-- `NoFullFlatStatement`: frames of four bases of `𝔽₂⁵` without a full flat have a placement with
independent column normals. -/
def NoFullFlatStatement : Prop :=
  ∀ A : Fin 4 → Fin 5 → Fin 5 → ZMod 2, (∀ i, LinearIndependent (ZMod 2) (A i)) →
    ¬ HasFullFlat A →
      ∃ σ : Fin 4 → Equiv.Perm (Fin 5), LinearIndependent (ZMod 2) (columnNormal A σ)

/-- **The rank-five step from `NoFullFlatStatement`.** -/
theorem r2'_four_of_noFullFlat (h : NoFullFlatStatement) : R2' 4 := by
  intro A hA
  by_cases hF : HasFullFlat A
  · obtain ⟨P, s, hdim, hfull, hshort⟩ := hF
    exact fullPXq_full A P s hA hdim hfull hshort
  · exact h A hA hF

/-- **Rota's basis conjecture for `𝔽₂⁵` from `NoFullFlatStatement`.** -/
theorem vectorStatementAt_five_of_noFullFlat (h : NoFullFlatStatement) : VectorStatementAt 5 :=
  vectorStatementAt_of_r2' (r2'_four_of_noFullFlat h)

end RotaBinary

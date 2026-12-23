import RotaBinary.FullFlat
import RotaBinary.LightRestLaw

/-!
# The rank-five step from the two cases `DoublyOccupiedStatement` and `SinglyOccupiedStatement`

A three-way split of the frames of four bases of `𝔽₂⁵`: a full flat (`fullPXq_full`, inside
`r2'_four_of_noFullFlat`); no full flat and some flat `F_ab (A i0)` holding at least two vectors
of each of two other rows (case `DoublyOccupiedStatement`); no flat with two other rows of
occupancy at least two (case `SinglyOccupiedStatement`, in the coordinate form; the frame is
admissible occupied by `exists_admissible_flat`, and the coordinate criterion
`linearIndependent_columnNormal_iff_coord` turns its conclusion into independent normals).

* `flatOccupancy A i0 j a b`: the number of vectors of the row `j` in the flat `F_ab (A i0)`.
* `DoublyOccupiedStatement` and `SinglyOccupiedStatement`: the two cases.
* **`noFullFlatStatement_of_occupancy`**:
  `DoublyOccupiedStatement → SinglyOccupiedStatement → NoFullFlatStatement`.
* **`vectorStatementAt_five_of_occupancy`**:
  `DoublyOccupiedStatement → SinglyOccupiedStatement → VectorStatementAt 5`.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

open Classical in
/-- The occupancy `z_j (F_ab (A i0))`: vectors of the row `j` in the flat `F_ab` of the row `i0`. -/
noncomputable def flatOccupancy (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2) (i0 j : Fin 4)
    (a b : Fin 5) : ℕ :=
  (Finset.univ.filter fun k =>
    A j k ∈ Submodule.span (ZMod 2) (A i0 '' {c | c ≠ a ∧ c ≠ b})).card

/-- The case `DoublyOccupiedStatement`: frames without a full flat and with a flat holding at
least two vectors of each of two other rows. -/
def DoublyOccupiedStatement : Prop :=
  ∀ A : Fin 4 → Fin 5 → Fin 5 → ZMod 2, (∀ i, LinearIndependent (ZMod 2) (A i)) →
    ¬ HasFullFlat A →
      (∃ i0 : Fin 4, ∃ a b : Fin 5, a ≠ b ∧ ∃ j j', j ≠ i0 ∧ j' ≠ i0 ∧ j ≠ j' ∧
        2 ≤ flatOccupancy A i0 j a b ∧ 2 ≤ flatOccupancy A i0 j' a b) →
      ∃ σ : Fin 4 → Equiv.Perm (Fin 5), LinearIndependent (ZMod 2) (columnNormal A σ)

/-- The case `SinglyOccupiedStatement`: admissible occupied frames whose flats hold at least two
vectors of at most one other row, in the coordinate form. -/
def SinglyOccupiedStatement : Prop :=
  ∀ A : Fin 4 → Fin 5 → Fin 5 → ZMod 2, (∀ i, LinearIndependent (ZMod 2) (A i)) →
    AdmissibleOccupied A →
      (∀ i0 (a b : Fin 5), a ≠ b → ∀ j j', j ≠ i0 → j' ≠ i0 → j ≠ j' →
        flatOccupancy A i0 j a b ≤ 1 ∨ flatOccupancy A i0 j' a b ≤ 1) →
      ∃ g : Matrix (Fin 5) (Fin 5) (ZMod 2), g.det ≠ 0 ∧
        ∃ σ : Fin 4 → Equiv.Perm (Fin 5), (∀ i c, (g *ᵥ A i (σ i c)) c = 0) ∧
          ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c)

/-- **`DoublyOccupiedStatement` and `SinglyOccupiedStatement` give `NoFullFlatStatement`.** -/
theorem noFullFlatStatement_of_occupancy (hM : DoublyOccupiedStatement)
    (hS : SinglyOccupiedStatement) : NoFullFlatStatement := by
  intro A hA hF
  by_cases hmid : ∃ i0 : Fin 4, ∃ a b : Fin 5, a ≠ b ∧ ∃ j j', j ≠ i0 ∧ j' ≠ i0 ∧ j ≠ j' ∧
      2 ≤ flatOccupancy A i0 j a b ∧ 2 ≤ flatOccupancy A i0 j' a b
  · exact hM A hA hF hmid
  · have hz : ∀ i0 (a b : Fin 5), a ≠ b → ∀ j j', j ≠ i0 → j' ≠ i0 → j ≠ j' →
        flatOccupancy A i0 j a b ≤ 1 ∨ flatOccupancy A i0 j' a b ≤ 1 := by
      intro i0 a b hab j j' hj hj' hjj'
      by_cases h2 : 2 ≤ flatOccupancy A i0 j a b
      · by_cases h2' : 2 ≤ flatOccupancy A i0 j' a b
        · exact absurd ⟨i0, a, b, hab, j, j', hj, hj', hjj', h2, h2'⟩ hmid
        · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    obtain ⟨g, hg, σ, hzero, hcol⟩ := hS A hA (exists_admissible_flat A hA) hz
    exact ⟨σ, (linearIndependent_columnNormal_iff_coord A σ).2 ⟨hcol, g, hg, hzero⟩⟩

/-- **Rota's basis conjecture for `𝔽₂⁵` from the cases `DoublyOccupiedStatement` and
`SinglyOccupiedStatement`.** -/
theorem vectorStatementAt_five_of_occupancy (hM : DoublyOccupiedStatement)
    (hS : SinglyOccupiedStatement) :
    VectorStatementAt 5 :=
  vectorStatementAt_five_of_noFullFlat (noFullFlatStatement_of_occupancy hM hS)

end RotaBinary

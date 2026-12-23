import RotaBinary.SharedPlane

/-!
# A frame off the shared-plane stratum with no mixed plane

`offPlaneFrame`: three labelled bases of `𝔽₂⁴` (coordinates `e 0, …, e 3`):

* row 0: `e 0, e 1, e 2, e 3`;
* row 1: `t 0, t 1, t 2, s` with `t k = s - e k`, `s = e 0 + e 1 + e 2 + e 3`;
* row 2: `t 3, e 0 + e 3, e 1 + e 3, e 2 + e 3`.

Its twelve vectors are the complement of the line `{e 0 + e 1, e 0 + e 2, e 1 + e 2}` of
`PG(3, 2)`. No plane spanned by two vectors of one row contains two vectors of the other two rows,
counted with their row labels (`EdgeSparse`): there is neither a shared plane (two vectors of one
other row) nor a mixed plane (one vector of each other row). So the structural fact "every frame has
a shared or a mixed plane" is false, and the hypotheses of the remainder of `R2' 3` off the
shared-plane stratum are satisfiable (`offPlane_witness`).

The frame nevertheless has a placement with independent column normals
(`offPlane_columnNormal`), of the flat type: columns `0, 1` lie in the two hyperplanes
`x 2 + x 3 = 0` and `x 2 = 0` through the pair plane `span (e 0, e 1)` of row 0, and columns
`2, 3` meet that plane in the two different lines `⟨e 0 + e 1⟩` and `⟨e 0⟩`.

The finite checks below are `decide` on this one fixed certificate (twelve fixed vectors), not a
search over frames.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- Membership in the span of two vectors over `𝔽₂`. -/
theorem mem_span_pair_zmod_two (u v x : Fin 4 → ZMod 2) :
    x ∈ Submodule.span (ZMod 2) {u, v} ↔ ∃ a b : ZMod 2, a • u + b • v = x :=
  Submodule.mem_span_pair

/-- No plane spanned by two vectors of one row holds two labelled vectors of the other rows. -/
def EdgeSparse (A : Fin 3 → Fin 4 → Fin 4 → ZMod 2) : Prop :=
  ∀ i k l, k ≠ l → ∀ j m j' m', j ≠ i → j' ≠ i → (j ≠ j' ∨ m ≠ m') →
    ¬ (A j m ∈ Submodule.span (ZMod 2) {A i k, A i l} ∧
      A j' m' ∈ Submodule.span (ZMod 2) {A i k, A i l})

/-- The frame. -/
def offPlaneFrame : Fin 3 → Fin 4 → Fin 4 → ZMod 2 :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, 1, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 1]],
    ![![1, 1, 1, 0], ![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]]]

/-- The sparse-edge property of `offPlaneFrame` (`decide` on the one fixed frame). -/
theorem offPlane_sparse : EdgeSparse offPlaneFrame := by
  unfold EdgeSparse
  simp only [mem_span_pair_zmod_two]
  decide

/-- The three rows of `offPlaneFrame` are bases (`decide` on the fixed frame). -/
theorem offPlane_rows : ∀ i, LinearIndependent (ZMod 2) (offPlaneFrame i) := by
  intro i
  rw [Fintype.linearIndependent_iff]
  revert i
  decide

/-- No two vectors of one row lie in a plane spanned by two vectors of another row: the hypothesis
of the remainder of `R2' 3` off the shared-plane stratum. -/
theorem offPlane_noShared : ∀ i j : Fin 3, i ≠ j → ∀ α β : Equiv.Perm (Fin 4),
    ¬ (offPlaneFrame j (β 0) ∈
        Submodule.span (ZMod 2) {offPlaneFrame i (α 0), offPlaneFrame i (α 1)} ∧
      offPlaneFrame j (β 1) ∈
        Submodule.span (ZMod 2) {offPlaneFrame i (α 0), offPlaneFrame i (α 1)}) := by
  intro i j hij α β
  exact offPlane_sparse i (α 0) (α 1) (fun h => by simpa using α.injective h) j (β 0) j (β 1)
    hij.symm hij.symm (Or.inr fun h => by simpa using β.injective h)

/-- **Refutation of the plane fact.** Not every frame of three bases of `𝔽₂⁴` has a shared or a
mixed plane. -/
theorem not_forall_shared_or_mixed :
    ¬ ∀ A : Fin 3 → Fin 4 → Fin 4 → ZMod 2, (∀ i, LinearIndependent (ZMod 2) (A i)) →
      ¬ EdgeSparse A :=
  fun h => h offPlaneFrame offPlane_rows offPlane_sparse

/-- The ordering of the third row in the flat placement. -/
def offPlaneRho : Equiv.Perm (Fin 4) := ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩

/-- **A placement of the flat type at `offPlaneFrame`.** -/
theorem offPlane_columnNormal :
    LinearIndependent (ZMod 2) (columnNormal offPlaneFrame ![1, Equiv.swap 1 2, offPlaneRho]) := by
  rw [linearIndependent_columnNormal_iff_coord]
  refine ⟨fun c => ?_, !![0, 0, 1, 1; 0, 0, 1, 0; 1, 1, 0, 1; 0, 1, 1, 0], ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    revert c
    decide
  · decide
  · decide

/-- Satisfiability of the hypotheses of the remainder of `R2' 3`: a frame with three bases off the
shared-plane stratum, with no mixed plane either, at which the conclusion of `R2' 3` holds. -/
theorem offPlane_witness :
    ∃ A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2, (∀ i, LinearIndependent (ZMod 2) (A i)) ∧
      (∀ i j : Fin 3, i ≠ j → ∀ α β : Equiv.Perm (Fin 4),
        ¬ (A j (β 0) ∈ Submodule.span (ZMod 2) {A i (α 0), A i (α 1)} ∧
          A j (β 1) ∈ Submodule.span (ZMod 2) {A i (α 0), A i (α 1)})) ∧
      EdgeSparse A ∧ ∃ σ : Fin 3 → Equiv.Perm (Fin (3 + 1)),
        LinearIndependent (ZMod 2) (columnNormal A σ) :=
  ⟨offPlaneFrame, offPlane_rows, offPlane_noShared, offPlane_sparse, _, offPlane_columnNormal⟩

end RotaBinary

import RotaBinary.SparseF7

/-!
# The class shadow of the mixed pairing

* `ell b b' z`: the row-1 shadow of the partner class; it reads only the class of `z`.
* `mixedPairing_ell`: `mixedPairing b b' z z' = om z (ell b b' z') + om z' (ell b b' z)`.
* `mixedPairing_exchange`: two vectors `u, u'` of one class exchanged against a fixed partner
  `z` change the pairing by `om (u + u') (ell b b' z)`.
* `es_common_unique`: two common vectors would put two labelled vectors of row 2 on one edge of
  row 1.

## decide sites

Inequalities of the fixed row indices 1, 2 of Fin 3; no other.
-/

set_option autoImplicit false

namespace RotaBinary

/-- The row-1 shadow: the P-pairing partner of a vector in the mixed pairing of `span (b, b')`. -/
def ell (b b' z : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  minor2 2 3 b' z • b + minor2 2 3 b z • b'

/-- **The class-shadow form of the mixed pairing.** -/
theorem mixedPairing_ell (b b' z z' : Fin 4 → ZMod 2) :
    mixedPairing b b' z z' = om z (ell b b' z') + om z' (ell b b' z) := by
  rw [mixedPairing_cross]
  unfold om ell minor2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The shadow reads only the class. -/
theorem ell_cls (b b' u u' : Fin 4 → ZMod 2) (h2 : u 2 = u' 2) (h3 : u 3 = u' 3) :
    ell b b' u = ell b b' u' := by
  unfold ell minor2
  rw [h2, h3]

/-- **The exchange law.** -/
theorem mixedPairing_exchange (b b' u u' z : Fin 4 → ZMod 2) (h2 : u 2 = u' 2)
    (h3 : u 3 = u' 3) :
    mixedPairing b b' u z + mixedPairing b b' u' z = om (u + u') (ell b b' z) := by
  rw [mixedPairing_ell, mixedPairing_ell, ell_cls b b' u u' h2 h3, om_add_left]
  have e : om z (ell b b' u') + om z (ell b b' u') = 0 := CharTwo.add_self_eq_zero _
  linear_combination e

/-- **At most one common vector** of rows 1 and 2 on an sparse-edge frame. -/
theorem es_common_unique (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (i i' l l' : Fin 4)
    (hii : i ≠ i') (hl : B i = C l) (hl' : B i' = C l') : False := by
  obtain ⟨hB, -, -, -, -, -, hE⟩ := h
  have hll : l ≠ l' := by
    intro e
    subst e
    exact hii (hB.injective (hl.trans hl'.symm))
  refine hE 1 i i' hii 2 l 2 l' (by decide) (by decide) (Or.inr hll) ⟨?_, ?_⟩
  · change C l ∈ Submodule.span (ZMod 2) {B i, B i'}
    rw [← hl]
    exact Submodule.subset_span (Set.mem_insert _ _)
  · change C l' ∈ Submodule.span (ZMod 2) {B i, B i'}
    rw [← hl']
    exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

end RotaBinary

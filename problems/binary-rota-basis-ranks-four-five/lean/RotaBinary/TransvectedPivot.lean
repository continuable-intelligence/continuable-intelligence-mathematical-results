import RotaBinary.TwoZeroStratum

/-!
# The transvected pivot law: vectors without a zero coordinate under a transvected pivot

Let `v` be a row of a
frame and `P` its coordinate map (`P *ᵥ v k = Pi.single k 1`). The transvected pivot at `(a, b)`,
`a ≠ b`, reads a vector in the basis `v` with `v b` replaced by `v b + v a`; on coordinates it is
`transvectCoord a b : x ↦ x + x b • e a`.

* `transvectCoord_eq_one_iff`: `transvectCoord a b x` has no zero coordinate iff `x = 1 + e a`.
* **`transvectCoord_all_one_iff`**: a vector `y` has no zero coordinate under the transvected pivot
  iff `y = (∑ m, v m) + v a` (independent of `b`); **`coord_all_one_iff`**: under the pivot itself
  iff `y = ∑ m, v m`.
* `not_transvect_zero_placement_of_mem`, `not_zero_placement_of_mem_sum`: if such a vector lies in a
  row of the frame, no placement has zeros on the diagonal for that map (subformula the Hall form
  fails there).

## decide sites

`zmod2_eq_one_add_of_add_eq_one`, `zmod2_one_add_add_self`: two closed facts on `ZMod 2` (four and
two assignments).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- Coordinates in the basis with `v b` replaced by `v b + v a`. -/
def transvectCoord (a b : Fin 5) (x : Fin 5 → ZMod 2) : Fin 5 → ZMod 2 := x + Pi.single a (x b)

theorem zmod2_eq_one_add_of_add_eq_one : ∀ u p : ZMod 2, u + p = 1 → u = 1 + p := by decide

theorem zmod2_one_add_add_self : ∀ p : ZMod 2, 1 + p + p = 1 := by decide

theorem transvectCoord_eq_one_iff (a b : Fin 5) (hab : a ≠ b) (x : Fin 5 → ZMod 2) :
    (∀ t, transvectCoord a b x t = 1) ↔ x = (fun _ => 1) + Pi.single a 1 := by
  have hb0 : ∀ u : ZMod 2, (Pi.single a u : Fin 5 → ZMod 2) b = 0 := fun u => by
    rw [Pi.single_apply, if_neg hab.symm]
  constructor
  · intro h
    have hb : x b = 1 := by
      have h1 := h b
      rwa [transvectCoord, Pi.add_apply, hb0, add_zero] at h1
    funext t
    have h1 := h t
    rw [transvectCoord, Pi.add_apply, hb] at h1
    rw [Pi.add_apply]
    exact zmod2_eq_one_add_of_add_eq_one _ _ h1
  · rintro rfl t
    rw [transvectCoord, Pi.add_apply, Pi.add_apply, Pi.add_apply, hb0, add_zero]
    exact zmod2_one_add_add_self _

/-- The sum of a row in its own coordinates is the all-ones vector. -/
theorem mulVec_sum_eq_one_of_coord (v : Fin 5 → Fin 5 → ZMod 2)
    (P : Matrix (Fin 5) (Fin 5) (ZMod 2))
    (hP0 : ∀ k, P *ᵥ v k = Pi.single k 1) : P *ᵥ (∑ m, v m) = fun _ => 1 := by
  rw [Matrix.mulVec_sum]
  funext t
  simp only [hP0, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **The transvected pivot law.** -/
theorem transvectCoord_all_one_iff (v : Fin 5 → Fin 5 → ZMod 2)
    (P Q : Matrix (Fin 5) (Fin 5) (ZMod 2))
    (hP0 : ∀ k, P *ᵥ v k = Pi.single k 1) (hQ : ∀ y, Q *ᵥ (P *ᵥ y) = y) (a b : Fin 5)
    (hab : a ≠ b) (y : Fin 5 → ZMod 2) :
    (∀ t, transvectCoord a b (P *ᵥ y) t = 1) ↔ y = (∑ m, v m) + v a := by
  rw [transvectCoord_eq_one_iff a b hab]
  have hs : P *ᵥ ((∑ m, v m) + v a) = (fun _ => 1) + Pi.single a 1 := by
    rw [Matrix.mulVec_add, mulVec_sum_eq_one_of_coord v P hP0, hP0]
  constructor
  · intro h
    rw [← hQ y, h, ← hs, hQ]
  · rintro rfl
    exact hs

/-- **Pivot law.** -/
theorem coord_all_one_iff (v : Fin 5 → Fin 5 → ZMod 2) (P Q : Matrix (Fin 5) (Fin 5) (ZMod 2))
    (hP0 : ∀ k, P *ᵥ v k = Pi.single k 1) (hQ : ∀ y, Q *ᵥ (P *ᵥ y) = y)
    (y : Fin 5 → ZMod 2) : (∀ t, (P *ᵥ y) t = 1) ↔ y = ∑ m, v m := by
  constructor
  · intro h
    have h1 : P *ᵥ y = fun _ => 1 := funext h
    rw [← hQ y, h1, ← mulVec_sum_eq_one_of_coord v P hP0, hQ]
  · rintro rfl t
    rw [mulVec_sum_eq_one_of_coord v P hP0]

/-- **Blocking by the transvected pivot.** -/
theorem not_transvect_zero_placement_of_mem (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (P : Matrix (Fin 5) (Fin 5) (ZMod 2))
    (i0 j : Fin 4) (k a b : Fin 5) (hab : a ≠ b) (hP0 : ∀ k, P *ᵥ A i0 k = Pi.single k 1)
    (hy : A j k = (∑ m, A i0 m) + A i0 a) (σ : Fin 4 → Equiv.Perm (Fin 5)) :
    ¬ ∀ i c, transvectCoord a b (P *ᵥ A i (σ i c)) c = 0 := by
  intro h
  have h1 := h j ((σ j).symm k)
  rw [Equiv.apply_symm_apply, hy] at h1
  have hs : ∀ t, transvectCoord a b (P *ᵥ ((∑ m, A i0 m) + A i0 a)) t = 1 := by
    rw [transvectCoord_eq_one_iff a b hab, Matrix.mulVec_add,
      mulVec_sum_eq_one_of_coord _ P hP0, hP0]
  rw [hs] at h1
  exact one_ne_zero h1

/-- **Blocking by the sum (pivot).** -/
theorem not_zero_placement_of_mem_sum (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (P : Matrix (Fin 5) (Fin 5) (ZMod 2))
    (i0 j : Fin 4) (k : Fin 5) (hP0 : ∀ k, P *ᵥ A i0 k = Pi.single k 1)
    (hy : A j k = ∑ m, A i0 m) (σ : Fin 4 → Equiv.Perm (Fin 5)) :
    ¬ ∀ i c, (P *ᵥ A i (σ i c)) c = 0 := by
  intro h
  have h1 := h j ((σ j).symm k)
  rw [Equiv.apply_symm_apply, hy, mulVec_sum_eq_one_of_coord _ P hP0] at h1
  exact one_ne_zero h1

end RotaBinary

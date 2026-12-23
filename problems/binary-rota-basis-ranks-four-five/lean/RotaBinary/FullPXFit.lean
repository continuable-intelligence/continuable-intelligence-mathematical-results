import RotaBinary.FullP
import RotaBinary.JointXYClass
import RotaBinary.FreeFlatSum

/-!
# The full-flat law with an off-flat row, the risk joint: an X-class in every row

At a
flat `P` of finrank three the two X-columns carry two distinct nonzero classes `c0`, `c1` of
`Q = V ⧸ P`. The law below shows that this never
blocks the choice: every basis row has a vector of class `c0` or `c1`.

* `fullPX_third_eq`: in a plane over `𝔽₂` a nonzero vector other than `c0`, `c1` is
  `c0 + c1` (three distinct nonzero vectors of a plane are dependent, so their sum is zero,
  `linearIndependent_three_iff_sum_ne`);
* `fullPX_class_fit`: a spanning set of the plane meets `{c0, c1}`
  (`jointXY_span_eq_top_iff` gives two distinct nonzero members, not both `c0 + c1`);
* **`fullPX_row_fit`**: every basis row of `𝔽₂⁵` has a vector of class `c0` or `c1`,
  and such a vector lies off `P` (`fullPX_off_of_class`).

## decide sites

None. No `fin_cases`.
-/

set_option autoImplicit false

namespace RotaBinary

open Submodule Module

section Fit

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]

/-- In a plane over `𝔽₂`, a nonzero vector other than `c0`, `c1` is `c0 + c1`. -/
theorem fullPX_third_eq (hW : finrank (ZMod 2) W = 2) {c0 c1 t : W} (h0 : c0 ≠ 0)
    (h1 : c1 ≠ 0) (h01 : c0 ≠ c1) (ht : t ≠ 0) (ht0 : t ≠ c0) (ht1 : t ≠ c1) :
    t = c0 + c1 := by
  have hdep : ¬ LinearIndependent (ZMod 2) ![c0, c1, t] := fun h => by
    have hc := h.fintype_card_le_finrank
    rw [hW] at hc
    simp at hc
  rw [linearIndependent_three_iff_sum_ne h0 h1 ht h01 (Ne.symm ht0) (Ne.symm ht1)] at hdep
  have hs : c0 + c1 + t = 0 := not_not.1 hdep
  have h2 : t = -(c0 + c1) := eq_neg_of_add_eq_zero_right hs
  rwa [ZModModule.neg_eq_self] at h2

/-- (FIT) A spanning set of a plane over `𝔽₂` meets every pair of distinct nonzero
vectors. -/
theorem fullPX_class_fit (hW : finrank (ZMod 2) W = 2) {c0 c1 : W} (h0 : c0 ≠ 0)
    (h1 : c1 ≠ 0) (h01 : c0 ≠ c1) (T : Set W) (hT : span (ZMod 2) T = ⊤) :
    ∃ t ∈ T, t = c0 ∨ t = c1 := by
  obtain ⟨u, hu, v, hv, hu0, hv0, huv⟩ := (jointXY_span_eq_top_iff hW T).1 hT
  by_contra hne
  have hu' := not_or.1 fun h => hne ⟨u, hu, h⟩
  have hv' := not_or.1 fun h => hne ⟨v, hv, h⟩
  exact huv ((fullPX_third_eq hW h0 h1 h01 hu0 hu'.1 hu'.2).trans
    (fullPX_third_eq hW h0 h1 h01 hv0 hv'.1 hv'.2).symm)

end Fit

/-- A vector of nonzero class lies off `P`. -/
theorem fullPX_off_of_class {P : Submodule (ZMod 2) (Fin 5 → ZMod 2)} {x : Fin 5 → ZMod 2}
    {c : (Fin 5 → ZMod 2) ⧸ P} (hc : c ≠ 0) (hx : P.mkQ x = c) : x ∉ P := fun h =>
  hc (by rw [← hx, mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact h)

/-- (FIT) Every basis row of `𝔽₂⁵` has a vector of class `c0` or `c1` modulo a subspace
of finrank three. -/
theorem fullPX_row_fit (v : Fin 5 → Fin 5 → ZMod 2) (hv : LinearIndependent (ZMod 2) v)
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (hdim : finrank (ZMod 2) P = 3)
    {c0 c1 : (Fin 5 → ZMod 2) ⧸ P} (h0 : c0 ≠ 0) (h1 : c1 ≠ 0) (h01 : c0 ≠ c1) :
    ∃ k, P.mkQ (v k) = c0 ∨ P.mkQ (v k) = c1 := by
  have hQ : finrank (ZMod 2) ((Fin 5 → ZMod 2) ⧸ P) = 2 := by
    have h := P.finrank_quotient_add_finrank
    rw [hdim, Module.finrank_fin_fun] at h
    omega
  have hspan : span (ZMod 2) (Set.range v) = ⊤ :=
    hv.span_eq_top_of_card_eq_finrank' (by simp)
  have hT : span (ZMod 2) (Set.range (P.mkQ ∘ v)) = ⊤ := by
    rw [Set.range_comp, Submodule.span_image, hspan, Submodule.map_top, Submodule.range_mkQ]
  obtain ⟨t, ⟨k, rfl⟩, ht⟩ := fullPX_class_fit hQ h0 h1 h01 _ hT
  exact ⟨k, ht⟩

end RotaBinary

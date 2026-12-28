import HadwigerAndPlane.CapProjectionLaws

set_option autoImplicit false

/-!
# The solids through a plane and the split of a cap from an outer point

Let ρ be a ZMod 2-linear map of W with ρ (ρ x) = ρ x + x, P a cap of the projective space of W
over F₄ and Q a vector on no line ⟨p⟩, p ∈ P (a point off the cap). For a submodule M let
secantLinesIn ρ P Q M be the number of secant lines of P through Q contained in M and
tangentsIn ρ P Q M the number of points of P ∩ M on no secant of P through Q; for a ρ-closed M
through Q, |P ∩ M| = 2 secantLinesIn + tangentsIn
(card_filter_mem_eq_two_mul_secantLines_add_tangents). The solids through a ρ-closed V are the
orbits O ∈ planeSolids ρ V of the functionals vanishing on V, and solidSpace O is the submodule
on which every functional of O vanishes.

* map_mem_solidSpace_of_mem_planeSolids, le_solidSpace_of_mem_planeSolids: the solid of an
  orbit O through V is closed under ρ and contains V.
* solidCount_eq_card_filter_mem_solidSpace: solidCount P O = |P ∩ solidSpace O|.
* card_planeSolids_filter_split_eq (pencil count): for V through Q and every t, the solids O
  through V with 2 d(O) + e(O) = t, d and e the secant lines and the tangent points from Q inside
  the solid, are as many as the solids through V with t points of P, the number of entries t in
  the type of V.
* split_le_of_mem_planeSolids: d(V) ≤ d(O) ≤ d(W) and e(V) ≤ e(O) ≤ e(W) for every solid O
  through V.
* split_plane_and_pencil: |P ∩ V| = 2 d(V) + e(V) together with the pencil count; summed over the
  pairs (Q, V) with given d(W), d(V), e(V) it is the double count of the triples (Q, V, O), O a
  solid through V, once by the split of O and once by the type of V.
-/

namespace HadwigerAndPlane

open Finset

section PencilSplit

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- The submodule on which every functional of O vanishes: for an orbit O of functionals
vanishing on a plane, the solid of O. -/
noncomputable def solidSpace (O : Finset (Module.Dual (ZMod 2) W)) : Submodule (ZMod 2) W :=
  ⨅ g ∈ O, LinearMap.ker g

theorem mem_solidSpace {O : Finset (Module.Dual (ZMod 2) W)} {x : W} :
    x ∈ solidSpace O ↔ ∀ g ∈ O, g x = 0 := by
  simp only [solidSpace, Submodule.mem_iInf, LinearMap.mem_ker]

open Classical in
/-- The secant lines ⟨p⟩ + ⟨p'⟩ of P through Q contained in M. -/
noncomputable def secantLinesIn (ρ : W →ₗ[ZMod 2] W) (P : Finset W) (Q : W)
    (M : Submodule (ZMod 2) W) : ℕ :=
  (((P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).image
    fun pq => fourLine ρ pq.1 ⊔ fourLine ρ pq.2).filter fun L => L ≤ M).card

open Classical in
/-- The points of P in M on no secant of P through Q. -/
noncomputable def tangentsIn (ρ : W →ₗ[ZMod 2] W) (P : Finset W) (Q : W)
    (M : Submodule (ZMod 2) W) : ℕ :=
  (P.filter fun p => p ∈ M ∧ ∀ p' ∈ P, p' ≠ p → Q ∉ fourLine ρ p ⊔ fourLine ρ p').card

open Classical in
/-- The split law in the named counts: for a ρ-closed M through Q,
|P ∩ M| = 2 secantLinesIn ρ P Q M + tangentsIn ρ P Q M. -/
theorem card_filter_mem_eq_secantLinesIn_add_tangentsIn (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W}
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    {Q : W} (hQ : ∀ p ∈ P, Q ∉ fourLine ρ p) {M : Submodule (ZMod 2) W}
    (hM : ∀ v ∈ M, ρ v ∈ M) (hQM : Q ∈ M) :
    (P.filter fun p => p ∈ M).card = 2 * secantLinesIn ρ P Q M + tangentsIn ρ P Q M := by
  unfold secantLinesIn tangentsIn
  convert card_filter_mem_eq_two_mul_secantLines_add_tangents ρ hρ hPcap hQ hM hQM

open Classical in
/-- The secant lines through Q inside M grow with M. -/
theorem secantLinesIn_mono (ρ : W →ₗ[ZMod 2] W) (P : Finset W) (Q : W)
    {M M' : Submodule (ZMod 2) W} (h : M ≤ M') :
    secantLinesIn ρ P Q M ≤ secantLinesIn ρ P Q M' := by
  unfold secantLinesIn
  apply card_le_card
  intro L hL
  rw [mem_filter] at hL ⊢
  exact ⟨hL.1, hL.2.trans h⟩

open Classical in
/-- The tangent points from Q inside M grow with M. -/
theorem tangentsIn_mono (ρ : W →ₗ[ZMod 2] W) (P : Finset W) (Q : W)
    {M M' : Submodule (ZMod 2) W} (h : M ≤ M') :
    tangentsIn ρ P Q M ≤ tangentsIn ρ P Q M' := by
  unfold tangentsIn
  apply card_le_card
  intro p hp
  rw [mem_filter] at hp ⊢
  exact ⟨hp.1, h hp.2.1, hp.2.2⟩

open Classical in
/-- solidCount P O counts the points of P in the solid of O. -/
theorem solidCount_eq_card_filter_mem_solidSpace (P : Finset W)
    (O : Finset (Module.Dual (ZMod 2) W)) :
    solidCount P O = (P.filter fun p => p ∈ solidSpace O).card := by
  have e : solidCount P O = (P.filter fun p => ∀ g ∈ O, g p = 0).card := by
    unfold solidCount
    convert rfl
  rw [e]
  congr 1
  exact filter_congr fun p _ => mem_solidSpace.symm

variable [Fintype W] [Fintype (Module.Dual (ZMod 2) W)]

open Classical in
/-- The solid of an orbit O through V is closed under ρ: with g' in O, g' ∘ ρ is in O. -/
theorem map_mem_solidSpace_of_mem_planeSolids (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {V : Submodule (ZMod 2) W}
    {O : Finset (Module.Dual (ZMod 2) W)} (hO : O ∈ planeSolids ρ V) {x : W}
    (hx : x ∈ solidSpace O) : ρ x ∈ solidSpace O := by
  unfold planeSolids at hO
  obtain ⟨g, -, rfl⟩ := mem_image.1 hO
  rw [mem_solidSpace] at hx ⊢
  intro g' hg'
  have hmem : g'.comp ρ ∈ dualOrbit ρ g := by
    rw [← dualOrbit_eq_of_mem ρ hρ hg']
    simp [dualOrbit]
  have h := hx _ hmem
  rwa [LinearMap.comp_apply] at h

open Classical in
/-- The solid of an orbit O through a ρ-closed V contains V. -/
theorem le_solidSpace_of_mem_planeSolids (ρ : W →ₗ[ZMod 2] W) {V : Submodule (ZMod 2) W}
    (hV : ∀ v ∈ V, ρ v ∈ V) {O : Finset (Module.Dual (ZMod 2) W)}
    (hO : O ∈ planeSolids ρ V) : V ≤ solidSpace O := by
  unfold planeSolids at hO
  obtain ⟨g, hg, rfl⟩ := mem_image.1 hO
  rw [mem_filter] at hg
  intro v hv
  rw [mem_solidSpace]
  intro g' hg'
  exact dualOrbit_vanish ρ hV hg.2.2 hg' v hv

open Classical in
/-- Pencil count: for a cap P, a vector Q on no line of P and a ρ-closed V through Q, for every t
the solids O through V with 2 d(O) + e(O) = t, d(O) the secant lines of P through Q inside the
solid and e(O) the points of P in the solid on no secant through Q, are as many as the solids
through V with t points of P. -/
theorem card_planeSolids_filter_split_eq (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W}
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    {Q : W} (hQ : ∀ p ∈ P, Q ∉ fourLine ρ p) {V : Submodule (ZMod 2) W}
    (hV : ∀ v ∈ V, ρ v ∈ V) (hQV : Q ∈ V) (t : ℕ) :
    ((planeSolids ρ V).filter fun O =>
        2 * secantLinesIn ρ P Q (solidSpace O) + tangentsIn ρ P Q (solidSpace O) = t).card =
      ((planeSolids ρ V).filter fun O => solidCount P O = t).card := by
  congr 1
  refine filter_congr fun O hO => ?_
  rw [solidCount_eq_card_filter_mem_solidSpace,
    card_filter_mem_eq_secantLinesIn_add_tangentsIn ρ hρ hPcap hQ
      (fun _ hx => map_mem_solidSpace_of_mem_planeSolids ρ hρ hO hx)
      (le_solidSpace_of_mem_planeSolids ρ hV hO hQV)]

/-- For a solid O through a ρ-closed V: d(V) ≤ d(O) ≤ d(W) and e(V) ≤ e(O) ≤ e(W), with d the
secant lines through Q and e the tangent points from Q inside each space. -/
theorem split_le_of_mem_planeSolids (ρ : W →ₗ[ZMod 2] W) (P : Finset W) (Q : W)
    {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V) {O : Finset (Module.Dual (ZMod 2) W)}
    (hO : O ∈ planeSolids ρ V) :
    secantLinesIn ρ P Q V ≤ secantLinesIn ρ P Q (solidSpace O) ∧
      secantLinesIn ρ P Q (solidSpace O) ≤ secantLinesIn ρ P Q ⊤ ∧
      tangentsIn ρ P Q V ≤ tangentsIn ρ P Q (solidSpace O) ∧
      tangentsIn ρ P Q (solidSpace O) ≤ tangentsIn ρ P Q ⊤ := by
  have hVO := le_solidSpace_of_mem_planeSolids ρ hV hO
  exact ⟨secantLinesIn_mono ρ P Q hVO, secantLinesIn_mono ρ P Q le_top,
    tangentsIn_mono ρ P Q hVO, tangentsIn_mono ρ P Q le_top⟩

open Classical in
/-- For a cap P, a vector Q on no line of P and a ρ-closed V through Q:
|P ∩ V| = 2 d(V) + e(V), and for every t the solids O through V with 2 d(O) + e(O) = t are as
many as the solids through V with t points of P. -/
theorem split_plane_and_pencil (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W}
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    {Q : W} (hQ : ∀ p ∈ P, Q ∉ fourLine ρ p) {V : Submodule (ZMod 2) W}
    (hV : ∀ v ∈ V, ρ v ∈ V) (hQV : Q ∈ V) :
    (P.filter fun p => p ∈ V).card = 2 * secantLinesIn ρ P Q V + tangentsIn ρ P Q V ∧
      ∀ t : ℕ, ((planeSolids ρ V).filter fun O =>
          2 * secantLinesIn ρ P Q (solidSpace O) + tangentsIn ρ P Q (solidSpace O) = t).card =
        ((planeSolids ρ V).filter fun O => solidCount P O = t).card :=
  ⟨card_filter_mem_eq_secantLinesIn_add_tangentsIn ρ hρ hPcap hQ hV hQV,
    card_planeSolids_filter_split_eq ρ hρ hPcap hQ hV hQV⟩

end PencilSplit

end HadwigerAndPlane

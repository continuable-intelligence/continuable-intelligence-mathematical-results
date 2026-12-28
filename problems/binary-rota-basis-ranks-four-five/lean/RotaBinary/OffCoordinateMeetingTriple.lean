import RotaBinary.ComplementRowPairWindow

/-!
# Frames with few vectors off the coordinates have a meeting triple

Let `V` be a basis of `𝔽₂⁶` in which every vector but one is a coordinate vector or `J`. Since `J`
occurs at most once, `V` holds at least four coordinate vectors
(`four_le_card_units_of_offCoordinate_le_one`), so two such bases share a coordinate vector
(`exists_common_unit_of_offCoordinate_le_one`).

In the frame `(e, e, J - I, V, W)` of the remainder of `R2' 5` neither `V` nor `W` is
the coordinate basis as a set: three rows equal to one basis leave the remainder
(`not_remainderSix_twoWindowFrame_of_single_three` for the row `3`,
`not_remainderSix_twoWindowFrame_of_single` for the row `4`). So when `V` and `W` both have at most
one vector off the coordinates and `J`, and differ as sets, the rows `0, 3, 4` pairwise share a
vector and none of them lies in another: the frame has a meeting triple
(`meetingTriple_twoWindowFrame_of_offCoordinate_le_one`). Such a frame lies outside the frames
without a meeting triple of `noMeetingTriple_iff_pairWindowRemainder`. The frame
`(e, e, J - I, transvectionRow, allOnesRow)` is a member (`meetingTriple_transvectionAllOnesFrame`).
-/

set_option autoImplicit false

namespace RotaBinary

open Finset

/-- **At least four coordinate vectors.** A basis of `𝔽₂⁶` in which every vector but one is a
coordinate vector or `J` holds at least four coordinate vectors. -/
theorem four_le_card_units_of_offCoordinate_le_one (V : Fin 6 → Fin 6 → ZMod 2)
    (hli : LinearIndependent (ZMod 2) V) (q0 : Fin 6)
    (hV : ∀ q, q ≠ q0 → (∃ t, V q = Pi.single t 1) ∨ V q = fun _ => 1) :
    4 ≤ (univ.image V ∩
      univ.image fun t : Fin 6 => (Pi.single t 1 : Fin 6 → ZMod 2)).card := by
  classical
  set U := univ.image fun t : Fin 6 => (Pi.single t 1 : Fin 6 → ZMod 2) with hU
  have hcard : (univ.image V).card = 6 := by
    rw [card_image_of_injective _ hli.injective, card_univ, Fintype.card_fin]
  have hsub : univ.image V \ U ⊆ {V q0, fun _ => 1} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
    obtain ⟨q, -, rfl⟩ := mem_image.1 hx1
    by_cases hq : q = q0
    · rw [hq]
      exact mem_insert_self _ _
    · rcases hV q hq with ⟨t, ht⟩ | ht
      · exact absurd (mem_image.2 ⟨t, mem_univ _, ht.symm⟩) hx2
      · rw [ht]
        exact mem_insert_of_mem (mem_singleton_self _)
  have h2 : (univ.image V \ U).card ≤ 2 := (card_le_card hsub).trans card_le_two
  have hsplit := card_sdiff_add_card_inter (univ.image V) U
  omega

/-- **Two such bases share a coordinate vector.** -/
theorem exists_common_unit_of_offCoordinate_le_one (V W : Fin 6 → Fin 6 → ZMod 2)
    (hVi : LinearIndependent (ZMod 2) V) (hWi : LinearIndependent (ZMod 2) W) (qV qW : Fin 6)
    (hV : ∀ q, q ≠ qV → (∃ t, V q = Pi.single t 1) ∨ V q = fun _ => 1)
    (hW : ∀ q, q ≠ qW → (∃ t, W q = Pi.single t 1) ∨ W q = fun _ => 1) :
    ∃ k k' t, V k = Pi.single t 1 ∧ W k' = Pi.single t 1 := by
  classical
  set U := univ.image fun t : Fin 6 => (Pi.single t 1 : Fin 6 → ZMod 2) with hU
  have hA : 4 ≤ (univ.image V ∩ U).card := four_le_card_units_of_offCoordinate_le_one V hVi qV hV
  have hB : 4 ≤ (univ.image W ∩ U).card := four_le_card_units_of_offCoordinate_le_one W hWi qW hW
  have hU6 : U.card ≤ 6 := card_image_le.trans (by rw [card_univ, Fintype.card_fin])
  obtain ⟨x, hx⟩ := inter_nonempty_of_card_lt_card_add_card (s := U)
    (t := univ.image V ∩ U) (u := univ.image W ∩ U) inter_subset_right inter_subset_right
    (by omega)
  obtain ⟨hxV, hxW⟩ := mem_inter.1 hx
  obtain ⟨hxV, hxU⟩ := mem_inter.1 hxV
  obtain ⟨k, -, hk⟩ := mem_image.1 hxV
  obtain ⟨k', -, hk'⟩ := mem_image.1 (mem_inter.1 hxW).1
  obtain ⟨t, -, ht⟩ := mem_image.1 hxU
  exact ⟨k, k', t, hk.trans ht.symm, hk'.trans ht.symm⟩

/-- If row `3` is the coordinate basis after an order, rows `0, 1, 3` are one basis and the frame
leaves the remainder. -/
theorem not_remainderSix_twoWindowFrame_of_single_three (U V B : Fin 6 → Fin 6 → ZMod 2)
    (π0 : Equiv.Perm (Fin 6)) (hV : ∀ t, V (π0 t) = Pi.single t 1) :
    ¬ RemainderSix (twoWindowFrame U V B) := by
  rintro ⟨-, -, -, h4⟩
  refine h4 ![2, 4] (fun t => Pi.single t 1) (fun i => if i = 3 then π0 else 1)
    fun i hi t => ?_
  fin_cases i
  · simp [twoWindowFrame]
  · simp [twoWindowFrame]
  · exact absurd rfl (hi 0)
  · simp [twoWindowFrame, hV]
  · exact absurd rfl (hi 1)

/-- A family that is no reordering of the coordinate basis misses some coordinate vector. -/
theorem exists_single_not_mem_of_not_perm (X : Fin 6 → Fin 6 → ZMod 2)
    (h : ∀ π0 : Equiv.Perm (Fin 6), ¬ ∀ t, X (π0 t) = Pi.single t 1) :
    ∃ k, ∀ k', (Pi.single k 1 : Fin 6 → ZMod 2) ≠ X k' := by
  by_contra hno
  push Not at hno
  choose f hf using hno
  have hinj : Function.Injective f := fun a b hab => by
    by_contra hne
    exact single_ne_single hne (by rw [hf a, hf b, hab])
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.1 hinj
  exact h (Equiv.ofBijective f hbij) fun t => (hf t).symm

/-- **A meeting triple on the class with at most one vector off the coordinates and `J`.** If every
vector of `V` but one and every vector of `W` but one is a coordinate vector or `J`, the frame
`(e, e, J - I, V, W)` lies in the remainder and `V`, `W` differ as sets, then its rows `0, 3, 4`
form a meeting triple. -/
theorem meetingTriple_twoWindowFrame_of_offCoordinate_le_one (V W : Fin 6 → Fin 6 → ZMod 2)
    (qV qW : Fin 6) (hV : ∀ q, q ≠ qV → (∃ t, V q = Pi.single t 1) ∨ V q = fun _ => 1)
    (hW : ∀ q, q ≠ qW → (∃ t, W q = Pi.single t 1) ∨ W q = fun _ => 1)
    (hR : RemainderSix (twoWindowFrame complementBasis V W)) (hVW : ∃ k, ∀ k', V k ≠ W k') :
    MeetingTriple (twoWindowFrame complementBasis V W) := by
  have hVi : LinearIndependent (ZMod 2) V := by
    have h := hR.1 3
    rwa [twoWindowFrame_three] at h
  have hWi : LinearIndependent (ZMod 2) W := by
    have h := hR.1 4
    rwa [twoWindowFrame_four] at h
  obtain ⟨k, k', t, hk, hk'⟩ :=
    exists_common_unit_of_offCoordinate_le_one V W hVi hWi qV qW hV hW
  obtain ⟨a, ha⟩ := exists_single_not_mem_of_not_perm V fun π0 h =>
    not_remainderSix_twoWindowFrame_of_single_three complementBasis V W π0 h hR
  obtain ⟨b, hb⟩ := exists_single_not_mem_of_not_perm W fun π0 h =>
    not_remainderSix_twoWindowFrame_of_single complementBasis V W π0 h hR
  obtain ⟨c, hc⟩ := hVW
  refine ⟨0, 3, 4, ⟨t, k, ?_⟩, ⟨t, k', ?_⟩, ⟨k, k', ?_⟩, ⟨a, fun m => ?_⟩, ⟨b, fun m => ?_⟩,
    ⟨c, fun m => ?_⟩⟩
  · rw [twoWindowFrame_zero, twoWindowFrame_three, hk]
  · rw [twoWindowFrame_zero, twoWindowFrame_four, hk']
  · rw [twoWindowFrame_three, twoWindowFrame_four, hk, hk']
  · rw [twoWindowFrame_zero, twoWindowFrame_three]
    exact ha m
  · rw [twoWindowFrame_zero, twoWindowFrame_four]
    exact hb m
  · rw [twoWindowFrame_three, twoWindowFrame_four]
    exact hc m

/-- **The member `(e, e, J - I, transvectionRow, allOnesRow)` has a meeting triple.** -/
theorem meetingTriple_transvectionAllOnesFrame :
    MeetingTriple (twoWindowFrame complementBasis transvectionRow allOnesRow) :=
  meetingTriple_twoWindowFrame_of_offCoordinate_le_one _ _ 0 0
    transvectionRow_offCoordinate_le_one allOnesRow_offCoordinate_le_one
    transvectionAllOnesFrame_remainder_not_pairWindow.1
    transvectionAllOnesFrame_remainder_not_pairWindow.2.1

end RotaBinary

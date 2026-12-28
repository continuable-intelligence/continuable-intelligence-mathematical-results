import RotaBinary.SlotCover

/-!
# Heavy rows and full points block covering slots

A path column `c ≠ 5` of `nonempty_indexPairSystem_of_cover_slots` carries slots `U c`, `V c`
covering the four points off its rest pair, every cross pair passing the parity of its vector `w`.

**Column law** (`mixed_or_full_of_cover`): with both slots nonempty, either `w` vanishes on the rest
pair and has a third zero (the rest pair is an edge of the zero graph of `w`), or `w` reads `1` on
the rest pair and is constant off it (`w = J` or `w = e_a + e_b`).

A **heavy** vector (one or two zeros) is neither, so under covering slots it stands only on the
closing column: two heavy rows force an empty slot for every `π, β` and every covering slot choice
(`exists_empty_slot_of_two_heavy`). A point in the support of every row, with no row `J` and no row
`e_x + e_y`, forces an empty slot as well (`exists_empty_slot_of_full_point`). An empty slot breaks
the home inequality at `Y = ∅` (`not_slotHome_small_of_empty_slot`).

Both laws have members with index pair systems: `J - I` (`complementBasis`, six heavy rows) and
`fullPointBasis`, the rows `e_0`, `e_0 + e_1 + e_2`, `e_0 + e_2 + e_3`, `e_0 + e_3 + e_4`,
`e_0 + e_4 + e_5`, `e_0 + e_1 + e_2 + e_3`. On these bases covering slots fail for every `π, β`
while index pair systems exist (`exists_basis_cover_slots_fail_indexPairSystem`).

## decide sites

Value laws of `ZMod 2` and `Fin 6`; the two fixed index cycle forms and the row facts of the two
fixed bases.
-/

set_option autoImplicit false

namespace RotaBinary

open Finset

/-- **Column law for covering slots**: nonempty slots covering the points off the rest pair
`{a, b}` whose cross pairs pass the parity give a mixed vector (zero on `a, b` and a third zero)
or a full vector (one on `a, b` and constant off them) (decide sites: value laws of `ZMod 2`). -/
theorem mixed_or_full_of_cover (w : Fin 6 → ZMod 2) (a b : Fin 6) (U V : Finset (Fin 6))
    (hrest : ∀ x, x ∈ U ∪ V → x ≠ a ∧ x ≠ b)
    (hpar : ∀ u ∈ U, ∀ v ∈ V, w u + w v = 1 + w a)
    (hcover : ∀ x, x ∈ U ∪ V ∨ x = a ∨ x = b) (hU : U.Nonempty) (hV : V.Nonempty) :
    (w a = 0 ∧ ∃ y, y ≠ a ∧ y ≠ b ∧ w y = 0) ∨
      (w a = 1 ∧ ∃ e, ∀ x, x ≠ a → x ≠ b → w x = e) := by
  obtain ⟨u, hu⟩ := hU
  obtain ⟨v, hv⟩ := hV
  have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hval (w a) with ha | ha
  · left
    refine ⟨ha, ?_⟩
    have huv := hpar u hu v hv
    rw [ha] at huv
    have key : ∀ p q : ZMod 2, p + q = 1 + 0 → p = 0 ∨ q = 0 := by decide
    rcases key _ _ huv with h | h
    · exact ⟨u, (hrest u (mem_union_left _ hu)).1, (hrest u (mem_union_left _ hu)).2, h⟩
    · exact ⟨v, (hrest v (mem_union_right _ hv)).1, (hrest v (mem_union_right _ hv)).2, h⟩
  · right
    refine ⟨ha, w v, fun x hxa hxb => ?_⟩
    have key : ∀ p q : ZMod 2, p + q = 1 + 1 → p = q := by decide
    have hp : ∀ p ∈ U, ∀ q ∈ V, w p = w q := fun p hp q hq => by
      have h := hpar p hp q hq
      rw [ha] at h
      exact key _ _ h
    rcases mem_union.1 ((hcover x).resolve_right fun h => h.elim hxa hxb) with hx | hx
    · exact hp x hx v hv
    · rw [← hp u hu x hx]
      exact hp u hu v hv

/-- **A heavy vector is neither mixed nor full**: a vector with a zero and at most two zeros on a
rest pair `a ≠ b` where it agrees leaves an empty slot among covering slots passing the parity. -/
theorem slot_empty_of_heavy (w : Fin 6 → ZMod 2) (a b : Fin 6) (hab : a ≠ b)
    (U V : Finset (Fin 6)) (hrest : ∀ x, x ∈ U ∪ V → x ≠ a ∧ x ≠ b) (hagree : w a = w b)
    (hpar : ∀ u ∈ U, ∀ v ∈ V, w u + w v = 1 + w a)
    (hcover : ∀ x, x ∈ U ∪ V ∨ x = a ∨ x = b)
    (hzero : ∃ z, w z = 0) (hheavy : (univ.filter fun x => w x = 0).card ≤ 2) :
    ¬ (U.Nonempty ∧ V.Nonempty) := by
  rintro ⟨hU, hV⟩
  have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases mixed_or_full_of_cover w a b U V hrest hpar hcover hU hV with
    ⟨ha, y, hya, hyb, hy⟩ | ⟨ha, e, he⟩
  · have hsub : ({a, b, y} : Finset (Fin 6)) ⊆ univ.filter fun x => w x = 0 := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl
      · exact ha
      · rw [← hagree]
        exact ha
      · exact hy
    have h3 : ({a, b, y} : Finset (Fin 6)).card = 3 :=
      card_eq_three.2 ⟨a, b, y, hab, Ne.symm hya, Ne.symm hyb, rfl⟩
    have := card_le_card hsub
    omega
  · rcases hval e with h0 | h1
    · have hb : b ∈ univ.erase a := mem_erase.2 ⟨Ne.symm hab, mem_univ _⟩
      have hsub : (univ.erase a).erase b ⊆ univ.filter fun x => w x = 0 := by
        intro x hx
        rw [mem_erase, mem_erase] at hx
        rw [mem_filter]
        exact ⟨mem_univ _, (he x hx.2.1 hx.1).trans h0⟩
      have h4 : ((univ.erase a).erase b).card = 4 := by
        rw [card_erase_of_mem hb, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
      have := card_le_card hsub
      omega
    · obtain ⟨z, hz⟩ := hzero
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have hza : z ≠ a := fun h => by
        rw [h, ha] at hz
        exact h10 hz
      have hzb : z ≠ b := fun h => by
        rw [h, ← hagree, ha] at hz
        exact h10 hz
      have := (he z hza hzb).trans h1
      rw [hz] at this
      exact h10 this.symm

/-- A column whose two slots are not both nonempty has an empty slot. -/
theorem exists_empty_slot_of_not_nonempty (U V : Fin 6 → Finset (Fin 6)) (c : Fin 6)
    (h : ¬ ((U c).Nonempty ∧ (V c).Nonempty)) : ∃ σ, slotSet U V σ = ∅ := by
  by_cases hU : (U c).Nonempty
  · refine ⟨(c, 1), ?_⟩
    have hV : ¬ (V c).Nonempty := fun hV => h ⟨hU, hV⟩
    simpa [slotSet] using not_nonempty_iff_eq_empty.1 hV
  · refine ⟨(c, 0), ?_⟩
    simpa [slotSet] using not_nonempty_iff_eq_empty.1 hU

/-- **A heavy vector on a path column leaves an empty slot** among covering slots passing the
parity (decide site: `∀ c : Fin 6, c ≠ c + 1`). -/
theorem exists_empty_slot_of_heavy_column {W : Fin 6 → Fin 6 → ZMod 2}
    (π β : Equiv.Perm (Fin 6)) (U V : Fin 6 → Finset (Fin 6))
    (hrest : ∀ c x, x ∈ U c ∪ V c → x ≠ π c ∧ x ≠ π (c + 1))
    (hagree : ∀ c, c ≠ 5 → W (β c) (π c) = W (β c) (π (c + 1)))
    (hpar : ∀ c, c ≠ 5 → ∀ u ∈ U c, ∀ v ∈ V c, W (β c) u + W (β c) v = 1 + W (β c) (π c))
    (hcover : ∀ c x, x ∈ U c ∪ V c ∨ x = π c ∨ x = π (c + 1)) (c : Fin 6) (hc : c ≠ 5)
    (hzero : ∃ z, W (β c) z = 0) (hheavy : (univ.filter fun x => W (β c) x = 0).card ≤ 2) :
    ∃ σ, slotSet U V σ = ∅ := by
  have hsucc : ∀ d : Fin 6, d ≠ d + 1 := by decide
  have hab : π c ≠ π (c + 1) := fun h => hsucc c (π.injective h)
  exact exists_empty_slot_of_not_nonempty U V c
    (slot_empty_of_heavy (W (β c)) (π c) (π (c + 1)) hab (U c) (V c) (hrest c) (hagree c hc)
      (hpar c hc) (hcover c) hzero hheavy)

/-- **Two heavy rows block covering slots**: if two rows of `W` have a zero and at most two zeros,
every cyclic order `π`, order `β` and covering slot choice passing the parities has an empty
slot. -/
theorem exists_empty_slot_of_two_heavy {W : Fin 6 → Fin 6 → ZMod 2} (i j : Fin 6) (hij : i ≠ j)
    (hi0 : ∃ z, W i z = 0) (hi : (univ.filter fun x => W i x = 0).card ≤ 2)
    (hj0 : ∃ z, W j z = 0) (hj : (univ.filter fun x => W j x = 0).card ≤ 2)
    (π β : Equiv.Perm (Fin 6)) (U V : Fin 6 → Finset (Fin 6))
    (hrest : ∀ c x, x ∈ U c ∪ V c → x ≠ π c ∧ x ≠ π (c + 1))
    (hagree : ∀ c, c ≠ 5 → W (β c) (π c) = W (β c) (π (c + 1)))
    (hpar : ∀ c, c ≠ 5 → ∀ u ∈ U c, ∀ v ∈ V c, W (β c) u + W (β c) v = 1 + W (β c) (π c))
    (hcover : ∀ c x, x ∈ U c ∪ V c ∨ x = π c ∨ x = π (c + 1)) :
    ∃ σ, slotSet U V σ = ∅ := by
  by_cases h : β.symm i = 5
  · have hj5 : β.symm j ≠ 5 := fun h' => hij (β.symm.injective (h.trans h'.symm))
    refine exists_empty_slot_of_heavy_column π β U V hrest hagree hpar hcover (β.symm j) hj5
      ?_ ?_
    · simpa using hj0
    · simpa using hj
  · refine exists_empty_slot_of_heavy_column π β U V hrest hagree hpar hcover (β.symm i) h ?_ ?_
    · simpa using hi0
    · simpa using hi

/-- **A full point blocks covering slots**: if a point `x` lies in the support of every row, every
row has a zero and no row reads `1` exactly on `{x, y}`, every cyclic order `π`, order `β` and
covering slot choice passing the parities has an empty slot. -/
theorem exists_empty_slot_of_full_point {W : Fin 6 → Fin 6 → ZMod 2} (x : Fin 6)
    (hx : ∀ i, W i x = 1) (hJ : ∀ i, ∃ z, W i z = 0)
    (hpair : ∀ i y, y ≠ x → W i y = 1 → ∃ z, z ≠ x ∧ z ≠ y ∧ W i z = 1)
    (π β : Equiv.Perm (Fin 6)) (U V : Fin 6 → Finset (Fin 6))
    (hrest : ∀ c x, x ∈ U c ∪ V c → x ≠ π c ∧ x ≠ π (c + 1))
    (hagree : ∀ c, c ≠ 5 → W (β c) (π c) = W (β c) (π (c + 1)))
    (hpar : ∀ c, c ≠ 5 → ∀ u ∈ U c, ∀ v ∈ V c, W (β c) u + W (β c) v = 1 + W (β c) (π c))
    (hcover : ∀ c x, x ∈ U c ∪ V c ∨ x = π c ∨ x = π (c + 1)) :
    ∃ σ, slotSet U V σ = ∅ := by
  have hsucc : ∀ d : Fin 6, d ≠ d + 1 := by decide
  have hcol : ∃ c : Fin 6, c ≠ 5 ∧ (π c = x ∨ π (c + 1) = x) := by
    by_cases hk : π.symm x = 5
    · refine ⟨4, by decide, Or.inr ?_⟩
      have h45 : (4 : Fin 6) + 1 = 5 := by decide
      rw [h45, ← hk, Equiv.apply_symm_apply]
    · exact ⟨π.symm x, hk, Or.inl (Equiv.apply_symm_apply π x)⟩
  obtain ⟨c, hc, hxc⟩ := hcol
  refine exists_empty_slot_of_not_nonempty U V c ?_
  rintro ⟨hU, hV⟩
  have hab : π c ≠ π (c + 1) := fun h => hsucc c (π.injective h)
  have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hwa : W (β c) (π c) = 1 := by
    rcases hxc with h | h
    · rw [h]
      exact hx _
    · rw [hagree c hc, h]
      exact hx _
  rcases mixed_or_full_of_cover (W (β c)) (π c) (π (c + 1)) (U c) (V c) (hrest c) (hpar c hc)
      (hcover c) hU hV with ⟨ha, -⟩ | ⟨-, e, he⟩
  · rw [hwa] at ha
    exact h10 ha
  · have hwb : W (β c) (π (c + 1)) = 1 := (hagree c hc).symm.trans hwa
    rcases hval e with h0 | h1
    · obtain ⟨y, hyx, hy1, hrestxy⟩ : ∃ y, y ≠ x ∧ W (β c) y = 1 ∧
          ∀ z, z ≠ x → z ≠ y → z ≠ π c ∧ z ≠ π (c + 1) := by
        rcases hxc with h | h
        · refine ⟨π (c + 1), fun e' => hab (h.trans e'.symm), hwb, fun z hzx hzy => ?_⟩
          exact ⟨fun e' => hzx (e'.trans h), hzy⟩
        · refine ⟨π c, fun e' => hab (e'.trans h.symm), hwa, fun z hzx hzy => ?_⟩
          exact ⟨hzy, fun e' => hzx (e'.trans h)⟩
      obtain ⟨z, hzx, hzy, hz1⟩ := hpair (β c) y hyx hy1
      have hz0 := (he z (hrestxy z hzx hzy).1 (hrestxy z hzx hzy).2).trans h0
      rw [hz1] at hz0
      exact h10 hz0
    · obtain ⟨z, hz⟩ := hJ (β c)
      have hza : z ≠ π c := fun h => by
        rw [h, hwa] at hz
        exact h10 hz
      have hzb : z ≠ π (c + 1) := fun h => by
        rw [h, hwb] at hz
        exact h10 hz
      have := (he z hza hzb).trans h1
      rw [hz] at this
      exact h10 this.symm

/-- **An empty slot breaks the home inequality at `Y = ∅`.** -/
theorem not_slotHome_small_of_empty_slot (U V : Fin 6 → Finset (Fin 6))
    (h : ∃ σ, slotSet U V σ = ∅) :
    ¬ ∀ Y : Finset (Fin 6), Y.card ≤ 2 →
      (univ.filter fun σ => slotSet U V σ ⊆ Y).card ≤ 2 * Y.card := by
  intro hsmall
  obtain ⟨σ, hσ⟩ := h
  have h0 := hsmall ∅ (by simp)
  have hmem : σ ∈ univ.filter fun σ => slotSet U V σ ⊆ (∅ : Finset (Fin 6)) := by
    rw [mem_filter]
    exact ⟨mem_univ _, by simp [hσ]⟩
  have hpos := card_pos.2 ⟨σ, hmem⟩
  rw [card_empty, mul_zero] at h0
  omega

/-- The index cycle form of `(e, e, J - I, J - I, J - I)` on the order `0, ..., 5`: vectors
`J - e_2, J - e_3, J - e_4, J - e_5, J - e_1, J - e_0`, index pairs `34, 45, 50, 01, 23, 12`
(one `6`-cycle) (decide sites). -/
def complementBasisIndexCycle :
    ComplementTwiceIndexCycle (complementBasis : Fin 6 → Fin 6 → ZMod 2) where
  π := Equiv.refl _
  s := ⟨![3, 4, 5, 0, 2, 1], ![3, 5, 4, 0, 1, 2], by decide, by decide⟩
  t := ⟨![4, 5, 0, 1, 3, 2], ![2, 3, 5, 4, 0, 1], by decide, by decide⟩
  β := ⟨![2, 3, 4, 5, 1, 0], ![5, 4, 0, 1, 2, 3], by decide, by decide⟩
  nodup := by decide
  agree := by decide
  odd := by decide
  split := by decide

/-- `J - I` has an index pair system. -/
theorem nonempty_indexPairSystem_complementBasis :
    Nonempty (IndexPairSystem (complementBasis : Fin 6 → Fin 6 → ZMod 2)) :=
  ⟨complementBasisIndexCycle.toIndexPairSystem⟩

/-- **Covering slots fail on `J - I`** for every `π, β`: two of its rows are heavy (decide
sites: the zeros of rows `0` and `1`). -/
theorem complementBasis_cover_slots_fail (π β : Equiv.Perm (Fin 6))
    (U V : Fin 6 → Finset (Fin 6))
    (hrest : ∀ c x, x ∈ U c ∪ V c → x ≠ π c ∧ x ≠ π (c + 1))
    (hagree : ∀ c, c ≠ 5 → (complementBasis (β c) : Fin 6 → ZMod 2) (π c) =
      complementBasis (β c) (π (c + 1)))
    (hpar : ∀ c, c ≠ 5 → ∀ u ∈ U c, ∀ v ∈ V c,
      (complementBasis (β c) : Fin 6 → ZMod 2) u + complementBasis (β c) v =
        1 + complementBasis (β c) (π c))
    (hcover : ∀ c x, x ∈ U c ∪ V c ∨ x = π c ∨ x = π (c + 1)) :
    ¬ ∀ Y : Finset (Fin 6), Y.card ≤ 2 →
      (univ.filter fun σ => slotSet U V σ ⊆ Y).card ≤ 2 * Y.card :=
  not_slotHome_small_of_empty_slot U V
    (exists_empty_slot_of_two_heavy (W := complementBasis) 0 1 (by decide) (by decide)
      (by decide) (by decide) (by decide) π β U V hrest hagree hpar hcover)

/-- The basis `(e_0, e_0 + e_1 + e_2, e_0 + e_2 + e_3, e_0 + e_3 + e_4, e_0 + e_4 + e_5,
e_0 + e_1 + e_2 + e_3)`: the point `0` lies in every support, no row is `J` or `e_0 + e_y`. -/
def fullPointBasis : Fin 6 → Fin 6 → ZMod 2 :=
  ![![1, 0, 0, 0, 0, 0], ![1, 1, 1, 0, 0, 0], ![1, 0, 1, 1, 0, 0], ![1, 0, 0, 1, 1, 0],
    ![1, 0, 0, 0, 1, 1], ![1, 1, 1, 1, 0, 0]]

/-- `fullPointBasis` is a basis: the coordinates `5, 4`, then `2` minus `1`, then `3, 1, 0` of a
dependence give its coefficients one by one. -/
theorem fullPointBasis_linearIndependent : LinearIndependent (ZMod 2) fullPointBasis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ j, ∑ k, g k * fullPointBasis k j = 0 := fun j => by
    simpa [Finset.sum_apply] using congrFun hg j
  have e0 : g 0 + g 1 + g 2 + g 3 + g 4 + g 5 = 0 := by
    simpa [Fin.sum_univ_six, fullPointBasis] using ev 0
  have e1 : g 1 + g 5 = 0 := by simpa [Fin.sum_univ_six, fullPointBasis] using ev 1
  have e2 : g 1 + g 2 + g 5 = 0 := by simpa [Fin.sum_univ_six, fullPointBasis] using ev 2
  have e3 : g 2 + g 3 + g 5 = 0 := by simpa [Fin.sum_univ_six, fullPointBasis] using ev 3
  have e4 : g 3 + g 4 = 0 := by simpa [Fin.sum_univ_six, fullPointBasis] using ev 4
  have g4 : g 4 = 0 := by simpa [Fin.sum_univ_six, fullPointBasis] using ev 5
  have g3 : g 3 = 0 := by linear_combination e4 - g4
  have g2 : g 2 = 0 := by linear_combination e2 - e1
  have g5 : g 5 = 0 := by linear_combination e3 - g2 - g3
  have g1 : g 1 = 0 := by linear_combination e1 - g5
  have g0 : g 0 = 0 := by linear_combination e0 - g1 - g2 - g3 - g4 - g5
  intro k
  fin_cases k
  exacts [g0, g1, g2, g3, g4, g5]

/-- The index cycle form of `(e, e, J - I, J - I, fullPointBasis)` on the order `0, ..., 5`:
vectors `e_0 + e_1 + e_2 + e_3, e_0 + e_3 + e_4, e_0 + e_4 + e_5, e_0 + e_1 + e_2, e_0 + e_2 + e_3,
e_0`, index pairs `23, 05, 14, 05, 12, 34`; column `0` reads `1` on its rest pair and its pair lies
inside its ones (decide sites). -/
def fullPointIndexCycle : ComplementTwiceIndexCycle fullPointBasis where
  π := Equiv.refl _
  s := ⟨![2, 0, 4, 5, 1, 3], ![1, 4, 0, 5, 2, 3], by decide, by decide⟩
  t := ⟨![3, 5, 1, 0, 2, 4], ![3, 2, 4, 0, 5, 1], by decide, by decide⟩
  β := ⟨![5, 3, 4, 1, 2, 0], ![5, 3, 4, 1, 2, 0], by decide, by decide⟩
  nodup := by decide
  agree := by decide
  odd := by decide
  split := by decide

/-- `fullPointBasis` has an index pair system. -/
theorem nonempty_indexPairSystem_fullPointBasis : Nonempty (IndexPairSystem fullPointBasis) :=
  ⟨fullPointIndexCycle.toIndexPairSystem⟩

/-- **Covering slots fail on `fullPointBasis`** for every `π, β`: the point `0` is full (decide
sites: the row facts of the fixed basis). -/
theorem fullPointBasis_cover_slots_fail (π β : Equiv.Perm (Fin 6))
    (U V : Fin 6 → Finset (Fin 6))
    (hrest : ∀ c x, x ∈ U c ∪ V c → x ≠ π c ∧ x ≠ π (c + 1))
    (hagree : ∀ c, c ≠ 5 → fullPointBasis (β c) (π c) = fullPointBasis (β c) (π (c + 1)))
    (hpar : ∀ c, c ≠ 5 → ∀ u ∈ U c, ∀ v ∈ V c,
      fullPointBasis (β c) u + fullPointBasis (β c) v = 1 + fullPointBasis (β c) (π c))
    (hcover : ∀ c x, x ∈ U c ∪ V c ∨ x = π c ∨ x = π (c + 1)) :
    ¬ ∀ Y : Finset (Fin 6), Y.card ≤ 2 →
      (univ.filter fun σ => slotSet U V σ ⊆ Y).card ≤ 2 * Y.card :=
  not_slotHome_small_of_empty_slot U V
    (exists_empty_slot_of_full_point (W := fullPointBasis) 0 (by decide) (by decide)
      (by decide) π β U V hrest hagree hpar hcover)

/-- **Covering slots do not decide index pair systems**: there is a basis with an index pair system
on which every cyclic order `π`, order `β` and covering slot choice passing the parities violates
the home inequality at some `|Y| ≤ 2`. -/
theorem exists_basis_cover_slots_fail_indexPairSystem :
    ∃ W : Fin 6 → Fin 6 → ZMod 2, LinearIndependent (ZMod 2) W ∧ Nonempty (IndexPairSystem W) ∧
      ∀ (π β : Equiv.Perm (Fin 6)) (U V : Fin 6 → Finset (Fin 6)),
        (∀ c x, x ∈ U c ∪ V c → x ≠ π c ∧ x ≠ π (c + 1)) →
        (∀ c, c ≠ 5 → W (β c) (π c) = W (β c) (π (c + 1))) →
        (∀ c, c ≠ 5 → ∀ u ∈ U c, ∀ v ∈ V c, W (β c) u + W (β c) v = 1 + W (β c) (π c)) →
        (∀ c x, x ∈ U c ∪ V c ∨ x = π c ∨ x = π (c + 1)) →
        ¬ ∀ Y : Finset (Fin 6), Y.card ≤ 2 →
          (univ.filter fun σ => slotSet U V σ ⊆ Y).card ≤ 2 * Y.card :=
  ⟨complementBasis, linearIndependent_complementBasis (by decide),
    nonempty_indexPairSystem_complementBasis,
    fun π β U V hrest hagree hpar hcover =>
      complementBasis_cover_slots_fail π β U V hrest hagree hpar hcover⟩

end RotaBinary

import RotaBinary.IndexPairSystem

/-!
# Covering slots and the home inequality

The home inequality of `nonempty_indexPairSystem_of_slots` asks, for every point set `Y`, that at
most `2 |Y|` of the twelve slot sets `slotSet U V σ` lie inside `Y`.

**Count of a column** (`card_slotHome_le_six_add_card_both`): a column contributes at most one
slot set inside `Y` unless both of its slot sets lie inside `Y`, so the count is at most `6`
plus the number of columns with both slot sets inside `Y`.

**Covering slots** (`∀ c x, x ∈ U c ∪ V c ∨ x = π c ∨ x = π (c + 1)`): the slot sets of a column
cover the four points off its rest pair. A column with both slot sets inside `Y` then has every
point outside `Y` on its rest pair: no column does when `|Y| = 3`, and at most the two columns
`π⁻¹ x - 1`, `π⁻¹ x` do when `x ∉ Y`. Hence the home inequality holds at every `Y` with
`3 ≤ |Y|` (`card_slotHome_le_of_cover_of_three_le`), and covering slots need it only at `|Y| ≤ 2`
(`slotHome_of_cover_of_small`, `nonempty_indexPairSystem_of_cover_slots`).
-/

set_option autoImplicit false

namespace RotaBinary

open Finset

/-- **Count of a column**: at most `6` slot sets inside `Y`, plus one for every column with
both slot sets inside `Y`. -/
theorem card_slotHome_le_six_add_card_both (U V : Fin 6 → Finset (Fin 6)) (Y : Finset (Fin 6)) :
    (univ.filter fun σ => slotSet U V σ ⊆ Y).card ≤
      6 + (univ.filter fun c => U c ⊆ Y ∧ V c ⊆ Y).card := by
  have key : ∀ c : Fin 6, ((if U c ⊆ Y then 1 else 0) + (if V c ⊆ Y then 1 else 0) : ℕ) ≤
      1 + (if U c ⊆ Y ∧ V c ⊆ Y then 1 else 0) := by
    intro c
    by_cases hU : U c ⊆ Y <;> by_cases hV : V c ⊆ Y <;> simp [hU, hV]
  have hL : (univ.filter fun σ => slotSet U V σ ⊆ Y).card =
      ∑ c : Fin 6, ((if U c ⊆ Y then 1 else 0) + (if V c ⊆ Y then 1 else 0)) := by
    rw [card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    rw [Fin.sum_univ_two]
    simp [slotSet]
  have hR : (univ.filter fun c => U c ⊆ Y ∧ V c ⊆ Y).card =
      ∑ c : Fin 6, (if U c ⊆ Y ∧ V c ⊆ Y then 1 else 0) := card_filter _ _
  rw [hL, hR]
  calc ∑ c : Fin 6, ((if U c ⊆ Y then 1 else 0) + (if V c ⊆ Y then 1 else 0))
      ≤ ∑ c : Fin 6, (1 + if U c ⊆ Y ∧ V c ⊆ Y then 1 else 0) := sum_le_sum fun c _ => key c
    _ = 6 + ∑ c : Fin 6, (if U c ⊆ Y ∧ V c ⊆ Y then 1 else 0) := by
      rw [sum_add_distrib]
      simp

/-- **Covering slots, a missed point**: if the slot sets of every column cover the points off its
rest pair and `x ∉ Y`, at most two columns (`π⁻¹ x` and `π⁻¹ x - 1`) have both slot
sets inside `Y`. -/
theorem card_both_le_two_of_cover (π : Equiv.Perm (Fin 6)) (U V : Fin 6 → Finset (Fin 6))
    (hcover : ∀ c x, x ∈ U c ∪ V c ∨ x = π c ∨ x = π (c + 1)) (Y : Finset (Fin 6)) (x : Fin 6)
    (hx : x ∉ Y) : (univ.filter fun c => U c ⊆ Y ∧ V c ⊆ Y).card ≤ 2 := by
  have hsub : (univ.filter fun c => U c ⊆ Y ∧ V c ⊆ Y) ⊆ {π.symm x, π.symm x - 1} := by
    intro c hc
    rw [mem_filter] at hc
    have hxUV : x ∉ U c ∪ V c := fun h => hx (by
      rcases mem_union.1 h with h | h
      · exact hc.2.1 h
      · exact hc.2.2 h)
    rcases (hcover c x).resolve_left hxUV with h | h <;> simp [h]
  exact (card_le_card hsub).trans card_le_two

/-- **Covering slots, three points**: if the slot sets of every column cover the points off its
rest pair and `|Y| = 3`, no column has both slot sets inside `Y`. -/
theorem both_empty_of_cover_of_card_three (π : Equiv.Perm (Fin 6))
    (U V : Fin 6 → Finset (Fin 6)) (hcover : ∀ c x, x ∈ U c ∪ V c ∨ x = π c ∨ x = π (c + 1))
    (Y : Finset (Fin 6)) (hY : Y.card = 3) :
    (univ.filter fun c => U c ⊆ Y ∧ V c ⊆ Y) = ∅ := by
  rw [filter_eq_empty_iff]
  rintro c - ⟨hUY, hVY⟩
  have hsub : Yᶜ ⊆ {π c, π (c + 1)} := by
    intro x hx
    rw [mem_compl] at hx
    have hxUV : x ∉ U c ∪ V c := fun h => hx (by
      rcases mem_union.1 h with h | h
      · exact hUY h
      · exact hVY h)
    rcases (hcover c x).resolve_left hxUV with h | h <;> simp [h]
  have h1 := card_le_card hsub
  rw [card_compl, Fintype.card_fin, hY] at h1
  have h2 : ({π c, π (c + 1)} : Finset (Fin 6)).card ≤ 2 := card_le_two
  omega

/-- **Covering slots satisfy the home inequality at every `Y` with `3 ≤ |Y|`**: the count is
at most `6` at `|Y| = 3`, at most `8` at `|Y| = 4, 5` and at most `12` at `|Y| = 6`. -/
theorem card_slotHome_le_of_cover_of_three_le (π : Equiv.Perm (Fin 6))
    (U V : Fin 6 → Finset (Fin 6)) (hcover : ∀ c x, x ∈ U c ∪ V c ∨ x = π c ∨ x = π (c + 1))
    (Y : Finset (Fin 6)) (hY : 3 ≤ Y.card) :
    (univ.filter fun σ => slotSet U V σ ⊆ Y).card ≤ 2 * Y.card := by
  have hcount := card_slotHome_le_six_add_card_both U V Y
  rcases Nat.lt_or_ge Y.card 6 with h6 | h6
  · obtain ⟨x, hx⟩ : ∃ x, x ∉ Y := by
      by_contra hall
      have hmem : ∀ x, x ∈ Y := fun x => by_contra fun h => hall ⟨x, h⟩
      rw [eq_univ_of_forall hmem, card_univ, Fintype.card_fin] at h6
      exact lt_irrefl _ h6
    have h2 := card_both_le_two_of_cover π U V hcover Y x hx
    rcases Nat.lt_or_ge Y.card 4 with h4 | h4
    · rw [both_empty_of_cover_of_card_three π U V hcover Y (by omega), card_empty] at hcount
      omega
    · omega
  · have h12 := card_le_univ (univ.filter fun σ => slotSet U V σ ⊆ Y)
    simp only [Fintype.card_prod, Fintype.card_fin] at h12
    omega

/-- **Covering slots need the home inequality only at `|Y| ≤ 2`.** -/
theorem slotHome_of_cover_of_small (π : Equiv.Perm (Fin 6)) (U V : Fin 6 → Finset (Fin 6))
    (hcover : ∀ c x, x ∈ U c ∪ V c ∨ x = π c ∨ x = π (c + 1))
    (hsmall : ∀ Y : Finset (Fin 6), Y.card ≤ 2 →
      (univ.filter fun σ => slotSet U V σ ⊆ Y).card ≤ 2 * Y.card) (Y : Finset (Fin 6)) :
    (univ.filter fun σ => slotSet U V σ ⊆ Y).card ≤ 2 * Y.card := by
  rcases Nat.lt_or_ge Y.card 3 with h | h
  · exact hsmall Y (by omega)
  · exact card_slotHome_le_of_cover_of_three_le π U V hcover Y h

/-- **Slot law for covering slots**: the hypotheses of `nonempty_indexPairSystem_of_slots` with
slot sets covering the points off every rest pair and the home inequality only at `|Y| ≤ 2` give an
index pair system. -/
theorem nonempty_indexPairSystem_of_cover_slots {W : Fin 6 → Fin 6 → ZMod 2}
    (π β : Equiv.Perm (Fin 6)) (U V : Fin 6 → Finset (Fin 6)) (hUV : ∀ c, Disjoint (U c) (V c))
    (hrest : ∀ c x, x ∈ U c ∪ V c → x ≠ π c ∧ x ≠ π (c + 1))
    (hagree : ∀ c, c ≠ 5 → W (β c) (π c) = W (β c) (π (c + 1)))
    (hpar : ∀ c, c ≠ 5 → ∀ u ∈ U c, ∀ v ∈ V c, W (β c) u + W (β c) v = 1 + W (β c) (π c))
    (hsplit : W (β 5) (π 5) ≠ W (β 5) (π 0))
    (hcover : ∀ c x, x ∈ U c ∪ V c ∨ x = π c ∨ x = π (c + 1))
    (hsmall : ∀ Y : Finset (Fin 6), Y.card ≤ 2 →
      (univ.filter fun σ => slotSet U V σ ⊆ Y).card ≤ 2 * Y.card) :
    Nonempty (IndexPairSystem W) :=
  nonempty_indexPairSystem_of_slots π β U V hUV hrest hagree hpar hsplit
    (slotHome_of_cover_of_small π U V hcover hsmall)

end RotaBinary

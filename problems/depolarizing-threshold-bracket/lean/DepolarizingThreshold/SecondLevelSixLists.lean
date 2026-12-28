import DepolarizingThreshold.SecondLevelSixChecker
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/-! The laws of the list checkers of the second-level law on six uses.

A table is a list of keys with integer values; `sumKey k` sums its values at the key `k`. Adding at
a key, adding a scaled table and scaling act on these sums as on functions of the key
(`sumKey_insertKey`, `sumKey_mergeAdd`, `sumKey_scaleTable`). The merge sort permutes its list
(`sortKeys_perm`), so a passing zero check gives the sum zero at every key (`sumKey_of_zeroCheck`).
A search tree in order reads the value of a key (`KeyTree.sumKey_negB`, `KeyTree.sumKey_negP`) and
carries its weighted values (`KeyTree.findW_eq`).
-/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem nat_ble_eq_decide (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rcases Bool.eq_false_or_eq_true (Nat.ble a b) with h | h
  · rw [h, decide_eq_true (Nat.le_of_ble_eq_true h)]
  · rw [h, decide_eq_false (Nat.not_le_of_not_ble_eq_true (by rw [h]; decide))]

theorem nat_blt_eq_decide (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  change Nat.ble (a + 1) b = _
  rw [nat_ble_eq_decide]
  exact decide_eq_decide.mpr Nat.succ_le_iff

theorem nat_beq_eq_decide (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rcases Bool.eq_false_or_eq_true (Nat.beq a b) with h | h
  · rw [h, decide_eq_true (Nat.eq_of_beq_eq_true h)]
  · rw [h, decide_eq_false (Nat.ne_of_beq_eq_false h)]

/-- The sum of the values of a table at a key. -/
def sumKey (k : ℕ) (l : List (ℕ × ℤ)) : ℤ := (l.map fun e => if e.1 = k then e.2 else 0).sum

theorem sumKey_nil (k : ℕ) : sumKey k [] = 0 := rfl

theorem sumKey_cons (k : ℕ) (e : ℕ × ℤ) (l : List (ℕ × ℤ)) :
    sumKey k (e :: l) = (if e.1 = k then e.2 else 0) + sumKey k l := by
  simp only [sumKey, List.map_cons, List.sum_cons]

theorem sumKey_append (k : ℕ) (l l' : List (ℕ × ℤ)) :
    sumKey k (l ++ l') = sumKey k l + sumKey k l' := by
  simp only [sumKey, List.map_append, List.sum_append]

theorem sumKey_perm {l l' : List (ℕ × ℤ)} (h : l.Perm l') (k : ℕ) : sumKey k l = sumKey k l' :=
  (h.map _).sum_eq

theorem sumKey_insertKey (k k' : ℕ) (x : ℤ) (t : List (ℕ × ℤ)) :
    sumKey k (insertKey k' x t) = sumKey k t + if k' = k then x else 0 := by
  induction t with
  | nil => simp [insertKey, sumKey]
  | cons e t ih =>
    obtain ⟨k'', y⟩ := e
    simp only [insertKey, nat_beq_eq_decide, Bool.cond_decide]
    by_cases h1 : k' = k''
    · subst h1
      rw [if_pos rfl, sumKey_cons, sumKey_cons]
      by_cases h2 : k' = k
      · rw [if_pos h2, if_pos h2, if_pos h2]; ring
      · rw [if_neg h2, if_neg h2, if_neg h2]; ring
    · rw [if_neg h1, sumKey_cons, sumKey_cons, ih]
      ring

theorem sumKey_mergeAdd (k : ℕ) (x : ℤ) (t s : List (ℕ × ℤ)) :
    sumKey k (mergeAdd x t s) = sumKey k t + x * sumKey k s := by
  induction s generalizing t with
  | nil => simp [mergeAdd, sumKey_nil]
  | cons e s ih =>
    obtain ⟨k', y⟩ := e
    simp only [mergeAdd, ih, sumKey_insertKey, sumKey_cons]
    split_ifs <;> ring

theorem sumKey_scaleTable (k : ℕ) (c : ℤ) (t : List (ℕ × ℤ)) :
    sumKey k (scaleTable c t) = c * sumKey k t := by
  induction t with
  | nil => simp [scaleTable, sumKey]
  | cons e t ih =>
    have h : scaleTable c (e :: t) = (e.1, c * e.2) :: scaleTable c t := rfl
    rw [h, sumKey_cons, sumKey_cons, ih]
    split_ifs <;> ring

theorem splitAlt_perm {α : Type} (l : List α) : ((splitAlt l).1 ++ (splitAlt l).2).Perm l := by
  induction l with
  | nil => simp [splitAlt]
  | cons a l ih =>
    simp only [splitAlt, List.cons_append]
    exact (List.perm_append_comm.trans ih).cons a

theorem mergeKeys_perm : ∀ (n : ℕ) (l l' : List (ℕ × ℤ)), (mergeKeys n l l').Perm (l ++ l')
  | 0, l, l' => by simp only [mergeKeys]; exact List.Perm.refl _
  | n + 1, [], l' => by simp only [mergeKeys, List.nil_append]; exact List.Perm.refl _
  | n + 1, a :: l, [] => by simp only [mergeKeys, List.append_nil]; exact List.Perm.refl _
  | n + 1, a :: l, b :: l' => by
    simp only [mergeKeys, nat_ble_eq_decide, Bool.cond_decide]
    split_ifs
    · exact (mergeKeys_perm n l (b :: l')).cons a
    · exact ((mergeKeys_perm n (a :: l) l').cons b).trans List.perm_middle.symm

theorem sortKeys_perm : ∀ (n : ℕ) (l : List (ℕ × ℤ)), (sortKeys n l).Perm l
  | 0, l => by simp only [sortKeys]; exact List.Perm.refl _
  | n + 1, [] => by simp only [sortKeys]; exact List.Perm.refl _
  | n + 1, [a] => by simp only [sortKeys]; exact List.Perm.refl _
  | n + 1, a :: b :: l => by
    change (mergeKeys 1000000 (sortKeys n (splitAlt (a :: b :: l)).1)
      (sortKeys n (splitAlt (a :: b :: l)).2)).Perm _
    exact (mergeKeys_perm _ _ _).trans
      (((sortKeys_perm n _).append (sortKeys_perm n _)).trans (splitAlt_perm _))

theorem zeroRuns_sound : ∀ (c : ℕ) (s : ℤ) (l : List (ℕ × ℤ)), zeroRuns c s l = true →
    ∀ k, (if c = k then s else 0) + sumKey k l = 0
  | c, s, [], h, k => by
    simp only [zeroRuns, beq_iff_eq] at h
    simp [h, sumKey_nil]
  | c, s, e :: l, h, k => by
    simp only [zeroRuns, nat_beq_eq_decide, Bool.cond_decide] at h
    split_ifs at h with he
    · have ih := zeroRuns_sound c (s + e.2) l h k
      rw [sumKey_cons, he]
      split_ifs at ih ⊢ <;> omega
    · rw [Bool.and_eq_true, beq_iff_eq] at h
      have ih := zeroRuns_sound e.1 e.2 l h.2 k
      rw [sumKey_cons, h.1]
      split_ifs at ih ⊢ <;> omega

/-- A passing zero check: the sums of the list vanish at every key. -/
theorem sumKey_of_zeroCheck {l : List (ℕ × ℤ)} (h : zeroCheck l = true) (k : ℕ) :
    sumKey k l = 0 := by
  have h' := zeroRuns_sound 0 0 _ h k
  rw [sumKey_perm (sortKeys_perm 20 l)] at h'
  simpa using h'

namespace KeyTree

theorem searchOk_node {l r : KeyTree} {lo hi k : ℕ} {b w p : ℤ} :
    (node l k b w p r).searchOk lo hi = true ↔ lo ≤ k ∧ k < hi ∧ w = (stabDigits 14 k : ℤ) * b ∧
      l.searchOk lo k = true ∧ r.searchOk (k + 1) hi = true := by
  simp only [searchOk, Bool.and_eq_true, nat_ble_eq_decide, nat_blt_eq_decide,
    decide_eq_true_eq, beq_iff_eq, and_assoc]

theorem findB_node (l r : KeyTree) (k k' : ℕ) (b w p : ℤ) :
    (node l k' b w p r).findB k =
      if k < k' then l.findB k else if k' < k then r.findB k else b := by
  simp only [findB, nat_blt_eq_decide, Bool.cond_decide]

theorem findW_node (l r : KeyTree) (k k' : ℕ) (b w p : ℤ) :
    (node l k' b w p r).findW k =
      if k < k' then l.findW k else if k' < k then r.findW k else w := by
  simp only [findW, nat_blt_eq_decide, Bool.cond_decide]

theorem findP_node (l r : KeyTree) (k k' : ℕ) (b w p : ℤ) :
    (node l k' b w p r).findP k =
      if k < k' then l.findP k else if k' < k then r.findP k else p := by
  simp only [findP, nat_blt_eq_decide, Bool.cond_decide]

theorem findB_out : ∀ (t : KeyTree) {lo hi k : ℕ}, t.searchOk lo hi = true → (k < lo ∨ hi ≤ k) →
    t.findB k = 0
  | leaf, _, _, _, _, _ => rfl
  | node l k0 b w p r, lo, hi, k, h, hk => by
    obtain ⟨h1, h2, -, hl, hr⟩ := searchOk_node.mp h
    rw [findB_node]
    split_ifs with c1 c2
    · exact findB_out l hl (by omega)
    · exact findB_out r hr (by omega)
    · omega

theorem findP_out : ∀ (t : KeyTree) {lo hi k : ℕ}, t.searchOk lo hi = true → (k < lo ∨ hi ≤ k) →
    t.findP k = 0
  | leaf, _, _, _, _, _ => rfl
  | node l k0 b w p r, lo, hi, k, h, hk => by
    obtain ⟨h1, h2, -, hl, hr⟩ := searchOk_node.mp h
    rw [findP_node]
    split_ifs with c1 c2
    · exact findP_out l hl (by omega)
    · exact findP_out r hr (by omega)
    · omega

/-- A search tree in order carries the weighted values `stab * vB`. -/
theorem findW_eq : ∀ (t : KeyTree) {lo hi : ℕ}, t.searchOk lo hi = true → ∀ k,
    t.findW k = (stabDigits 14 k : ℤ) * t.findB k
  | leaf, _, _, _, _ => by simp [findW, findB]
  | node l k0 b w p r, lo, hi, h, k => by
    obtain ⟨-, -, hw, hl, hr⟩ := searchOk_node.mp h
    rw [findW_node, findB_node]
    split_ifs with c1 c2
    · exact findW_eq l hl k
    · exact findW_eq r hr k
    · have : k = k0 := by omega
      rw [hw, this]

/-- The negated values of frame B of a search tree in order, at the keys of `[a, b)`. -/
theorem sumKey_negB : ∀ (t : KeyTree) {lo hi : ℕ}, t.searchOk lo hi = true → ∀ (a b k : ℕ),
    sumKey k (t.negB a b) = if a ≤ k ∧ k < b then -t.findB k else 0
  | leaf, _, _, _, a, b, k => by simp [negB, findB, sumKey_nil]
  | node l k0 b0 w p r, lo, hi, h, a, b, k => by
    obtain ⟨h1, h2, -, hl, hr⟩ := searchOk_node.mp h
    simp only [negB, nat_ble_eq_decide, nat_blt_eq_decide, ← Bool.decide_and, Bool.cond_decide,
      sumKey_append, sumKey_negB l hl, sumKey_negB r hr, findB_node]
    rcases lt_trichotomy k k0 with c | c | c
    · rw [findB_out r hr (Or.inl (by omega))]
      split_ifs <;> simp_all [sumKey_cons, sumKey_nil] <;> omega
    · subst c
      rw [findB_out l hl (Or.inr le_rfl), findB_out r hr (Or.inl (Nat.lt_succ_self _))]
      split_ifs <;> simp_all [sumKey_cons, sumKey_nil]
    · rw [findB_out l hl (Or.inr c.le)]
      split_ifs <;> simp_all [sumKey_cons, sumKey_nil] <;> omega

/-- The negated values of frame P of a search tree in order, at the keys of `[a, b)`. -/
theorem sumKey_negP : ∀ (t : KeyTree) {lo hi : ℕ}, t.searchOk lo hi = true → ∀ (a b k : ℕ),
    sumKey k (t.negP a b) = if a ≤ k ∧ k < b then -t.findP k else 0
  | leaf, _, _, _, a, b, k => by simp [negP, findP, sumKey_nil]
  | node l k0 b0 w p r, lo, hi, h, a, b, k => by
    obtain ⟨h1, h2, -, hl, hr⟩ := searchOk_node.mp h
    simp only [negP, nat_ble_eq_decide, nat_blt_eq_decide, ← Bool.decide_and, Bool.cond_decide,
      sumKey_append, sumKey_negP l hl, sumKey_negP r hr, findP_node]
    rcases lt_trichotomy k k0 with c | c | c
    · rw [findP_out r hr (Or.inl (by omega))]
      split_ifs <;> simp_all [sumKey_cons, sumKey_nil] <;> omega
    · subst c
      rw [findP_out l hl (Or.inr le_rfl), findP_out r hr (Or.inl (Nat.lt_succ_self _))]
      split_ifs <;> simp_all [sumKey_cons, sumKey_nil]
    · rw [findP_out l hl (Or.inr c.le)]
      split_ifs <;> simp_all [sumKey_cons, sumKey_nil] <;> omega

end KeyTree

end DepolarizingThreshold

import DepolarizingThreshold.SecondLevelBaseKey
import DepolarizingThreshold.SecondLevelSixOrbit

/-! The orbit law of the tables of the second-level law on `m` uses, keys in base `b`.

The key of a pair of state strings is the key of the label string with these rows and columns
(`pairKeysW_label`), and every pair with a key is such a pair (`exists_label_of_pairKeysW`). The
tables of a pair of columns are the sums of the products of the coefficients by key
(`sumKey_pairTablesW_fst`, `sumKey_pairTablesW_snd`), and for `m < b` the sum over the permutations
of the sites of the products of two columns at a label string `f` is the number of permutations
fixing `f` times the table at the key of `f` (`sum_perm_colVecW`). A search tree in order with the
weighted values of base `b` reads the value of a key (`KeyTree.sumKey_negB_base`,
`KeyTree.sumKey_negP_base`) and carries its weighted values (`KeyTree.findW_eq_base`).
-/

set_option autoImplicit false

open Finset

namespace DepolarizingThreshold

theorem stateLabel_label : ∀ l : Fin 14, stateLabel (rowState l) (colState l) = some (l : ℕ) := by
  decide

theorem labelSwapN_eq : ∀ l : Fin 14, labelSwapN l = ((labelSwap l : Fin 14) : ℕ) := by
  decide

theorem stateLabel_some {a c l : ℕ} (h : stateLabel a c = some l) :
    ∃ x : Fin 14, ((rowState x : Fin 6) : ℕ) = a ∧ ((colState x : Fin 6) : ℕ) = c ∧
      (x : ℕ) = l := by
  unfold stateLabel at h
  split at h <;> (try cases h) <;> decide

theorem pairWeightsW_label (w : ℕ → ℕ) : ∀ l : Fin 14,
    pairWeightsW w (rowState l) (colState l) = some (w l, w (labelSwap l)) := by
  intro l
  simp [pairWeightsW, stateLabel_label l, labelSwapN_eq l]

theorem pairWeightsW_some {w : ℕ → ℕ} {a c : ℕ} {p : ℕ × ℕ} (h : pairWeightsW w a c = some p) :
    ∃ l : Fin 14, ((rowState l : Fin 6) : ℕ) = a ∧ ((colState l : Fin 6) : ℕ) = c ∧
      p = (w l, w (labelSwap l)) := by
  unfold pairWeightsW at h
  rcases hs : stateLabel a c with _ | l'
  · rw [hs] at h
    cases h
  · rw [hs] at h
    obtain ⟨x, h1, h2, h3⟩ := stateLabel_some hs
    subst h3
    have h' : (w x, w (labelSwapN x)) = p := Option.some.inj h
    refine ⟨x, h1, h2, ?_⟩
    rw [← h', labelSwapN_eq x]

/-- The keys of the label string with given rows and columns and of its transposition. -/
theorem pairKeysW_label (w : ℕ → ℕ) : ∀ {m : ℕ} (g : Fin m → Fin 14),
    pairKeysW w (stateList fun i => rowState (g i)) (stateList fun i => colState (g i)) =
      some (weightKey w g, weightKey w fun i => labelSwap (g i))
  | 0, g => by simp [stateList, pairKeysW, weightKey]
  | m + 1, g => by
    have ih := pairKeysW_label w (fun i : Fin m => g i.succ)
    simp only [stateList] at ih
    simp only [stateList, List.ofFn_succ, pairKeysW, pairWeightsW_label, ih, weightKey,
      Fin.sum_univ_succ]

/-- Every pair of state strings with a key is the pair of rows and columns of a label string. -/
theorem exists_label_of_pairKeysW (w : ℕ → ℕ) : ∀ (n : ℕ) (s t : List ℕ) (k : ℕ × ℕ),
    s.length = n → pairKeysW w s t = some k → ∃ g : Fin n → Fin 14,
      (stateList fun i => rowState (g i)) = s ∧ (stateList fun i => colState (g i)) = t
  | 0, [], [], _, _, _ => ⟨Fin.elim0, rfl, rfl⟩
  | 0, [], _ :: _, _, _, h => by simp [pairKeysW] at h
  | 0, _ :: _, _, _, hs, _ => by simp at hs
  | _ + 1, [], _, _, hs, _ => by simp at hs
  | _ + 1, _ :: _, [], _, _, h => by simp [pairKeysW] at h
  | n + 1, a :: s, c :: t, k, hs, h => by
    simp only [pairKeysW] at h
    rcases hw : pairWeightsW w a c with _ | x
    · rw [hw] at h
      simp at h
    · rcases hk : pairKeysW w s t with _ | k'
      · rw [hw, hk] at h
        simp at h
      · obtain ⟨l, hl1, hl2, -⟩ := pairWeightsW_some hw
        obtain ⟨g, hg1, hg2⟩ := exists_label_of_pairKeysW w n s t k' (by simpa using hs) hk
        simp only [stateList] at hg1 hg2
        refine ⟨Fin.cons l g, ?_, ?_⟩
        · simp only [stateList, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, hl1, hg1]
        · simp only [stateList, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, hl2, hg2]

theorem pairWeightsW_swap (w : ℕ → ℕ) (a c : ℕ) :
    pairWeightsW w c a = (pairWeightsW w a c).map Prod.swap := by
  rcases hw : pairWeightsW w a c with _ | p
  · rcases hw' : pairWeightsW w c a with _ | p'
    · rfl
    · obtain ⟨l, h1, h2, -⟩ := pairWeightsW_some hw'
      have h := pairWeightsW_label w (labelSwap l)
      rw [rowState_labelSwap, colState_labelSwap, h1, h2] at h
      rw [h] at hw
      cases hw
  · obtain ⟨l, h1, h2, rfl⟩ := pairWeightsW_some hw
    have h := pairWeightsW_label w (labelSwap l)
    rw [rowState_labelSwap, colState_labelSwap, h1, h2, labelSwap_labelSwap] at h
    rw [h]
    rfl

theorem pairKeysW_swap (w : ℕ → ℕ) : ∀ s t : List ℕ,
    pairKeysW w t s = (pairKeysW w s t).map Prod.swap
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: s, c :: t => by
    simp only [pairKeysW, pairWeightsW_swap w a c, pairKeysW_swap w s t]
    rcases pairWeightsW w a c with _ | x <;> rcases pairKeysW w s t with _ | k <;> rfl

/-- The key of a pair of state strings. -/
def pairKeyW (w : ℕ → ℕ) (s t : List ℕ) : Option ℕ := (pairKeysW w s t).map Prod.fst

theorem pairKeysW_snd (w : ℕ → ℕ) (s t : List ℕ) :
    (pairKeysW w s t).map Prod.snd = pairKeyW w t s := by
  rw [pairKeyW, pairKeysW_swap w s t, Option.map_map]
  rfl

/-- The coefficients of a column at the strings whose key with `a` is `k`. -/
def keySumW (w : ℕ → ℕ) (a : List ℕ) (v : SixColumn) (k : ℕ) : ℤ :=
  (v.map fun e => if pairKeyW w a e.1 = some k then e.2 else 0).sum

/-- The coefficients of a column at the strings whose key with `a`, transposed, is `k`. -/
def keySumTW (w : ℕ → ℕ) (a : List ℕ) (v : SixColumn) (k : ℕ) : ℤ :=
  (v.map fun e => if pairKeyW w e.1 a = some k then e.2 else 0).sum

/-- The table of a pair of columns: the products of the coefficients of the pairs of strings with
key `k`. -/
def tabSumW (w : ℕ → ℕ) (c c' : SixColumn) (k : ℕ) : ℤ :=
  (c.map fun e => e.2 * keySumW w e.1 c' k).sum

theorem sumKey_innerTablesW (w : ℕ → ℕ) (a : List ℕ) (k : ℕ) :
    ∀ (t : List (ℕ × ℤ) × List (ℕ × ℤ)) (v : SixColumn),
      sumKey k (innerTablesW w a t v).1 = sumKey k t.1 + keySumW w a v k ∧
        sumKey k (innerTablesW w a t v).2 = sumKey k t.2 + keySumTW w a v k
  | t, [] => by simp [innerTablesW, keySumW, keySumTW]
  | t, (c, y) :: l => by
    have c1 : keySumW w a ((c, y) :: l) k =
        (if pairKeyW w a c = some k then y else 0) + keySumW w a l k := by
      simp [keySumW]
    have c2 : keySumTW w a ((c, y) :: l) k =
        (if pairKeyW w c a = some k then y else 0) + keySumTW w a l k := by
      simp [keySumTW]
    rw [c1, c2]
    rcases hk : pairKeysW w a c with _ | kk
    · have e1 : pairKeyW w a c = none := by rw [pairKeyW, hk]; rfl
      have e2 : pairKeyW w c a = none := by rw [← pairKeysW_snd, hk]; rfl
      have h : innerTablesW w a t ((c, y) :: l) = innerTablesW w a t l := by
        simp only [innerTablesW, hk]
      rw [h, e1, e2]
      obtain ⟨h1, h2⟩ := sumKey_innerTablesW w a k t l
      simp only [reduceCtorEq, if_false, zero_add]
      exact ⟨h1, h2⟩
    · have e1 : pairKeyW w a c = some kk.1 := by rw [pairKeyW, hk]; rfl
      have e2 : pairKeyW w c a = some kk.2 := by rw [← pairKeysW_snd, hk]; rfl
      have h : innerTablesW w a t ((c, y) :: l) =
          innerTablesW w a (insertKey kk.1 y t.1, insertKey kk.2 y t.2) l := by
        simp only [innerTablesW, hk]
      rw [h, e1, e2]
      obtain ⟨h1, h2⟩ :=
        sumKey_innerTablesW w a k (insertKey kk.1 y t.1, insertKey kk.2 y t.2) l
      rw [h1, h2, sumKey_insertKey, sumKey_insertKey]
      simp only [Option.some.injEq]
      constructor <;> ring

theorem sumKey_pairTablesW (w : ℕ → ℕ) (v : SixColumn) (k : ℕ) :
    ∀ (t : List (ℕ × ℤ) × List (ℕ × ℤ)) (c : SixColumn),
      sumKey k (pairTablesW w v t c).1 =
          sumKey k t.1 + (c.map fun e => e.2 * keySumW w e.1 v k).sum ∧
        sumKey k (pairTablesW w v t c).2 =
          sumKey k t.2 + (c.map fun e => e.2 * keySumTW w e.1 v k).sum
  | t, [] => by simp [pairTablesW]
  | t, (a, x) :: l => by
    obtain ⟨i1, i2⟩ := sumKey_innerTablesW w a k ([], []) v
    simp only [sumKey_nil, zero_add] at i1 i2
    obtain ⟨h1, h2⟩ := sumKey_pairTablesW w v k
      (mergeAdd x t.1 (innerTablesW w a ([], []) v).1,
        mergeAdd x t.2 (innerTablesW w a ([], []) v).2) l
    have h : pairTablesW w v t ((a, x) :: l) = pairTablesW w v
        (mergeAdd x t.1 (innerTablesW w a ([], []) v).1,
          mergeAdd x t.2 (innerTablesW w a ([], []) v).2) l := rfl
    rw [h, h1, h2, sumKey_mergeAdd, sumKey_mergeAdd, i1, i2]
    simp only [List.map_cons, List.sum_cons]
    constructor <;> ring

theorem tabSumW_swap (w : ℕ → ℕ) (c v : SixColumn) (k : ℕ) :
    (c.map fun e => e.2 * keySumTW w e.1 v k).sum = tabSumW w v c k := by
  simp only [tabSumW, keySumW, keySumTW, ← List.sum_map_mul_left]
  rw [list_sum_comm]
  congr 1
  refine List.map_congr_left fun e' _ => ?_
  congr 1
  refine List.map_congr_left fun e _ => ?_
  split_ifs <;> ring

/-- The tables of a pair of columns. -/
theorem sumKey_pairTablesW_fst (w : ℕ → ℕ) (c v : SixColumn) (k : ℕ) :
    sumKey k (pairTablesW w v ([], []) c).1 = tabSumW w c v k := by
  rw [(sumKey_pairTablesW w v k ([], []) c).1, sumKey_nil, zero_add]
  rfl

/-- The tables of a pair of columns, transposed. -/
theorem sumKey_pairTablesW_snd (w : ℕ → ℕ) (c v : SixColumn) (k : ℕ) :
    sumKey k (pairTablesW w v ([], []) c).2 = tabSumW w v c k := by
  rw [(sumKey_pairTablesW w v k ([], []) c).2, sumKey_nil, zero_add, tabSumW_swap]

/-- The number of permutations of the sites carrying a label string to a pair of state strings. -/
theorem sum_perm_pairW {w : ℕ → ℕ} {b : ℕ} (hw : ∀ l : Fin 14, w l = baseWeight b l) {m : ℕ}
    (hmb : m < b) (f : Fin m → Fin 14) (s t : List ℕ) (hs : s.length = m) :
    ∑ π : Equiv.Perm (Fin m), (if s = stateList (fun i => rowState (f (π i))) ∧
        t = stateList (fun i => colState (f (π i))) then (1 : ℝ) else 0) =
      if pairKeyW w s t = some (weightKey w f) then (baseStab b 14 (weightKey w f) : ℝ)
      else 0 := by
  rw [Finset.sum_boole]
  rcases hk : pairKeysW w s t with _ | k
  · have h0 : (univ.filter fun π : Equiv.Perm (Fin m) =>
        s = stateList (fun i => rowState (f (π i))) ∧
          t = stateList (fun i => colState (f (π i)))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro π - ⟨h1, h2⟩
      have h := pairKeysW_label w (fun i => f (π i))
      rw [← h1, ← h2, hk] at h
      cases h
    have e : pairKeyW w s t = none := by rw [pairKeyW, hk]; rfl
    rw [h0, e]
    simp
  · obtain ⟨g, hg1, hg2⟩ := exists_label_of_pairKeysW w m s t k hs hk
    have hkey : pairKeyW w s t = some (weightKey w g) := by
      rw [← hg1, ← hg2, pairKeyW, pairKeysW_label]
      rfl
    have hfilt : (univ.filter fun π : Equiv.Perm (Fin m) =>
        s = stateList (fun i => rowState (f (π i))) ∧
          t = stateList (fun i => colState (f (π i)))) =
        univ.filter fun π => (fun i => f (π i)) = g := by
      ext π
      simp only [mem_filter, mem_univ, true_and]
      rw [← hg1, ← hg2]
      constructor
      · rintro ⟨h1, h2⟩
        have e1 := stateList_injective h1
        have e2 := stateList_injective h2
        funext i
        exact (label_ext _ _ (congrFun e1 i) (congrFun e2 i)).symm
      · rintro rfl
        exact ⟨rfl, rfl⟩
    rw [hfilt, card_perm_comp_base hw hmb f g, hkey]
    by_cases hgf : weightKey w g = weightKey w f <;> simp [hgf]

/-- The orbit law: for `m < b` the sum over the permutations of the sites of the products of two
columns at a label string is the number of permutations fixing the string times the table at its
key. -/
theorem sum_perm_colVecW {w : ℕ → ℕ} {b : ℕ} (hw : ∀ l : Fin 14, w l = baseWeight b l) {m : ℕ}
    (hmb : m < b) (f : Fin m → Fin 14) (c c' : SixColumn) (hc : ∀ e ∈ c, e.1.length = m) :
    ∑ π : Equiv.Perm (Fin m), colVec c (fun i => rowState (f (π i))) *
        colVec c' (fun i => colState (f (π i))) =
      (baseStab b 14 (weightKey w f) : ℝ) * (tabSumW w c c' (weightKey w f) : ℝ) := by
  have expand : ∀ π : Equiv.Perm (Fin m), colVec c (fun i => rowState (f (π i))) *
      colVec c' (fun i => colState (f (π i))) =
        (c.map fun e => (c'.map fun e' => ((e.2 : ℝ) * (e'.2 : ℝ)) *
          (if e.1 = stateList (fun i => rowState (f (π i))) ∧
            e'.1 = stateList (fun i => colState (f (π i))) then (1 : ℝ) else 0)).sum).sum := by
    intro π
    rw [colVec, colVec, ← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun e' _ => ?_
    by_cases h1 : e.1 = stateList (fun i => rowState (f (π i))) <;>
      by_cases h2 : e'.1 = stateList (fun i => colState (f (π i))) <;> simp [h1, h2]
  simp only [expand]
  rw [finset_sum_list_sum]
  simp only [finset_sum_list_sum, ← Finset.mul_sum]
  rw [tabSumW, cast_list_sum_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun e he => ?_
  rw [keySumW, Int.cast_mul, cast_list_sum_map, ← List.sum_map_mul_left,
    ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun e' _ => ?_
  rw [sum_perm_pairW hw hmb f e.1 e'.1 (hc e he)]
  split_ifs <;> push_cast <;> ring

namespace KeyTree

theorem searchOkB_node {b : ℕ} {l r : KeyTree} {lo hi k : ℕ} {v x p : ℤ} :
    (node l k v x p r).searchOkB b lo hi = true ↔ lo ≤ k ∧ k < hi ∧
      x = (baseStab b 14 k : ℤ) * v ∧ l.searchOkB b lo k = true ∧
        r.searchOkB b (k + 1) hi = true := by
  simp only [searchOkB, Bool.and_eq_true, nat_ble_eq_decide, nat_blt_eq_decide,
    decide_eq_true_eq, beq_iff_eq, and_assoc]

theorem findB_out_base {b : ℕ} : ∀ (t : KeyTree) {lo hi k : ℕ}, t.searchOkB b lo hi = true →
    (k < lo ∨ hi ≤ k) → t.findB k = 0
  | leaf, _, _, _, _, _ => rfl
  | node l k0 v x p r, lo, hi, k, h, hk => by
    obtain ⟨h1, h2, -, hl, hr⟩ := searchOkB_node.mp h
    rw [findB_node]
    split_ifs with c1 c2
    · exact findB_out_base l hl (by omega)
    · exact findB_out_base r hr (by omega)
    · omega

theorem findP_out_base {b : ℕ} : ∀ (t : KeyTree) {lo hi k : ℕ}, t.searchOkB b lo hi = true →
    (k < lo ∨ hi ≤ k) → t.findP k = 0
  | leaf, _, _, _, _, _ => rfl
  | node l k0 v x p r, lo, hi, k, h, hk => by
    obtain ⟨h1, h2, -, hl, hr⟩ := searchOkB_node.mp h
    rw [findP_node]
    split_ifs with c1 c2
    · exact findP_out_base l hl (by omega)
    · exact findP_out_base r hr (by omega)
    · omega

/-- A search tree in order carries the weighted values `stab * vB`, digits in base `b`. -/
theorem findW_eq_base {b : ℕ} : ∀ (t : KeyTree) {lo hi : ℕ}, t.searchOkB b lo hi = true → ∀ k,
    t.findW k = (baseStab b 14 k : ℤ) * t.findB k
  | leaf, _, _, _, _ => by simp [findW, findB]
  | node l k0 v x p r, lo, hi, h, k => by
    obtain ⟨-, -, hw, hl, hr⟩ := searchOkB_node.mp h
    rw [findW_node, findB_node]
    split_ifs with c1 c2
    · exact findW_eq_base l hl k
    · exact findW_eq_base r hr k
    · have : k = k0 := by omega
      rw [hw, this]

/-- The negated values of frame B of a search tree in order, at the keys of `[a, c)`. -/
theorem sumKey_negB_base {b : ℕ} : ∀ (t : KeyTree) {lo hi : ℕ}, t.searchOkB b lo hi = true →
    ∀ (a c k : ℕ), sumKey k (t.negB a c) = if a ≤ k ∧ k < c then -t.findB k else 0
  | leaf, _, _, _, a, c, k => by simp [negB, findB, sumKey_nil]
  | node l k0 v x p r, lo, hi, h, a, c, k => by
    obtain ⟨h1, h2, -, hl, hr⟩ := searchOkB_node.mp h
    simp only [negB, nat_ble_eq_decide, nat_blt_eq_decide, ← Bool.decide_and, Bool.cond_decide,
      sumKey_append, sumKey_negB_base l hl, sumKey_negB_base r hr, findB_node]
    rcases lt_trichotomy k k0 with e | e | e
    · rw [findB_out_base r hr (Or.inl (by omega))]
      split_ifs <;> simp_all [sumKey_cons, sumKey_nil] <;> omega
    · subst e
      rw [findB_out_base l hl (Or.inr le_rfl), findB_out_base r hr (Or.inl (Nat.lt_succ_self _))]
      split_ifs <;> simp_all [sumKey_cons, sumKey_nil]
    · rw [findB_out_base l hl (Or.inr e.le)]
      split_ifs <;> simp_all [sumKey_cons, sumKey_nil] <;> omega

/-- The negated values of frame P of a search tree in order, at the keys of `[a, c)`. -/
theorem sumKey_negP_base {b : ℕ} : ∀ (t : KeyTree) {lo hi : ℕ}, t.searchOkB b lo hi = true →
    ∀ (a c k : ℕ), sumKey k (t.negP a c) = if a ≤ k ∧ k < c then -t.findP k else 0
  | leaf, _, _, _, a, c, k => by simp [negP, findP, sumKey_nil]
  | node l k0 v x p r, lo, hi, h, a, c, k => by
    obtain ⟨h1, h2, -, hl, hr⟩ := searchOkB_node.mp h
    simp only [negP, nat_ble_eq_decide, nat_blt_eq_decide, ← Bool.decide_and, Bool.cond_decide,
      sumKey_append, sumKey_negP_base l hl, sumKey_negP_base r hr, findP_node]
    rcases lt_trichotomy k k0 with e | e | e
    · rw [findP_out_base r hr (Or.inl (by omega))]
      split_ifs <;> simp_all [sumKey_cons, sumKey_nil] <;> omega
    · subst e
      rw [findP_out_base l hl (Or.inr le_rfl), findP_out_base r hr (Or.inl (Nat.lt_succ_self _))]
      split_ifs <;> simp_all [sumKey_cons, sumKey_nil]
    · rw [findP_out_base l hl (Or.inr e.le)]
      split_ifs <;> simp_all [sumKey_cons, sumKey_nil] <;> omega

end KeyTree

end DepolarizingThreshold

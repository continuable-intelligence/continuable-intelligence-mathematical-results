import DepolarizingThreshold.SecondLevelLaw
import DepolarizingThreshold.SecondLevelSixKey
import DepolarizingThreshold.SecondLevelSixLists
import Mathlib.Algebra.BigOperators.Ring.List

/-! The orbit law of the tables of the second-level law on six uses.

A column `c` of a block is the vector `colVec c` on the state strings. The key of a pair of state
strings is the key of the label string with these rows and columns (`pairKeys_label`), and every
pair with a key is such a pair (`exists_label_of_pairKeys`). The tables of a pair of columns are the
sums of the products of the coefficients by key (`sumKey_pairTables_fst`, `sumKey_pairTables_snd`),
and the sum over the permutations of the sites of the products of two columns at a label string `f`
is the number of permutations fixing `f` times the table at the key of `f` (`sum_perm_colVec`).
-/

set_option autoImplicit false

open Finset

namespace DepolarizingThreshold

/-- The transposition of labels: rows and columns exchanged. -/
def labelSwap : Fin 14 → Fin 14 := ![0, 2, 1, 3, 4, 7, 10, 5, 8, 11, 6, 9, 12, 13]

theorem rowState_labelSwap : ∀ l : Fin 14, rowState (labelSwap l) = colState l := by decide

theorem colState_labelSwap : ∀ l : Fin 14, colState (labelSwap l) = rowState l := by decide

theorem labelSwap_labelSwap : ∀ l : Fin 14, labelSwap (labelSwap l) = l := by decide

theorem label_ext :
    ∀ l l' : Fin 14, rowState l = rowState l' → colState l = colState l' → l = l' := by
  decide

theorem pairWeights_label : ∀ l : Fin 14, pairWeights (rowState l) (colState l) =
    some (labelWeight l, labelWeight (labelSwap l)) := by
  decide +kernel

theorem pairWeights_some {a b : ℕ} {w : ℕ × ℕ} (h : pairWeights a b = some w) :
    ∃ l : Fin 14, ((rowState l : Fin 6) : ℕ) = a ∧ ((colState l : Fin 6) : ℕ) = b ∧
      w = (labelWeight l, labelWeight (labelSwap l)) := by
  unfold pairWeights at h
  split at h <;> (try cases h) <;> decide +kernel

/-- The state string of a function of the sites. -/
def stateList {m : ℕ} (ρ : Fin m → Fin 6) : List ℕ := List.ofFn fun i => (ρ i : ℕ)

theorem stateList_injective {m : ℕ} {ρ ρ' : Fin m → Fin 6} (h : stateList ρ = stateList ρ') :
    ρ = ρ' := by
  have h' := List.ofFn_injective h
  funext i
  exact Fin.ext (congrFun h' i)

/-- The keys of the label string with given rows and columns and of its transposition. -/
theorem pairKeys_label : ∀ {m : ℕ} (g : Fin m → Fin 14),
    pairKeys (stateList fun i => rowState (g i)) (stateList fun i => colState (g i)) =
      some (labelKey g, labelKey fun i => labelSwap (g i))
  | 0, g => by simp [stateList, pairKeys, labelKey]
  | m + 1, g => by
    have ih := pairKeys_label (fun i : Fin m => g i.succ)
    simp only [stateList] at ih
    simp only [stateList, List.ofFn_succ, pairKeys, pairWeights_label, ih, labelKey,
      Fin.sum_univ_succ]

/-- Every pair of state strings with a key is the pair of rows and columns of a label string. -/
theorem exists_label_of_pairKeys : ∀ (n : ℕ) (s t : List ℕ) (k : ℕ × ℕ), s.length = n →
    pairKeys s t = some k → ∃ g : Fin n → Fin 14,
      (stateList fun i => rowState (g i)) = s ∧ (stateList fun i => colState (g i)) = t
  | 0, [], [], _, _, _ => ⟨Fin.elim0, rfl, rfl⟩
  | 0, [], _ :: _, _, _, h => by simp [pairKeys] at h
  | 0, _ :: _, _, _, hs, _ => by simp at hs
  | _ + 1, [], _, _, hs, _ => by simp at hs
  | _ + 1, _ :: _, [], _, _, h => by simp [pairKeys] at h
  | n + 1, a :: s, b :: t, k, hs, h => by
    simp only [pairKeys] at h
    rcases hw : pairWeights a b with _ | w
    · rw [hw] at h
      simp at h
    · rcases hk : pairKeys s t with _ | k'
      · rw [hw, hk] at h
        simp at h
      · obtain ⟨l, hl1, hl2, -⟩ := pairWeights_some hw
        obtain ⟨g, hg1, hg2⟩ := exists_label_of_pairKeys n s t k' (by simpa using hs) hk
        simp only [stateList] at hg1 hg2
        refine ⟨Fin.cons l g, ?_, ?_⟩
        · simp only [stateList, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, hl1, hg1]
        · simp only [stateList, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, hl2, hg2]

theorem pairWeights_swap (a b : ℕ) : pairWeights b a = (pairWeights a b).map Prod.swap := by
  rcases hw : pairWeights a b with _ | w
  · rcases hw' : pairWeights b a with _ | w'
    · rfl
    · obtain ⟨l, h1, h2, -⟩ := pairWeights_some hw'
      have h := pairWeights_label (labelSwap l)
      rw [rowState_labelSwap, colState_labelSwap, h1, h2] at h
      rw [h] at hw
      cases hw
  · obtain ⟨l, h1, h2, rfl⟩ := pairWeights_some hw
    have h := pairWeights_label (labelSwap l)
    rw [rowState_labelSwap, colState_labelSwap, h1, h2, labelSwap_labelSwap] at h
    rw [h]
    rfl

theorem pairKeys_swap : ∀ s t : List ℕ, pairKeys t s = (pairKeys s t).map Prod.swap
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: s, b :: t => by
    simp only [pairKeys, pairWeights_swap a b, pairKeys_swap s t]
    rcases pairWeights a b with _ | w <;> rcases pairKeys s t with _ | k <;> rfl

/-- The key of a pair of state strings. -/
def pairKey (s t : List ℕ) : Option ℕ := (pairKeys s t).map Prod.fst

theorem pairKeys_snd (s t : List ℕ) : (pairKeys s t).map Prod.snd = pairKey t s := by
  rw [pairKey, pairKeys_swap s t, Option.map_map]
  rfl

/-- The coefficients of a column at the strings whose key with `a` is `k`. -/
def keySum (a : List ℕ) (v : SixColumn) (k : ℕ) : ℤ :=
  (v.map fun e => if pairKey a e.1 = some k then e.2 else 0).sum

/-- The coefficients of a column at the strings whose key with `a`, transposed, is `k`. -/
def keySumT (a : List ℕ) (v : SixColumn) (k : ℕ) : ℤ :=
  (v.map fun e => if pairKey e.1 a = some k then e.2 else 0).sum

/-- The table of a pair of columns: the products of the coefficients of the pairs of strings with
key `k`. -/
def tabSum (c c' : SixColumn) (k : ℕ) : ℤ := (c.map fun e => e.2 * keySum e.1 c' k).sum

theorem sumKey_innerTables (a : List ℕ) (k : ℕ) :
    ∀ (t : List (ℕ × ℤ) × List (ℕ × ℤ)) (v : SixColumn),
      sumKey k (innerTables a t v).1 = sumKey k t.1 + keySum a v k ∧
        sumKey k (innerTables a t v).2 = sumKey k t.2 + keySumT a v k
  | t, [] => by simp [innerTables, keySum, keySumT]
  | t, (b, y) :: l => by
    have c1 : keySum a ((b, y) :: l) k =
        (if pairKey a b = some k then y else 0) + keySum a l k := by
      simp [keySum]
    have c2 : keySumT a ((b, y) :: l) k =
        (if pairKey b a = some k then y else 0) + keySumT a l k := by
      simp [keySumT]
    rw [c1, c2]
    rcases hk : pairKeys a b with _ | kk
    · have e1 : pairKey a b = none := by rw [pairKey, hk]; rfl
      have e2 : pairKey b a = none := by rw [← pairKeys_snd, hk]; rfl
      have h : innerTables a t ((b, y) :: l) = innerTables a t l := by
        simp only [innerTables, hk]
      rw [h, e1, e2]
      obtain ⟨h1, h2⟩ := sumKey_innerTables a k t l
      simp only [reduceCtorEq, if_false, zero_add]
      exact ⟨h1, h2⟩
    · have e1 : pairKey a b = some kk.1 := by rw [pairKey, hk]; rfl
      have e2 : pairKey b a = some kk.2 := by rw [← pairKeys_snd, hk]; rfl
      have h : innerTables a t ((b, y) :: l) =
          innerTables a (insertKey kk.1 y t.1, insertKey kk.2 y t.2) l := by
        simp only [innerTables, hk]
      rw [h, e1, e2]
      obtain ⟨h1, h2⟩ := sumKey_innerTables a k (insertKey kk.1 y t.1, insertKey kk.2 y t.2) l
      rw [h1, h2, sumKey_insertKey, sumKey_insertKey]
      simp only [Option.some.injEq]
      constructor <;> ring

theorem sumKey_pairTables (v : SixColumn) (k : ℕ) :
    ∀ (t : List (ℕ × ℤ) × List (ℕ × ℤ)) (c : SixColumn),
      sumKey k (pairTables v t c).1 = sumKey k t.1 + (c.map fun e => e.2 * keySum e.1 v k).sum ∧
        sumKey k (pairTables v t c).2 =
          sumKey k t.2 + (c.map fun e => e.2 * keySumT e.1 v k).sum
  | t, [] => by simp [pairTables]
  | t, (a, x) :: l => by
    obtain ⟨i1, i2⟩ := sumKey_innerTables a k ([], []) v
    simp only [sumKey_nil, zero_add] at i1 i2
    obtain ⟨h1, h2⟩ := sumKey_pairTables v k
      (mergeAdd x t.1 (innerTables a ([], []) v).1, mergeAdd x t.2 (innerTables a ([], []) v).2) l
    have h : pairTables v t ((a, x) :: l) = pairTables v
        (mergeAdd x t.1 (innerTables a ([], []) v).1, mergeAdd x t.2 (innerTables a ([], []) v).2)
          l := rfl
    rw [h, h1, h2, sumKey_mergeAdd, sumKey_mergeAdd, i1, i2]
    simp only [List.map_cons, List.sum_cons]
    constructor <;> ring

theorem list_sum_comm {α β : Type*} (l : List α) (l' : List β) (F : α → β → ℤ) :
    (l.map fun a => (l'.map fun b => F a b).sum).sum =
      (l'.map fun b => (l.map fun a => F a b).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

theorem tabSum_swap (c v : SixColumn) (k : ℕ) :
    (c.map fun e => e.2 * keySumT e.1 v k).sum = tabSum v c k := by
  simp only [tabSum, keySum, keySumT, ← List.sum_map_mul_left]
  rw [list_sum_comm]
  congr 1
  refine List.map_congr_left fun e' _ => ?_
  congr 1
  refine List.map_congr_left fun e _ => ?_
  split_ifs <;> ring

/-- The tables of a pair of columns. -/
theorem sumKey_pairTables_fst (c v : SixColumn) (k : ℕ) :
    sumKey k (pairTables v ([], []) c).1 = tabSum c v k := by
  rw [(sumKey_pairTables v k ([], []) c).1, sumKey_nil, zero_add]
  rfl

/-- The tables of a pair of columns, transposed. -/
theorem sumKey_pairTables_snd (c v : SixColumn) (k : ℕ) :
    sumKey k (pairTables v ([], []) c).2 = tabSum v c k := by
  rw [(sumKey_pairTables v k ([], []) c).2, sumKey_nil, zero_add, tabSum_swap]

/-- The vector of a column on the state strings. -/
def colVec {m : ℕ} (c : SixColumn) (ρ : Fin m → Fin 6) : ℝ :=
  (c.map fun e => if e.1 = stateList ρ then (e.2 : ℝ) else 0).sum

/-- The number of permutations of the sites carrying a label string to a pair of state strings. -/
theorem sum_perm_pair (f : Fin 6 → Fin 14) (s t : List ℕ) (hs : s.length = 6) :
    ∑ π : Equiv.Perm (Fin 6), (if s = stateList (fun i => rowState (f (π i))) ∧
        t = stateList (fun i => colState (f (π i))) then (1 : ℝ) else 0) =
      if pairKey s t = some (labelKey f) then (stabDigits 14 (labelKey f) : ℝ) else 0 := by
  rw [Finset.sum_boole]
  rcases hk : pairKeys s t with _ | k
  · have h0 : (univ.filter fun π : Equiv.Perm (Fin 6) =>
        s = stateList (fun i => rowState (f (π i))) ∧
          t = stateList (fun i => colState (f (π i)))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro π - ⟨h1, h2⟩
      have h := pairKeys_label (fun i => f (π i))
      rw [← h1, ← h2, hk] at h
      cases h
    have e : pairKey s t = none := by rw [pairKey, hk]; rfl
    rw [h0, e]
    simp
  · obtain ⟨g, hg1, hg2⟩ := exists_label_of_pairKeys 6 s t k hs hk
    have hkey : pairKey s t = some (labelKey g) := by
      rw [← hg1, ← hg2, pairKey, pairKeys_label]
      rfl
    have hfilt : (univ.filter fun π : Equiv.Perm (Fin 6) =>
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
    rw [hfilt, card_perm_comp (by norm_num) f g, hkey]
    by_cases hgf : labelKey g = labelKey f <;> simp [hgf]

theorem finset_sum_list_sum {ι α : Type*} (s : Finset ι) (l : List α) (F : ι → α → ℝ) :
    ∑ i ∈ s, (l.map (F i)).sum = (l.map fun a => ∑ i ∈ s, F i a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem cast_list_sum_map {α : Type*} (l : List α) (f : α → ℤ) :
    (((l.map f).sum : ℤ) : ℝ) = (l.map fun a => (f a : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- The orbit law: the sum over the permutations of the sites of the products of two columns at
a label string is the number of permutations fixing the string times the table at its key. -/
theorem sum_perm_colVec (f : Fin 6 → Fin 14) (c c' : SixColumn)
    (hc : ∀ e ∈ c, e.1.length = 6) :
    ∑ π : Equiv.Perm (Fin 6), colVec c (fun i => rowState (f (π i))) *
        colVec c' (fun i => colState (f (π i))) =
      (stabDigits 14 (labelKey f) : ℝ) * (tabSum c c' (labelKey f) : ℝ) := by
  have expand : ∀ π : Equiv.Perm (Fin 6), colVec c (fun i => rowState (f (π i))) *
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
  rw [tabSum, cast_list_sum_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun e he => ?_
  rw [keySum, Int.cast_mul, cast_list_sum_map, ← List.sum_map_mul_left,
    ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun e' _ => ?_
  rw [sum_perm_pair f e.1 e'.1 (hc e he)]
  split_ifs <;> push_cast <;> ring

end DepolarizingThreshold

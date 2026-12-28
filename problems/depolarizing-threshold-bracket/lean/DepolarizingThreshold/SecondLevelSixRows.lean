import DepolarizingThreshold.SecondLevelSixOrbit
import Mathlib.Data.List.OfFn

/-! The rows of the second-level law on six uses.

The keys and weights of `gammaKeys L` are the keys of all label strings `g` with the products `∏_i
gammaB (L i) (g i)` summed by key (`wsum_gammaKeys`). Every nondecreasing label list of length `n`
lies in `monoLists n 0` (`mem_monoLists`), and on the list of a label string the parities, the key,
the digits of the key and the site weight of the checker are those of the string (`rowOk_ofFn`).
-/

set_option autoImplicit false

open Finset

namespace DepolarizingThreshold

/-- A table weighted by a function of its keys. -/
def wsum (φ : ℕ → ℝ) (t : List (ℕ × ℤ)) : ℝ := (t.map fun p => φ p.1 * (p.2 : ℝ)).sum

theorem wsum_cons (φ : ℕ → ℝ) (p : ℕ × ℤ) (t : List (ℕ × ℤ)) :
    wsum φ (p :: t) = φ p.1 * (p.2 : ℝ) + wsum φ t := by
  simp [wsum]

theorem wsum_insertKey (φ : ℕ → ℝ) (k : ℕ) (y : ℤ) (t : List (ℕ × ℤ)) :
    wsum φ (insertKey k y t) = wsum φ t + φ k * y := by
  induction t with
  | nil => simp [insertKey, wsum]
  | cons e t ih =>
    obtain ⟨k', y'⟩ := e
    simp only [insertKey, nat_beq_eq_decide, Bool.cond_decide]
    split_ifs with h
    · subst h
      rw [wsum_cons, wsum_cons]
      push_cast
      ring
    · rw [wsum_cons, wsum_cons, ih]
      ring

theorem wsum_shiftAdd (φ : ℕ → ℝ) (w : ℕ) (x : ℤ) :
    ∀ t s : List (ℕ × ℤ), wsum φ (shiftAdd w x t s) = wsum φ t + x * wsum (fun k => φ (w + k)) s
  | t, [] => by simp [shiftAdd, wsum]
  | t, (k, y) :: s => by
    rw [shiftAdd, wsum_shiftAdd φ w x _ s, wsum_insertKey, wsum_cons]
    push_cast
    ring

theorem wsum_foldl (φ : ℕ → ℝ) (S : List (ℕ × ℤ)) :
    ∀ (R : List (ℕ × ℤ)) (t : List (ℕ × ℤ)),
      wsum φ (R.foldl (fun t e => shiftAdd (labelWeight e.1) e.2 t S) t) =
        wsum φ t + (R.map fun e => (e.2 : ℝ) * wsum (fun k => φ (labelWeight e.1 + k)) S).sum
  | [], t => by simp
  | e :: R, t => by
    rw [List.foldl_cons, wsum_foldl φ S R, wsum_shiftAdd, List.map_cons, List.sum_cons]
    ring

theorem gammaRow_eq : ∀ a : Fin 14, gammaRow a =
    ((List.finRange 14).map fun b : Fin 14 => ((b : ℕ), gammaB a b)).filter fun p => p.2 != 0 := by
  decide +kernel

theorem sum_filter_ne_zero {α : Type*} (l : List (α × ℤ)) (g : α × ℤ → ℝ)
    (hg : ∀ p : α × ℤ, p.2 = 0 → g p = 0) :
    ((l.filter fun p => p.2 != 0).map g).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases h : p.2 = 0
    · rw [List.filter_cons_of_neg (by simp [h]), ih, List.map_cons, List.sum_cons, hg p h, zero_add]
    · rw [List.filter_cons_of_pos (by simp [h]), List.map_cons, List.map_cons, List.sum_cons,
        List.sum_cons, ih]

/-- The rows of `gammaB`. -/
theorem sum_gammaRow (a : Fin 14) (F : ℕ → ℝ) :
    ((gammaRow a).map fun e => (e.2 : ℝ) * F e.1).sum = ∑ b : Fin 14, (gammaB a b : ℝ) * F b := by
  rw [gammaRow_eq, sum_filter_ne_zero _ _ (fun p hp => by simp [hp]), List.map_map,
    Fin.sum_univ_def]
  rfl

/-- The keys of the transfer by `gammaB`: a weighted sum of `gammaKeys` is the sum over all label
strings of the weight at the key times the product of the entries of `gammaB`. -/
theorem wsum_gammaKeys : ∀ (n : ℕ) (f : Fin n → Fin 14) (φ : ℕ → ℝ),
    wsum φ (gammaKeys (List.ofFn fun i => (f i : ℕ))) =
      ∑ g : Fin n → Fin 14, φ (labelKey g) * ∏ i, (gammaB (f i) (g i) : ℝ)
  | 0, f, φ => by simp [gammaKeys, wsum, labelKey]
  | n + 1, f, φ => by
    rw [List.ofFn_succ, gammaKeys, wsum_foldl, wsum, List.map_nil, List.sum_nil, zero_add]
    simp only [wsum_gammaKeys n (fun i => f i.succ)]
    rw [sum_gammaRow (f 0) (fun e => ∑ g : Fin n → Fin 14, φ (labelWeight e + labelKey g) *
      ∏ i, (gammaB (f i.succ) (g i) : ℝ))]
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 14)
      (fun p => φ (labelKey (Fin.cons p.1 p.2 : Fin (n + 1) → Fin 14)) *
        ∏ i, (gammaB (f i) ((Fin.cons p.1 p.2 : Fin (n + 1) → Fin 14) i) : ℝ)) _ (fun p => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [labelKey, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring

/-- Every nondecreasing label list lies in `monoLists`. -/
theorem mem_monoLists : ∀ (n lo : ℕ) (L : List ℕ), L.length = n → L.Pairwise (· ≤ ·) →
    (∀ x ∈ L, lo ≤ x ∧ x < 14) → L ∈ monoLists n lo
  | 0, _, [], _, _, _ => by simp [monoLists]
  | 0, _, _ :: _, h, _, _ => by simp at h
  | _ + 1, _, [], h, _, _ => by simp at h
  | n + 1, lo, a :: L, h, hp, hb => by
    simp only [monoLists, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    have ha := hb a (by simp)
    refine ⟨a, ⟨ha.1, by omega⟩, L, ?_, rfl⟩
    rw [List.pairwise_cons] at hp
    exact mem_monoLists n a L (by simpa using h) hp.2
      (fun x hx => ⟨hp.1 x hx, (hb x (by simp [hx])).2⟩)

theorem ofFn_mem_monoLists {m : ℕ} (f : Fin m → Fin 14) (hf : Monotone f) :
    (List.ofFn fun i => (f i : ℕ)) ∈ monoLists m 0 := by
  refine mem_monoLists m 0 _ (by simp) ?_ ?_
  · rw [List.pairwise_ofFn]
    intro i j hij
    exact hf hij.le
  · intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact ⟨Nat.zero_le _, (f i).2⟩

theorem rowParityN_eq : ∀ l : Fin 14, rowParityN l = stateParity (rowState l) := by decide

theorem colParityN_eq : ∀ l : Fin 14, colParityN l = stateParity (colState l) := by decide

theorem wOneN_eq : ∀ l : Fin 14, wOneN l = wOneP l := by decide

theorem wTwoN_eq : ∀ l : Fin 14, wTwoN l = wTwoP l := by decide

theorem wThreeN_eq : ∀ l : Fin 14, wThreeN l = wThreeP l := by decide

theorem listKey_ofFn {m : ℕ} (f : Fin m → Fin 14) :
    listKey (List.ofFn fun i => (f i : ℕ)) = labelKey f := by
  simp [listKey, labelKey, List.sum_ofFn]

theorem frameW_ofFn {m : ℕ} (f : Fin m → Fin 14) :
    frameW (List.ofFn fun i => (f i : ℕ)) = frameWeight f := by
  simp [frameW, frameWeight, List.prod_ofFn, wOneN_eq, wTwoN_eq, wThreeN_eq]

/-- The checker at the list of an even-even label string is the identity of the second-level law
times the common denominators. -/
theorem rowOk_ofFn {m : ℕ} (dP dB : ℤ) (t : KeyTree) (f : Fin m → Fin 14)
    (h1 : ∏ i, stateParity (rowState (f i)) = 1) (h2 : ∏ i, stateParity (colState (f i)) = 1)
    (h : rowOk dP dB t (List.ofFn fun i => (f i : ℕ)) = true) :
    1077383180545806884765625000000000000000000 * (stabDigits 14 (labelKey f) : ℤ) *
          t.findP (labelKey f) * dB +
        3814697265625000000 * dP *
          ((gammaKeys (List.ofFn fun i => (f i : ℕ))).map fun p => t.findW p.1 * p.2).sum =
      720 * frameWeight f * dP * dB := by
  have hr : ((List.ofFn fun i => (f i : ℕ)).map rowParityN).prod = 1 := by
    simp [List.prod_ofFn, rowParityN_eq, h1]
  have hc : ((List.ofFn fun i => (f i : ℕ)).map colParityN).prod = 1 := by
    simp [List.prod_ofFn, colParityN_eq, h2]
  simp only [rowOk, hr, hc, beq_self_eq_true, Bool.and_self, cond_true, beq_iff_eq] at h
  rw [listKey_ofFn, frameW_ofFn] at h
  exact h

end DepolarizingThreshold

import DepolarizingThreshold.SecondLevelSixChecker
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The key law of label strings.

The key of a label string `g : Fin m → Fin 14` is the sum of the key weights of its labels. Each key
weight is `7 ^ l` plus a multiple of `7 ^ 14`, so for `m ≤ 6` the base-7 digits `0..13` of the key
are the counts of the labels (`labelKey_eq`). Hence two strings have equal keys exactly when one is
the other precomposed with a permutation of the sites, and the number of such permutations is the
product of the factorials of the digits of the key (`card_perm_comp`).
-/

set_option autoImplicit false

open Finset

namespace DepolarizingThreshold

/-- The key of a label string. -/
def labelKey {m : ℕ} (g : Fin m → Fin 14) : ℕ := ∑ i, labelWeight (g i)

/-- The number of sites of a string carrying a label. -/
def labelMult {m : ℕ} (g : Fin m → Fin 14) (l : Fin 14) : ℕ :=
  (univ.filter fun i => g i = l).card

/-- The number with base-7 digits `D`. -/
def digitSum (n : ℕ) (D : Fin n → ℕ) : ℕ := ∑ j, D j * 7 ^ (j : ℕ)

theorem digitSum_shift (n : ℕ) (D : Fin (n + 1) → ℕ) (q : ℕ) :
    digitSum (n + 1) D + 7 ^ (n + 1) * q =
      D 0 + 7 * ((digitSum n fun j => D j.succ) + 7 ^ n * q) := by
  simp only [digitSum, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  rw [mul_add, Finset.mul_sum, pow_succ]
  have h : ∀ j : Fin n, D j.succ * 7 ^ ((j : ℕ) + 1) = 7 * (D j.succ * 7 ^ (j : ℕ)) := fun j => by
    ring
  simp only [h]
  ring

/-- The digits below `7 ^ n` are determined by the number. -/
theorem digits_eq : ∀ (n : ℕ) (D D' : Fin n → ℕ), (∀ j, D j < 7) → (∀ j, D' j < 7) →
    ∀ q q' : ℕ, digitSum n D + 7 ^ n * q = digitSum n D' + 7 ^ n * q' → D = D'
  | 0, _, _, _, _, _, _, _ => funext fun j => j.elim0
  | n + 1, D, D', hD, hD', q, q', h => by
    rw [digitSum_shift, digitSum_shift] at h
    have h0 := hD 0
    have h0' := hD' 0
    obtain ⟨e0, e1⟩ : D 0 = D' 0 ∧ (digitSum n fun j => D j.succ) + 7 ^ n * q =
        (digitSum n fun j => D' j.succ) + 7 ^ n * q' := by
      generalize (digitSum n fun j => D j.succ) + 7 ^ n * q = X at h ⊢
      generalize (digitSum n fun j => D' j.succ) + 7 ^ n * q' = X' at h ⊢
      omega
    have e2 := digits_eq n _ _ (fun j => hD j.succ) (fun j => hD' j.succ) q q' e1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact e0
    · exact congrFun e2 j

/-- The product of the factorials of the digits below `7 ^ n`. -/
theorem stabDigits_digitSum : ∀ (n : ℕ) (D : Fin n → ℕ), (∀ j, D j < 7) → ∀ q : ℕ,
    stabDigits n (digitSum n D + 7 ^ n * q) = ∏ j, (D j).factorial
  | 0, _, _, _ => by simp [stabDigits]
  | n + 1, D, hD, q => by
    rw [digitSum_shift, stabDigits]
    have h0 := hD 0
    have hm : (D 0 + 7 * ((digitSum n fun j => D j.succ) + 7 ^ n * q)) % 7 = D 0 := by
      generalize (digitSum n fun j => D j.succ) + 7 ^ n * q = X
      omega
    have hd : (D 0 + 7 * ((digitSum n fun j => D j.succ) + 7 ^ n * q)) / 7 =
        (digitSum n fun j => D j.succ) + 7 ^ n * q := by
      generalize (digitSum n fun j => D j.succ) + 7 ^ n * q = X
      omega
    rw [hm, hd, stabDigits_digitSum n _ (fun j => hD j.succ) q, Fin.prod_univ_succ]

theorem labelWeight_split :
    ∀ l : Fin 14, labelWeight l = 7 ^ (l : ℕ) + 7 ^ 14 * (labelWeight l / 7 ^ 14) := by
  decide +kernel

theorem sum_pow_eq_digitSum {m : ℕ} (g : Fin m → Fin 14) :
    ∑ i, 7 ^ ((g i : Fin 14) : ℕ) = digitSum 14 (labelMult g) := by
  rw [digitSum, ← Finset.sum_fiberwise univ g (fun i => 7 ^ ((g i : Fin 14) : ℕ))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [labelMult, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

theorem labelKey_eq {m : ℕ} (g : Fin m → Fin 14) :
    labelKey g = digitSum 14 (labelMult g) + 7 ^ 14 * ∑ i, labelWeight (g i) / 7 ^ 14 := by
  rw [labelKey, ← sum_pow_eq_digitSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => labelWeight_split (g i)

theorem labelMult_lt {m : ℕ} (hm : m ≤ 6) (g : Fin m → Fin 14) (l : Fin 14) :
    labelMult g l < 7 := by
  have h := Finset.card_filter_le (univ : Finset (Fin m)) (fun i => g i = l)
  rw [Finset.card_univ, Fintype.card_fin] at h
  unfold labelMult
  omega

theorem labelMult_eq_of_labelKey {m : ℕ} (hm : m ≤ 6) {g f : Fin m → Fin 14}
    (h : labelKey g = labelKey f) : labelMult g = labelMult f := by
  rw [labelKey_eq, labelKey_eq] at h
  exact digits_eq 14 _ _ (labelMult_lt hm g) (labelMult_lt hm f) _ _ h

/-- The digits of the key give the product of the factorials of the counts. -/
theorem stabDigits_labelKey {m : ℕ} (hm : m ≤ 6) (f : Fin m → Fin 14) :
    stabDigits 14 (labelKey f) = ∏ l, (labelMult f l).factorial := by
  rw [labelKey_eq]
  exact stabDigits_digitSum 14 _ (labelMult_lt hm f) _

theorem labelKey_comp {m : ℕ} (f : Fin m → Fin 14) (σ : Equiv.Perm (Fin m)) :
    labelKey (fun i => f (σ i)) = labelKey f :=
  Equiv.sum_comp σ fun i => labelWeight (f i)

theorem exists_perm_of_labelMult {m : ℕ} {f g : Fin m → Fin 14}
    (h : labelMult g = labelMult f) : ∃ σ : Equiv.Perm (Fin m), ∀ i, f (σ i) = g i := by
  have e : ∀ c, {a // g a = c} ≃ {b // f b = c} := fun c =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact congrFun h c)
  exact ⟨Equiv.ofFiberEquiv e, fun i => Equiv.ofFiberEquiv_map e i⟩

/-- The number of permutations of the sites carrying `f` to `g`: the product of the factorials of
the digits of the key when the keys agree, and none otherwise. -/
theorem card_perm_comp {m : ℕ} (hm : m ≤ 6) (f g : Fin m → Fin 14) :
    (univ.filter fun π : Equiv.Perm (Fin m) => (fun i => f (π i)) = g).card =
      if labelKey g = labelKey f then stabDigits 14 (labelKey f) else 0 := by
  split_ifs with h
  · obtain ⟨σ, hσ⟩ := exists_perm_of_labelMult (labelMult_eq_of_labelKey hm h)
    rw [← Fintype.card_subtype]
    have e : {π : Equiv.Perm (Fin m) // (fun i => f (π i)) = g} ≃
        {π : Equiv.Perm (Fin m) // f ∘ π = f} :=
      Equiv.subtypeEquiv (Equiv.mulRight σ⁻¹) fun π => by
        constructor
        · intro hπ
          funext i
          have h1 : f (π (σ⁻¹ i)) = g (σ⁻¹ i) := congrFun hπ (σ⁻¹ i)
          have h2 := hσ (σ⁻¹ i)
          have h3 : σ (σ⁻¹ i) = i := Equiv.apply_symm_apply σ i
          rw [h3] at h2
          change f (π (σ⁻¹ i)) = f i
          rw [h1, ← h2]
        · intro hπ
          funext i
          have h1 : f (π (σ⁻¹ (σ i))) = f (σ i) := congrFun hπ (σ i)
          have h3 : σ⁻¹ (σ i) = i := Equiv.symm_apply_apply σ i
          rw [h3] at h1
          change f (π i) = g i
          rw [h1, hσ]
    rw [Fintype.card_congr e, DomMulAct.stabilizer_card, stabDigits_labelKey hm]
    exact Finset.prod_congr rfl fun l _ => by rw [Fintype.card_subtype]; rfl
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hπ
    exact h (by rw [← hπ, labelKey_comp])

end DepolarizingThreshold

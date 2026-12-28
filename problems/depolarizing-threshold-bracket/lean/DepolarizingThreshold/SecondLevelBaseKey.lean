import DepolarizingThreshold.SecondLevelBaseChecker
import DepolarizingThreshold.SecondLevelSixKey

/-! The key law of label strings in base `b`.

The key of a label string `g : Fin m → Fin 14` for key weights `w` is the sum of the weights
of its labels. When `w` is the key weight in base `b` (`b ^ l` plus a multiple of `b ^ 14`) and
`m < b`, the base-`b` digits `0..13` of the key are the counts of the labels (`weightKey_eq`,
`labelMult_lt_base`). Hence two strings have equal keys exactly when one is the other precomposed
with a permutation of the sites, and the number of such permutations is the product of the
factorials of the digits of the key (`card_perm_comp_base`). For `b = 7` and `m ≤ 6` this is the
key law of the six uses.
-/

set_option autoImplicit false

open Finset

namespace DepolarizingThreshold

/-- The key of a label string for key weights `w`. -/
def weightKey (w : ℕ → ℕ) {m : ℕ} (g : Fin m → Fin 14) : ℕ := ∑ i, w (g i)

/-- The number with base-`b` digits `D`. -/
def baseDigitSum (b n : ℕ) (D : Fin n → ℕ) : ℕ := ∑ j, D j * b ^ (j : ℕ)

theorem baseDigitSum_shift (b n : ℕ) (D : Fin (n + 1) → ℕ) (q : ℕ) :
    baseDigitSum b (n + 1) D + b ^ (n + 1) * q =
      D 0 + b * ((baseDigitSum b n fun j => D j.succ) + b ^ n * q) := by
  simp only [baseDigitSum, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  rw [mul_add, Finset.mul_sum, pow_succ]
  have h : ∀ j : Fin n, D j.succ * b ^ ((j : ℕ) + 1) = b * (D j.succ * b ^ (j : ℕ)) := fun j => by
    ring
  simp only [h]
  ring

/-- The digits below `b ^ n` are determined by the number. -/
theorem baseDigits_eq (b : ℕ) (hb : 0 < b) : ∀ (n : ℕ) (D D' : Fin n → ℕ), (∀ j, D j < b) →
    (∀ j, D' j < b) → ∀ q q' : ℕ,
      baseDigitSum b n D + b ^ n * q = baseDigitSum b n D' + b ^ n * q' → D = D'
  | 0, _, _, _, _, _, _, _ => funext fun j => j.elim0
  | n + 1, D, D', hD, hD', q, q', h => by
    rw [baseDigitSum_shift, baseDigitSum_shift] at h
    obtain ⟨e0, e1⟩ : D 0 = D' 0 ∧ (baseDigitSum b n fun j => D j.succ) + b ^ n * q =
        (baseDigitSum b n fun j => D' j.succ) + b ^ n * q' := by
      generalize (baseDigitSum b n fun j => D j.succ) + b ^ n * q = X at h ⊢
      generalize (baseDigitSum b n fun j => D' j.succ) + b ^ n * q' = X' at h ⊢
      have h1 : (D 0 + b * X) % b = (D' 0 + b * X') % b := by rw [h]
      have h2 : (D 0 + b * X) / b = (D' 0 + b * X') / b := by rw [h]
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hD 0),
        Nat.mod_eq_of_lt (hD' 0)] at h1
      rw [Nat.add_mul_div_left _ _ hb, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hD 0),
        Nat.div_eq_of_lt (hD' 0), zero_add, zero_add] at h2
      exact ⟨h1, h2⟩
    have e2 := baseDigits_eq b hb n _ _ (fun j => hD j.succ) (fun j => hD' j.succ) q q' e1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact e0
    · exact congrFun e2 j

/-- The product of the factorials of the digits below `b ^ n`. -/
theorem baseStab_digitSum (b : ℕ) (hb : 0 < b) : ∀ (n : ℕ) (D : Fin n → ℕ), (∀ j, D j < b) →
    ∀ q : ℕ, baseStab b n (baseDigitSum b n D + b ^ n * q) = ∏ j, (D j).factorial
  | 0, _, _, _ => by simp [baseStab]
  | n + 1, D, hD, q => by
    rw [baseDigitSum_shift, baseStab]
    have hm : (D 0 + b * ((baseDigitSum b n fun j => D j.succ) + b ^ n * q)) % b = D 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hD 0)]
    have hd : (D 0 + b * ((baseDigitSum b n fun j => D j.succ) + b ^ n * q)) / b =
        (baseDigitSum b n fun j => D j.succ) + b ^ n * q := by
      rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hD 0), zero_add]
    rw [hm, hd, baseStab_digitSum b hb n _ (fun j => hD j.succ) q, Fin.prod_univ_succ]

theorem baseWeight_split (b l : ℕ) :
    baseWeight b l = b ^ l + b ^ 14 * (spinOneN l + b * spinTwoN l) := by
  unfold baseWeight
  ring

theorem sum_pow_eq_baseDigitSum (b : ℕ) {m : ℕ} (g : Fin m → Fin 14) :
    ∑ i, b ^ ((g i : Fin 14) : ℕ) = baseDigitSum b 14 (labelMult g) := by
  rw [baseDigitSum, ← Finset.sum_fiberwise univ g (fun i => b ^ ((g i : Fin 14) : ℕ))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [labelMult, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

theorem weightKey_eq {w : ℕ → ℕ} {b : ℕ} (hw : ∀ l : Fin 14, w l = baseWeight b l) {m : ℕ}
    (g : Fin m → Fin 14) : weightKey w g = baseDigitSum b 14 (labelMult g) +
      b ^ 14 * ∑ i, (spinOneN (g i) + b * spinTwoN (g i)) := by
  rw [weightKey, ← sum_pow_eq_baseDigitSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hw, baseWeight_split]

theorem labelMult_lt_base {m b : ℕ} (hmb : m < b) (g : Fin m → Fin 14) (l : Fin 14) :
    labelMult g l < b := by
  have h := Finset.card_filter_le (univ : Finset (Fin m)) (fun i => g i = l)
  rw [Finset.card_univ, Fintype.card_fin] at h
  unfold labelMult
  omega

theorem labelMult_eq_of_weightKey {w : ℕ → ℕ} {b : ℕ} (hw : ∀ l : Fin 14, w l = baseWeight b l)
    {m : ℕ} (hmb : m < b) {g f : Fin m → Fin 14} (h : weightKey w g = weightKey w f) :
    labelMult g = labelMult f := by
  rw [weightKey_eq hw, weightKey_eq hw] at h
  exact baseDigits_eq b (by omega) 14 _ _ (labelMult_lt_base hmb g) (labelMult_lt_base hmb f) _ _ h

/-- The digits of the key give the product of the factorials of the counts. -/
theorem baseStab_weightKey {w : ℕ → ℕ} {b : ℕ} (hw : ∀ l : Fin 14, w l = baseWeight b l)
    {m : ℕ} (hmb : m < b) (f : Fin m → Fin 14) :
    baseStab b 14 (weightKey w f) = ∏ l, (labelMult f l).factorial := by
  rw [weightKey_eq hw]
  exact baseStab_digitSum b (by omega) 14 _ (labelMult_lt_base hmb f) _

theorem weightKey_comp (w : ℕ → ℕ) {m : ℕ} (f : Fin m → Fin 14) (σ : Equiv.Perm (Fin m)) :
    weightKey w (fun i => f (σ i)) = weightKey w f :=
  Equiv.sum_comp σ fun i => w (f i)

/-- The number of permutations of the sites carrying `f` to `g`: the product of the factorials of
the base-`b` digits of the key when the keys agree, and none otherwise. -/
theorem card_perm_comp_base {w : ℕ → ℕ} {b : ℕ} (hw : ∀ l : Fin 14, w l = baseWeight b l)
    {m : ℕ} (hmb : m < b) (f g : Fin m → Fin 14) :
    (univ.filter fun π : Equiv.Perm (Fin m) => (fun i => f (π i)) = g).card =
      if weightKey w g = weightKey w f then baseStab b 14 (weightKey w f) else 0 := by
  split_ifs with h
  · obtain ⟨σ, hσ⟩ := exists_perm_of_labelMult (labelMult_eq_of_weightKey hw hmb h)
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
    rw [Fintype.card_congr e, DomMulAct.stabilizer_card, baseStab_weightKey hw hmb]
    exact Finset.prod_congr rfl fun l _ => by rw [Fintype.card_subtype]; rfl
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hπ
    exact h (by rw [← hπ, weightKey_comp])

end DepolarizingThreshold

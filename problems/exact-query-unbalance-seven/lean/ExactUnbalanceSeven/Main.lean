import ExactUnbalanceSeven.Chain
import ExactUnbalanceSeven.Realize
import ExactUnbalanceSeven.Lower

/-! # The exact query complexity of `EXACT^n_{k,k+7}` -/

set_option autoImplicit false

namespace ExactUnbalanceSeven

/-- The signs of an input padded by `c` constant bits. -/
def padSign {n : ℕ} (c : ℕ) (ε : ℝ) (x : Input n) : Fin n ⊕ Fin c → ℝ :=
  Sum.elim (bitSign x) fun _ => ε

theorem sum_bitSign {n : ℕ} (x : Input n) : ∑ i, bitSign x i = (n : ℝ) - 2 * weight x := by
  have h : ∀ i, bitSign x i = 1 - 2 * (if x i = true then (1 : ℝ) else 0) := by
    intro i
    unfold bitSign
    split <;> norm_num
  simp only [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, weight, Finset.sum_boole]
  simp

/-- The upper bound by padding. -/
theorem upper {n k c p : ℕ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hp : 3 ≤ p)
    (hcard : n + c = 2 * p + 1) (hsum : (n : ℝ) + c * ε = 2 * k + 7) :
    ComputesExactly (exactFn n k (k + 7)) (p + 3) := by
  let χ : Input n → Fin n ⊕ Fin c → ℝ := padSign c ε
  have hχ : IsSign χ := by
    intro x i
    cases i with
    | inl i =>
      change bitSign x i = 1 ∨ bitSign x i = -1
      unfold bitSign
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    | inr i => exact hε
  have htot : ∀ x, sA χ Finset.univ x = 2 * k + 7 - 2 * weight x := by
    intro x
    rw [sA, Fintype.sum_sum_type]
    change ∑ i, bitSign x i + ∑ _i : Fin c, ε = _
    rw [sum_bitSign, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hf : IsUnb χ (exactFn n k (k + 7)) 7 := by
    intro x
    rw [htot, exactFn, decide_eq_true_iff]
    constructor
    · rintro (h | h)
      · rw [h]; push_cast; ring
      · rw [h]; push_cast; ring
    · intro h
      have h1 : ((weight x : ℝ) - k) * ((weight x : ℝ) - (k + 7)) = 0 := by
        push_cast at h
        linear_combination h / 4
      rcases mul_eq_zero.1 h1 with h2 | h2
      · left
        exact_mod_cast sub_eq_zero.1 h2
      · right
        exact_mod_cast sub_eq_zero.1 h2
  have hU := U_odd hχ hf p hp Finset.univ (fun _ => 1)
    (by rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hcard])
    (fun _ _ => rfl)
  have hfold := hU.fold (χ' := bitSign (n := n)) (fun i => match i with
    | none => none
    | some (Sum.inl i) => some i
    | some (Sum.inr _) => none) (by
      intro x y i
      match i with
      | none => rfl
      | some (Sum.inl i) => rfl
      | some (Sum.inr i) =>
        change ε * ε = 1 * 1
        rcases hε with h | h
        · rw [h]
        · rw [h]; norm_num)
  exact computesExactly_of_solv (hfold.of_eq fun x y => by norm_num)

theorem main : Statement := by
  intro n k hk
  refine ⟨?_, fun T hT => ?_⟩
  · by_cases h : 2 * k + 7 ≤ n
    · have h1 := upper (n := n) (k := k) (c := n - (2 * k + 7)) (p := n - k - 4) (ε := -1)
        (Or.inr rfl) (by omega) (by omega) (by
          rw [Nat.cast_sub h]
          push_cast
          ring)
      rw [show max (n - k) (k + 7) - 1 = n - k - 4 + 3 by omega]
      exact h1
    · have h1 := upper (n := n) (k := k) (c := 2 * k + 7 - n) (p := k + 3) (ε := 1)
        (Or.inl rfl) (by omega) (by omega) (by
          rw [Nat.cast_sub (by omega)]
          push_cast
          ring)
      rw [show max (n - k) (k + 7) - 1 = k + 3 + 3 by omega]
      exact h1
  · have h1 := lower_left (by norm_num) hk hT
    have h2 := lower_right (by norm_num) hk hT
    omega

end ExactUnbalanceSeven

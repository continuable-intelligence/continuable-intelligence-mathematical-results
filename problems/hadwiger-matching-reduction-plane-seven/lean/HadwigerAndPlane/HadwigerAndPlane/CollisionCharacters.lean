import Mathlib
import HadwigerAndPlane.CollisionLedger
import HadwigerAndPlane.CollisionWalsh

set_option autoImplicit false

/-!
# The character link on a retained cell pair

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: Section 7, testing the remaining scalar Gram entries. Definitions and
proofs are ours, from mathlib alone; the Lean code of the claim is not used.

* `chi2_sum`, `abs_chi2`: the sign character of a sum, and its absolute value.
* `agree_indicator_eq`: the indicator that `s` bits vanish is `2 ^ (-s)` times the sum of the
  `2 ^ s` characters (Section 7).
* `cell_agree_of_characters`, `cell_agree_lower`: if every character is identically one on the cell
  pair or has mean at most `ε`, the agreement mass is at least `2 ^ (-s) (1 - 2 ^ s ε)` times the
  cell pair mass, hence at least `2 ^ (-.02 N)` times it for `s ≤ N / 100` (Section 7).
* `cell_agree_hyps_witness`: a fixed instance (regression guard, not evidence).

No `decide`, no `fin_cases`, no `omega`.
-/

namespace HadwigerAndPlane

open Finset

theorem abs_chi2 (b : ZMod 2) : |chi2 b| = 1 := by
  unfold chi2
  rw [abs_pow, abs_neg, abs_one, one_pow]

theorem chi2_sum {ι : Type*} (S : Finset ι) (z : ι → ZMod 2) :
    chi2 (∑ i ∈ S, z i) = ∏ i ∈ S, chi2 (z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [chi2_zero]
  | insert a S ha ih => rw [sum_insert ha, prod_insert ha, chi2_add, ih]

theorem chi2_add_one_div (b : ZMod 2) : (chi2 b + 1) / 2 = if b = 0 then 1 else 0 := by
  by_cases h : b = 0
  · rw [if_pos h, h, chi2_zero]
    norm_num
  · rw [if_neg h, chi2_of_ne_zero h]
    norm_num

/-- Section 7: the indicator that all `s = |ι|` bits vanish is `2 ^ (-s)` times the sum of the
`2 ^ s` characters `S ↦ chi2 (∑ i ∈ S, z i)`. -/
theorem agree_indicator_eq {ι : Type*} [Fintype ι] (z : ι → ZMod 2) :
    (if ∀ i, z i = 0 then (1 : ℝ) else 0) =
      (2 : ℝ) ^ (-(Fintype.card ι : ℝ)) * ∑ S : Finset ι, chi2 (∑ i ∈ S, z i) := by
  classical
  have h1 : (if ∀ i, z i = 0 then (1 : ℝ) else 0) = ∏ i, (chi2 (z i) + 1) / 2 := by
    simp_rw [chi2_add_one_div]
    by_cases h : ∀ i, z i = 0
    · rw [if_pos h]
      exact (Finset.prod_eq_one fun i _ => if_pos (h i)).symm
    · rw [if_neg h]
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact (Finset.prod_eq_zero (mem_univ i) (if_neg hi)).symm
  rw [h1, Finset.prod_div_distrib, Finset.prod_add_one, Finset.prod_const, card_univ,
    ← Finset.powerset_univ]
  simp_rw [chi2_sum]
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, div_eq_inv_mul]

section Agree

variable {ι XA XB : Type*} [Fintype ι]

/-- Section 7: on a cell pair with weights `w ≥ 0`, if every character `S` is identically one (zero
quotient) or has mean at most `ε` in absolute value, the agreement mass is at least
`2 ^ (-s) (1 - 2 ^ s ε)` times the cell pair mass. -/
theorem cell_agree_of_characters (cA : Finset XA) (cB : Finset XB) (w : XA → XB → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (b : ι → XA → XB → ZMod 2) (ε : ℝ) (hε : 0 ≤ ε)
    (hχ : ∀ S : Finset ι, (∀ x ∈ cA, ∀ y ∈ cB, ∑ i ∈ S, b i x y = 0) ∨
      |∑ x ∈ cA, ∑ y ∈ cB, w x y * chi2 (∑ i ∈ S, b i x y)| ≤
        ε * ∑ x ∈ cA, ∑ y ∈ cB, w x y) :
    (2 : ℝ) ^ (-(Fintype.card ι : ℝ)) * (1 - 2 ^ (Fintype.card ι : ℝ) * ε) *
        ∑ x ∈ cA, ∑ y ∈ cB, w x y ≤
      ∑ x ∈ cA, ∑ y ∈ cB, if ∀ i, b i x y = 0 then w x y else 0 := by
  classical
  set W := ∑ x ∈ cA, ∑ y ∈ cB, w x y with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hw x y
  have hR : ∑ x ∈ cA, ∑ y ∈ cB, (if ∀ i, b i x y = 0 then w x y else 0) =
      (2 : ℝ) ^ (-(Fintype.card ι : ℝ)) *
        ∑ S : Finset ι, ∑ x ∈ cA, ∑ y ∈ cB, w x y * chi2 (∑ i ∈ S, b i x y) := by
    have e : ∀ x y, (if ∀ i, b i x y = 0 then w x y else 0) =
        w x y * ((2 : ℝ) ^ (-(Fintype.card ι : ℝ)) *
          ∑ S : Finset ι, chi2 (∑ i ∈ S, b i x y)) := by
      intro x y
      rw [← agree_indicator_eq (fun i => b i x y)]
      split_ifs <;> ring
    calc ∑ x ∈ cA, ∑ y ∈ cB, (if ∀ i, b i x y = 0 then w x y else 0)
        = ∑ x ∈ cA, ∑ y ∈ cB, ∑ S : Finset ι,
            (2 : ℝ) ^ (-(Fintype.card ι : ℝ)) * (w x y * chi2 (∑ i ∈ S, b i x y)) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [e, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ => by ring
      _ = ∑ x ∈ cA, ∑ S : Finset ι, ∑ y ∈ cB,
            (2 : ℝ) ^ (-(Fintype.card ι : ℝ)) * (w x y * chi2 (∑ i ∈ S, b i x y)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ S : Finset ι, ∑ x ∈ cA, ∑ y ∈ cB,
            (2 : ℝ) ^ (-(Fintype.card ι : ℝ)) * (w x y * chi2 (∑ i ∈ S, b i x y)) :=
          Finset.sum_comm
      _ = _ := by simp_rw [Finset.mul_sum]
  rw [hR]
  rcases hW0.lt_or_eq with hpos | hzero
  · set mean : Finset ι → ℝ :=
      fun S => (∑ x ∈ cA, ∑ y ∈ cB, w x y * chi2 (∑ i ∈ S, b i x y)) / W with hmean
    have hcard : (Fintype.card (Finset ι) : ℝ) ≤ 2 ^ (Fintype.card ι : ℝ) := by
      rw [Fintype.card_finset, Real.rpow_natCast]
      push_cast
      rfl
    have h0 : mean ∅ = 1 := by
      simp only [hmean, Finset.sum_empty, chi2_zero, mul_one]
      exact div_self hpos.ne'
    have hm : ∀ S, mean S = 1 ∨ |mean S| ≤ ε := by
      intro S
      rcases hχ S with h | h
      · left
        simp only [hmean]
        rw [div_eq_one_iff_eq hpos.ne']
        refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
        rw [h x hx y hy, chi2_zero, mul_one]
      · right
        simp only [hmean]
        rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
        exact h
    have hagr := agreement_of_characters (Fintype.card ι : ℝ) ε ∅ mean hcard hε h0 hm
    have hsum : ∑ S, mean S = (∑ S : Finset ι, ∑ x ∈ cA, ∑ y ∈ cB,
        w x y * chi2 (∑ i ∈ S, b i x y)) / W := by
      rw [Finset.sum_div]
    rw [hsum, mul_div_assoc', le_div_iff₀ hpos] at hagr
    exact hagr
  · rw [← hzero]
    have hs : 0 ≤ (2 : ℝ) ^ (-(Fintype.card ι : ℝ)) *
        ∑ S : Finset ι, ∑ x ∈ cA, ∑ y ∈ cB, w x y * chi2 (∑ i ∈ S, b i x y) := by
      rw [← hR]
      exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
        split_ifs
        · exact hw x y
        · exact le_rfl
    simpa using hs

/-- Section 7 in finitary form: with `s = |ι| ≤ N / 100`, `N ≥ 100` and `ε = 2 ^ (-.45 N)`, the
agreement mass on the cell pair is at least `2 ^ (-.02 N)` times its mass. -/
theorem cell_agree_lower (cA : Finset XA) (cB : Finset XB) (w : XA → XB → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (b : ι → XA → XB → ZMod 2) {N : ℝ}
    (hs : (Fintype.card ι : ℝ) ≤ N / 100) (hN : 100 ≤ N)
    (hχ : ∀ S : Finset ι, (∀ x ∈ cA, ∀ y ∈ cB, ∑ i ∈ S, b i x y = 0) ∨
      |∑ x ∈ cA, ∑ y ∈ cB, w x y * chi2 (∑ i ∈ S, b i x y)| ≤
        2 ^ (-(45 / 100) * N) * ∑ x ∈ cA, ∑ y ∈ cB, w x y) :
    (2 : ℝ) ^ (-(2 / 100) * N) * ∑ x ∈ cA, ∑ y ∈ cB, w x y ≤
      ∑ x ∈ cA, ∑ y ∈ cB, if ∀ i, b i x y = 0 then w x y else 0 := by
  refine le_trans ?_ (cell_agree_of_characters cA cB w hw b _ (by positivity) hχ)
  exact mul_le_mul_of_nonneg_right (agreement_lower hs hN)
    (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hw x y)

end Agree

/-- The hypotheses of `cell_agree_of_characters` hold with `ι = Empty` (no tested bit), one
unit on each side, weight one and `ε = 0` (regression guard, not evidence). -/
theorem cell_agree_hyps_witness :
    (0 : ℝ) ≤ 0 ∧ ∀ S : Finset Empty,
      (∀ x ∈ (univ : Finset Unit), ∀ y ∈ (univ : Finset Unit),
        ∑ i ∈ S, (fun (_ : Empty) (_ _ : Unit) => (0 : ZMod 2)) i x y = 0) ∨
      |∑ x ∈ (univ : Finset Unit), ∑ y ∈ (univ : Finset Unit),
          (fun _ _ => (1 : ℝ)) x y * chi2 (∑ i ∈ S, (fun _ _ _ => (0 : ZMod 2)) i x y)| ≤
        0 * ∑ x ∈ (univ : Finset Unit), ∑ y ∈ (univ : Finset Unit), (fun _ _ => (1 : ℝ)) x y := by
  refine ⟨le_rfl, fun S => Or.inl fun x _ y _ => ?_⟩
  simp

end HadwigerAndPlane

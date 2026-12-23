import Mathlib

set_option autoImplicit false

/-!
# The Walsh bound for independent images

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: Section 7 applies its lemma lem:walsh "in dimension `tN`" to two
independent laws with small point masses and bounded weights; the formula here is taken from that
use. Definitions and proofs are ours, from mathlib alone (the Lindsey-type argument: Cauchy-Schwarz
and the Parseval identity of the Walsh transform); the Lean code of the claim is not used.

* `chi2 b = (-1) ^ b.val` on `𝔽₂`, `chi2_add`.
* `sum_chi2_dot`: `∑_x chi2 (x ⬝ᵥ z)` is `2 ^ d` at `z = 0` and `0` otherwise.
* `sum_sq_walsh`: `∑_x (∑_y g y chi2 (x ⬝ᵥ y)) ^ 2 = 2 ^ d ∑_y g y ^ 2`.
* `walsh_bound`: `|∑_{x,y} f x g y chi2 (x ⬝ᵥ y)| ≤ √(2 ^ d) √(∑ f ^ 2) √(∑ g ^ 2)`.
* `walsh_pmax`: for probability laws `μ ≤ p`, `ν ≤ q` and weights `|a|, |b| ≤ 1`, the
  character mean is at most `√(2 ^ d) √(p q)` in absolute value.
* `walsh_pmax_hyps_witness`: a fixed instance (regression guard, not evidence).

No `decide`, no `fin_cases`, no `omega`.
-/

namespace HadwigerAndPlane

open Finset

/-- The sign character of `𝔽₂`. -/
noncomputable def chi2 (b : ZMod 2) : ℝ := (-1) ^ b.val

theorem chi2_add (a b : ZMod 2) : chi2 (a + b) = chi2 a * chi2 b := by
  unfold chi2
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

theorem chi2_zero : chi2 0 = 1 := by simp [chi2]

theorem chi2_of_ne_zero {b : ZMod 2} (hb : b ≠ 0) : chi2 b = -1 := by
  have h0 : b.val ≠ 0 := fun h => hb ((ZMod.val_eq_zero b).1 h)
  have h1 : b.val = 1 := Nat.le_antisymm (Nat.lt_succ_iff.1 (ZMod.val_lt b)) (Nat.pos_of_ne_zero h0)
  simp [chi2, h1]

variable {d : ℕ}

/-- Orthogonality of the characters `x ↦ chi2 (x ⬝ᵥ z)`. -/
theorem sum_chi2_dot (z : Fin d → ZMod 2) :
    ∑ x : Fin d → ZMod 2, chi2 (x ⬝ᵥ z) = if z = 0 then (2 : ℝ) ^ d else 0 := by
  split_ifs with hz
  · subst hz
    simp [chi2_zero]
  · obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra h
      exact hz (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
    set e : Fin d → ZMod 2 := Pi.single i 1
    have hS : ∑ x : Fin d → ZMod 2, chi2 (x ⬝ᵥ z) =
        -∑ x : Fin d → ZMod 2, chi2 (x ⬝ᵥ z) := by
      calc ∑ x : Fin d → ZMod 2, chi2 (x ⬝ᵥ z)
          = ∑ x : Fin d → ZMod 2, chi2 ((x + e) ⬝ᵥ z) :=
            (Fintype.sum_equiv (Equiv.addRight e) (fun x => chi2 ((x + e) ⬝ᵥ z))
              (fun x => chi2 (x ⬝ᵥ z)) fun _ => rfl).symm
        _ = ∑ x : Fin d → ZMod 2, -chi2 (x ⬝ᵥ z) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [add_dotProduct, chi2_add, single_dotProduct, one_mul, chi2_of_ne_zero hi]
            ring
        _ = -∑ x : Fin d → ZMod 2, chi2 (x ⬝ᵥ z) := Finset.sum_neg_distrib _
    linarith

/-- The Parseval identity of the Walsh transform on `𝔽₂^d`. -/
theorem sum_sq_walsh (g : (Fin d → ZMod 2) → ℝ) :
    ∑ x : Fin d → ZMod 2, (∑ y, g y * chi2 (x ⬝ᵥ y)) ^ 2 = 2 ^ d * ∑ y, g y ^ 2 := by
  have hneg : ∀ y y' : Fin d → ZMod 2, y + y' = 0 ↔ y = y' := by
    intro y y'
    rw [add_eq_zero_iff_neg_eq]
    have : -y = y := funext fun i => ZMod.neg_eq_self_mod_two (y i)
    rw [this]
  calc ∑ x : Fin d → ZMod 2, (∑ y, g y * chi2 (x ⬝ᵥ y)) ^ 2
      = ∑ x : Fin d → ZMod 2, ∑ y, ∑ y', g y * g y' * chi2 (x ⬝ᵥ (y + y')) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
        rw [dotProduct_add, chi2_add]
        ring
    _ = ∑ y : Fin d → ZMod 2, ∑ y', g y * g y' * ∑ x : Fin d → ZMod 2, chi2 (x ⬝ᵥ (y + y')) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ = ∑ y : Fin d → ZMod 2, 2 ^ d * g y ^ 2 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        simp_rw [sum_chi2_dot, hneg, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, if_true]
        ring
    _ = 2 ^ d * ∑ y, g y ^ 2 := by rw [Finset.mul_sum]

/-- The Walsh bound: `|∑_{x,y} f x g y chi2 (x ⬝ᵥ y)| ≤ √(2 ^ d) √(∑ f ^ 2) √(∑ g ^ 2)`. -/
theorem walsh_bound (f g : (Fin d → ZMod 2) → ℝ) :
    |∑ x, ∑ y, f x * g y * chi2 (x ⬝ᵥ y)| ≤
      Real.sqrt (2 ^ d) * Real.sqrt (∑ x, f x ^ 2) * Real.sqrt (∑ y, g y ^ 2) := by
  have hS : ∑ x, ∑ y, f x * g y * chi2 (x ⬝ᵥ y) =
      ∑ x, f x * ∑ y, g y * chi2 (x ⬝ᵥ y) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hS]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f fun x => ∑ y, g y * chi2 (x ⬝ᵥ y)
  rw [sum_sq_walsh] at hcs
  have hA : 0 ≤ ∑ x, f x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hB : 0 ≤ ∑ y, g y ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
  calc |∑ x, f x * ∑ y, g y * chi2 (x ⬝ᵥ y)|
      ≤ Real.sqrt ((∑ x, f x ^ 2) * (2 ^ d * ∑ y, g y ^ 2)) := Real.abs_le_sqrt hcs
    _ = Real.sqrt (2 ^ d) * Real.sqrt (∑ x, f x ^ 2) * Real.sqrt (∑ y, g y ^ 2) := by
        rw [Real.sqrt_mul hA, Real.sqrt_mul (by positivity)]
        ring

/-- `∑ (μ a) ^ 2 ≤ p` for a probability law `μ ≤ p` and a weight `|a| ≤ 1`. -/
theorem sum_sq_weighted_le {X : Type*} [Fintype X] (μ a : X → ℝ) (p : ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x = 1) (hp : ∀ x, μ x ≤ p) (ha : ∀ x, |a x| ≤ 1) :
    ∑ x, (μ x * a x) ^ 2 ≤ p := by
  calc ∑ x, (μ x * a x) ^ 2 ≤ ∑ x, p * μ x := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h1 : a x ^ 2 ≤ 1 := by
          have := sq_abs (a x) ▸ pow_le_pow_left₀ (abs_nonneg _) (ha x) 2
          simpa using this
        rw [mul_pow]
        nlinarith [hμ x, hp x, sq_nonneg (μ x), mul_le_mul_of_nonneg_left h1 (sq_nonneg (μ x))]
    _ = p := by rw [← Finset.mul_sum, hμ1, mul_one]

/-- lem:walsh as used at Section 7: for independent laws `μ ≤ p`, `ν ≤ q` on `𝔽₂^d` with weights of
absolute value at most one, the character mean is at most `√(2 ^ d) √(p q)`. -/
theorem walsh_pmax (μ ν a b : (Fin d → ZMod 2) → ℝ) (p q : ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x = 1) (hp : ∀ x, μ x ≤ p) (hν : ∀ y, 0 ≤ ν y) (hν1 : ∑ y, ν y = 1)
    (hq : ∀ y, ν y ≤ q) (ha : ∀ x, |a x| ≤ 1) (hb : ∀ y, |b y| ≤ 1) :
    |∑ x, ∑ y, μ x * a x * (ν y * b y) * chi2 (x ⬝ᵥ y)| ≤
      Real.sqrt (2 ^ d) * Real.sqrt (p * q) := by
  refine (walsh_bound (fun x => μ x * a x) (fun y => ν y * b y)).trans ?_
  rw [mul_assoc, ← Real.sqrt_mul (Finset.sum_nonneg fun x _ => sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  exact mul_le_mul (sum_sq_weighted_le μ a p hμ hμ1 hp ha) (sum_sq_weighted_le ν b q hν hν1 hq hb)
    (Finset.sum_nonneg fun y _ => sq_nonneg _) (le_trans (hμ 0) (hp 0))

/-- The hypotheses of `walsh_pmax` hold at `d = 0` with the point laws, `p = q = 1` and unit
weights (regression guard, not evidence). -/
theorem walsh_pmax_hyps_witness :
    (∀ x : Fin 0 → ZMod 2, (0 : ℝ) ≤ (fun _ => 1) x) ∧
      ∑ x : Fin 0 → ZMod 2, (fun _ => (1 : ℝ)) x = 1 ∧
      (∀ x : Fin 0 → ZMod 2, (fun _ => (1 : ℝ)) x ≤ 1) ∧
      ∀ x : Fin 0 → ZMod 2, |(fun _ => (1 : ℝ)) x| ≤ 1 := by
  refine ⟨fun _ => zero_le_one, by simp, fun _ => le_rfl, fun _ => by simp⟩

end HadwigerAndPlane

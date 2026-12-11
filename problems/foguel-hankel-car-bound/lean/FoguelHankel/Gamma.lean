import FoguelHankel.Average

set_option autoImplicit false

/-!
# The weighted Hankel operator

`‖[(j+1) α_{i+j} C_{i+j}]‖² ≤ 4 ∑ (k+1)² |α_k|²`. The columns with `2^b ≤ (j+1)² < 2^{b+1}` form a
block, which is a Hankel operator with the coefficients `(k+1)² ≥ 2^b` times a diagonal.
-/

namespace FoguelHankel

open Finset

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The number of the block of the column `j`. -/
def block (j : ℕ) : ℕ := Nat.log 2 ((j + 1) ^ 2)

theorem pow_block_le (j : ℕ) : 2 ^ block j ≤ (j + 1) ^ 2 :=
  Nat.pow_log_le_self 2 (by positivity)

theorem lt_pow_block (j : ℕ) : (j + 1) ^ 2 < 2 ^ (block j + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) _

theorem sum_two_pow_le (l : ℕ) : ∑ b ∈ range l, (2 : ℝ) ^ (b + 1) ≤ 2 * 2 ^ l := by
  induction l with
  | zero => norm_num
  | succ l ih => rw [sum_range_succ, pow_succ]; linarith [pow_succ (2 : ℝ) l]

theorem sum_block_le (B k : ℕ) :
    ∑ b ∈ range B, (if 2 ^ b ≤ (k + 1) ^ 2 then (2 : ℝ) ^ (b + 1) else 0) ≤
      4 * ((k : ℝ) + 1) ^ 2 := by
  have h : ∑ b ∈ range B, (if 2 ^ b ≤ (k + 1) ^ 2 then (2 : ℝ) ^ (b + 1) else 0) ≤
      ∑ b ∈ range (block k + 1), (2 : ℝ) ^ (b + 1) := by
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun _ _ _ => by positivity
    rw [mem_filter] at hb
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.le_log_of_pow_le (by norm_num) hb.2
  have h2 : ((2 : ℝ) ^ block k) ≤ ((k : ℝ) + 1) ^ 2 := by exact_mod_cast pow_block_le k
  have h3 := sum_two_pow_le (block k + 1)
  rw [pow_succ] at h3
  linarith

/-- **The weighted Hankel operator**, with the constant `2`. -/
theorem gamma_le {C : ℕ → H →L[ℂ] H} (hC : IsRow C) (n : ℕ) (α : ℕ → ℂ) (x : ℕ → H) :
    ∑ i ∈ range n, ‖∑ j ∈ range n, (((j : ℂ) + 1) * α (i + j)) • C (i + j) (x j)‖ ^ 2 ≤
      4 * (∑ k ∈ range (2 * n), ((k : ℝ) + 1) ^ 2 * ‖α k‖ ^ 2) * ∑ j ∈ range n, ‖x j‖ ^ 2 := by
  set B := Nat.log 2 (n ^ 2) + 1 with hB
  have hblock : ∀ j, j < n → block j < B := fun j hj =>
    Nat.lt_succ_of_le (Nat.log_mono_right (Nat.pow_le_pow_left hj 2))
  set β : ℕ → ℕ → ℂ := fun b k => if 2 ^ b ≤ (k + 1) ^ 2 then α k else 0 with hβ
  set ξ : ℕ → ℕ → H := fun b j => if block j = b then ((j : ℂ) + 1) • x j else 0 with hξ
  set v : ℕ → ℕ → H := fun b i => ∑ j ∈ range n, β b (i + j) • C (i + j) (ξ b j) with hv
  set p : ℕ → ℝ := fun b => ∑ j ∈ range n, if block j = b then ‖x j‖ ^ 2 else 0 with hp
  set μ : ℕ → ℝ := fun b => 2 ^ (b + 1) * ∑ k ∈ range (2 * n), ‖β b k‖ ^ 2 with hμ
  have hp0 : ∀ b, 0 ≤ p b := fun b => sum_nonneg fun j _ => by split_ifs <;> positivity
  have hμ0 : ∀ b, 0 ≤ μ b := fun b => by positivity
  -- the blocks
  have hvb : ∀ b, ∑ i ∈ range n, ‖v b i‖ ^ 2 ≤ μ b * p b := fun b => by
    refine (hankel_le hC n (β b) (ξ b)).trans ?_
    have h1 : ∑ j ∈ range n, ‖ξ b j‖ ^ 2 ≤ 2 ^ (b + 1) * p b := by
      rw [hp, mul_sum]
      refine sum_le_sum fun j _ => ?_
      simp only [hξ]
      split_ifs with h
      · have h2 : ((j : ℝ) + 1) ^ 2 ≤ 2 ^ (b + 1) := by
          rw [← h]; exact_mod_cast (lt_pow_block j).le
        have h3 : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
          have : (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_natCast]; push_cast; ring
        rw [norm_smul, mul_pow, h3]
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      · simp
    calc _ ≤ (∑ k ∈ range (2 * n), ‖β b k‖ ^ 2) * (2 ^ (b + 1) * p b) :=
          mul_le_mul_of_nonneg_left h1 (sum_nonneg fun _ _ => by positivity)
      _ = μ b * p b := by rw [hμ]; ring
  have hsplit : ∀ i, ∑ j ∈ range n, (((j : ℂ) + 1) * α (i + j)) • C (i + j) (x j) =
      ∑ b ∈ range B, v b i := fun i => by
    rw [hv, sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_eq_single (block j)]
    · have h1 : 2 ^ block j ≤ (i + j + 1) ^ 2 :=
        (pow_block_le j).trans (Nat.pow_le_pow_left (by omega) 2)
      simp only [hβ, hξ, if_pos h1, if_true, map_smul, smul_smul, mul_comm]
    · intro b _ hb
      simp only [hξ, if_neg (Ne.symm hb), map_zero, smul_zero]
    · intro h
      exact absurd (mem_range.2 (hblock j (mem_range.1 hj))) h
  have hpoint : ∀ i ∈ range n, ‖∑ b ∈ range B, v b i‖ ^ 2 ≤
      (∑ b ∈ range B, μ b) * ∑ b ∈ range B, ‖v b i‖ ^ 2 / μ b := fun i hi => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun b _ => hμ0 b)
      (fun b _ => div_nonneg (by positivity) (hμ0 b)) fun b _ => ?_
    rcases (hμ0 b).eq_or_lt with h0 | h0
    · have h1 : ‖v b i‖ ^ 2 ≤ 0 := by
        have := (single_le_sum (f := fun i => ‖v b i‖ ^ 2) (fun i _ => by positivity) hi).trans
          (hvb b)
        rwa [← h0, zero_mul] at this
      rw [← h0, zero_mul]
      exact h1
    · rw [mul_div_cancel₀ _ h0.ne']
  have hsump : ∑ b ∈ range B, p b = ∑ j ∈ range n, ‖x j‖ ^ 2 := by
    rw [hp, sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_ite_eq (range B) (block j), if_pos (mem_range.2 (hblock j (mem_range.1 hj)))]
  have hsumμ : ∑ b ∈ range B, μ b ≤
      4 * ∑ k ∈ range (2 * n), ((k : ℝ) + 1) ^ 2 * ‖α k‖ ^ 2 := by
    have h1 : ∑ b ∈ range B, μ b = ∑ k ∈ range (2 * n), (∑ b ∈ range B,
        (if 2 ^ b ≤ (k + 1) ^ 2 then (2 : ℝ) ^ (b + 1) else 0)) * ‖α k‖ ^ 2 := by
      simp_rw [hμ, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun b _ => ?_
      simp only [hβ]
      split_ifs <;> simp
    rw [h1, mul_sum]
    refine sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_right (sum_block_le B k) (sq_nonneg ‖α k‖)
    linarith
  calc _ = ∑ i ∈ range n, ‖∑ b ∈ range B, v b i‖ ^ 2 := by simp_rw [hsplit]
    _ ≤ ∑ i ∈ range n, (∑ b ∈ range B, μ b) * ∑ b ∈ range B, ‖v b i‖ ^ 2 / μ b :=
        sum_le_sum hpoint
    _ = (∑ b ∈ range B, μ b) * ∑ b ∈ range B, (∑ i ∈ range n, ‖v b i‖ ^ 2) / μ b := by
        rw [← mul_sum, sum_comm]
        simp_rw [sum_div]
    _ ≤ (∑ b ∈ range B, μ b) * ∑ b ∈ range B, p b := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => ?_) (sum_nonneg fun b _ => hμ0 b)
        exact div_le_of_le_mul₀ (hμ0 b) (hp0 b) (by linarith [hvb b])
    _ ≤ _ := by
        rw [hsump]
        exact mul_le_mul_of_nonneg_right hsumμ (sum_nonneg fun _ _ => by positivity)

end FoguelHankel

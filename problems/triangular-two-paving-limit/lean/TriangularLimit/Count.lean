import Mathlib

set_option autoImplicit false

/-!
# Numbers

The sum over all pairs of sets of `k ≤ m / 2` elements of `β^{min k J}` is small, if
`β = C e^{-θ m}`, `θ J ≥ 2`, and `m` is large.
-/

namespace TriangularLimit

open Finset Filter Topology

/-- The weight of a pair of sets with `k` elements. -/
noncomputable def weight (β : ℝ) (J m k : ℕ) : ℝ :=
  if 1 ≤ k ∧ 2 * k ≤ m then β ^ min k J else 0

theorem weight_nonneg {β : ℝ} (hβ : 0 ≤ β) (J m k : ℕ) : 0 ≤ weight β J m k := by
  rw [weight]
  split_ifs
  · positivity
  · exact le_rfl

/-- The sum over all pairs of sets. -/
theorem sum_pairs (β : ℝ) (J m : ℕ) :
    ∑ P : Finset (Fin m), ∑ R : Finset (Fin m),
      (if P.card = R.card then weight β J m P.card else 0) =
      ∑ k ∈ range (m + 1), ((m.choose k : ℝ)) ^ 2 * weight β J m k := by
  have h1 : ∀ P : Finset (Fin m), ∑ R : Finset (Fin m),
      (if P.card = R.card then weight β J m P.card else 0) =
      (m.choose P.card : ℝ) * weight β J m P.card := fun P => by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 2
    have h2 : (univ.filter fun R : Finset (Fin m) => P.card = R.card) =
        powersetCard P.card univ := by
      ext R
      simp [mem_powersetCard, eq_comm]
    rw [h2, card_powersetCard, card_univ, Fintype.card_fin]
  simp_rw [h1]
  have h3 := sum_powerset_apply_card (x := (univ : Finset (Fin m)))
    (fun k => (m.choose k : ℝ) * weight β J m k)
  rw [card_univ, Fintype.card_fin] at h3
  rw [← powerset_univ, h3]
  refine sum_congr rfl fun k _ => ?_
  rw [nsmul_eq_mul]
  ring

theorem sum_sq_le (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  rw [sq (∑ i ∈ s, f i), sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hf j) hi) (hf i)

theorem sum_choose_sq_le (m : ℕ) :
    ∑ k ∈ range (m + 1), ((m.choose k : ℝ)) ^ 2 ≤ 4 ^ m := by
  have h1 : ∑ k ∈ range (m + 1), (m.choose k : ℝ) = 2 ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  calc ∑ k ∈ range (m + 1), ((m.choose k : ℝ)) ^ 2 ≤
        (∑ k ∈ range (m + 1), (m.choose k : ℝ)) ^ 2 :=
        sum_sq_le _ _ fun _ => by positivity
    _ = 4 ^ m := by rw [h1, ← pow_mul, mul_comm m 2, pow_mul]; norm_num

theorem sum_weight_le {β : ℝ} (hβ : 0 ≤ β) {J m : ℕ}
    (h1 : (m : ℝ) ^ 2 * β ≤ 1) :
    ∑ k ∈ range (m + 1), ((m.choose k : ℝ)) ^ 2 * weight β J m k ≤
      J * ((m : ℝ) ^ 2 * β) + 4 ^ m * β ^ J := by
  have hterm : ∀ k ∈ range (m + 1), ((m.choose k : ℝ)) ^ 2 * weight β J m k ≤
      (if k < J then (m : ℝ) ^ 2 * β else 0) + ((m.choose k : ℝ)) ^ 2 * β ^ J := fun k _ => by
    have h0 : 0 ≤ ((m.choose k : ℝ)) ^ 2 * β ^ J := by positivity
    have h00 : 0 ≤ (m : ℝ) ^ 2 * β := by positivity
    rw [weight]
    split_ifs with h2 h3 h3
    · rw [min_eq_left h3.le]
      have h4 : ((m.choose k : ℝ)) ≤ (m : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow m k
      have h5 : ((m.choose k : ℝ)) ^ 2 * β ^ k ≤ ((m : ℝ) ^ 2 * β) ^ k := by
        rw [mul_pow, ← pow_mul, mul_comm 2 k, pow_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h4 2) (by positivity)
      have h6 : ((m : ℝ) ^ 2 * β) ^ k ≤ (m : ℝ) ^ 2 * β := by
        calc ((m : ℝ) ^ 2 * β) ^ k ≤ ((m : ℝ) ^ 2 * β) ^ 1 := pow_le_pow_of_le_one h00 h1 h2.1
          _ = _ := pow_one _
      linarith
    · rw [min_eq_right (not_lt.1 h3), zero_add]
    · rw [mul_zero]; linarith
    · rw [mul_zero]; linarith
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← sum_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (sum_choose_sq_le m) (by positivity))
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h2 : (range (m + 1)).filter (fun k => k < J) ⊆ range J := fun k hk =>
    mem_range.2 (mem_filter.1 hk).2
  have := card_le_card h2
  rw [card_range] at this
  exact_mod_cast this

/-- The choice of `m`. -/
theorem exists_m (C θ : ℝ) (hC : 0 < C) (hθ : 0 < θ) (J : ℕ) (hJ : 1 ≤ J) (hθJ : 2 ≤ θ * J) :
    ∀ᶠ m : ℕ in atTop, ∀ β : ℝ, 0 ≤ β → β ≤ C * Real.exp (-(θ * m)) →
      ∑ k ∈ range (m + 1), ((m.choose k : ℝ)) ^ 2 * weight β J m k < 1 := by
  -- the polynomial term
  have ht1 : Tendsto (fun m : ℕ => (m : ℝ) ^ 2 * (C * Real.exp (-(θ * m)))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hθ)
    have h2 := h1.const_mul (C / θ ^ 2)
    rw [mul_zero] at h2
    refine h2.congr fun m => ?_
    simp only [Function.comp_apply]
    field_simp
  -- the exponential term
  have ht2 : Tendsto (fun m : ℕ => (4 : ℝ) ^ m * (C * Real.exp (-(θ * m))) ^ J) atTop (𝓝 0) := by
    have hlog : Real.log 4 < 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast
      linarith
    have hr : Real.exp (Real.log 4 - θ * J) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hr).const_mul (C ^ J)
    rw [mul_zero] at h1
    refine h1.congr fun m => ?_
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_sub, Real.exp_sub]
    have h2 : Real.exp (m * Real.log 4) = 4 ^ m := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2]
    have h3 : Real.exp (J * -(θ * m)) = (Real.exp (m * (θ * J)))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [h3]
    ring
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  have e1 := ht1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * J) by positivity))
  have e2 := ht2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [e1, e2] with m h1 h2 β hβ0 hβ
  have h3 : (m : ℝ) ^ 2 * β < 1 / (2 * J) :=
    (mul_le_mul_of_nonneg_left hβ (by positivity)).trans_lt h1
  have h4 : (4 : ℝ) ^ m * β ^ J < 1 / 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ0 hβ J) (by positivity)).trans_lt h2
  have h5 : (1 : ℝ) / (2 * J) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  have h6 := sum_weight_le hβ0 (J := J) (m := m) (h3.le.trans h5)
  have h7 : J * ((m : ℝ) ^ 2 * β) < 1 / 2 := by
    have := mul_lt_mul_of_pos_left h3 hJpos
    have h8 : (J : ℝ) * (1 / (2 * J)) = 1 / 2 := by field_simp
    linarith
  linarith

end TriangularLimit

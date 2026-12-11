import FoguelHankel.Lower

set_option autoImplicit false

/-!
# The bounds in terms of `√(m+1)`
-/

namespace FoguelHankel

open Finset

/-! ## From the tails to the energy -/

theorem energy_le_of_tail {m : ℕ} {α : ℕ → ℂ} (hα : ∀ k, 2 ^ m ≤ k → α k = 0) (h : TailLe α) :
    energy α ≤ 4 * (m + 1) := by
  rw [energy_eq_sum hα]
  have hlog : ∀ k ∈ range (2 ^ m), Nat.log 2 (k + 1) ∈ range (m + 1) := fun k hk => by
    rw [mem_range] at hk ⊢
    have : Nat.log 2 (k + 1) ≤ Nat.log 2 (2 ^ m) := Nat.log_mono_right hk
    rw [Nat.log_pow (by norm_num)] at this
    omega
  rw [← sum_fiberwise_of_maps_to hlog]
  have hj : ∀ j ∈ range (m + 1), ∑ k ∈ (range (2 ^ m)).filter (fun k => Nat.log 2 (k + 1) = j),
      ((k : ℝ) + 1) ^ 2 * ‖α k‖ ^ 2 ≤ 4 := fun j _ => by
    obtain ⟨hs, ht⟩ := h (2 ^ j - 1)
    have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hcast : (((2 ^ j - 1 : ℕ) : ℝ) + 1) = 2 ^ j := by
      rw [Nat.cast_sub hp]; push_cast; ring
    rw [hcast] at ht
    set F := (range (2 ^ m)).filter (fun k => Nat.log 2 (k + 1) = j) with hF
    have hmem : ∀ k ∈ F, 2 ^ j ≤ k + 1 ∧ k + 1 < 2 ^ (j + 1) := fun k hk => by
      rw [hF, mem_filter] at hk
      rw [← hk.2]
      exact ⟨Nat.pow_log_le_self 2 (Nat.succ_ne_zero k),
        Nat.lt_pow_succ_log_self (by norm_num) _⟩
    have h1 : ∑ k ∈ F, ‖α k‖ ^ 2 ≤ ∑' i, ‖α (2 ^ j - 1 + i)‖ ^ 2 := by
      have h2 : ∑ k ∈ F, ‖α k‖ ^ 2 = ∑ i ∈ F.image (fun k => k - (2 ^ j - 1)),
          ‖α (2 ^ j - 1 + i)‖ ^ 2 := by
        rw [sum_image fun x hx y hy hxy => by
          have := (hmem x hx).1
          have := (hmem y hy).1
          have hxy' : x - (2 ^ j - 1) = y - (2 ^ j - 1) := hxy
          omega]
        refine sum_congr rfl fun k hk => ?_
        have := (hmem k hk).1
        rw [show 2 ^ j - 1 + (k - (2 ^ j - 1)) = k by omega]
      rw [h2]
      exact hs.sum_le_tsum _ fun _ _ => by positivity
    calc ∑ k ∈ F, ((k : ℝ) + 1) ^ 2 * ‖α k‖ ^ 2 ≤ ∑ k ∈ F, (4 * (2 ^ j) ^ 2) * ‖α k‖ ^ 2 := by
          refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h3 : ((k : ℝ) + 1) ≤ 2 * 2 ^ j := by
            have := (hmem k hk).2
            rw [pow_succ] at this
            have h4 : k + 1 ≤ 2 * 2 ^ j := by omega
            exact_mod_cast h4
          have h5 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
          nlinarith
      _ = 4 * ((2 ^ j) ^ 2 * ∑ k ∈ F, ‖α k‖ ^ 2) := by rw [← mul_sum]; ring
      _ ≤ 4 * 1 := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ ht) (by norm_num)
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 := by norm_num
  refine (sum_le_sum hj).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

theorem constant_le {x t : ℝ} (hx : 0 ≤ x) (h : x ≤ 4 * t) :
    2 * √x + √(1 + 4 * x) ≤ 1 + 8 * √t := by
  have h1 : √x ≤ 2 * √t := by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
  have h2 : √(1 + 4 * x) ≤ 1 + 2 * √x := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
  linarith

/-! ## The dyadic coefficients -/

/-- `α_{2^j - 1} = (√3/2) 2^{-j}` for `j ≤ m`. -/
noncomputable def dyadic (m k : ℕ) : ℂ :=
  ∑ j ∈ range (m + 1), if k + 1 = 2 ^ j then ((√3 / 2 / 2 ^ j : ℝ) : ℂ) else 0

theorem norm_sq_dyadic (m k : ℕ) : ‖dyadic m k‖ ^ 2 =
    ∑ j ∈ range (m + 1), if k + 1 = 2 ^ j then (3 / 4 / 4 ^ j : ℝ) else 0 := by
  by_cases h : ∃ j ∈ range (m + 1), k + 1 = 2 ^ j
  · obtain ⟨j, hj, hkj⟩ := h
    have huniq : ∀ i, k + 1 = 2 ^ i → i = j := fun i hi =>
      Nat.pow_right_injective (le_refl 2) (hi.symm.trans hkj)
    rw [dyadic, sum_eq_single_of_mem j hj fun i _ hij => if_neg fun hi => hij (huniq i hi),
      sum_eq_single_of_mem j hj fun i _ hij => if_neg fun hi => hij (huniq i hi), if_pos hkj,
      if_pos hkj, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, div_pow,
      Real.sq_sqrt (by norm_num), ← pow_mul, mul_comm j 2, pow_mul]
    norm_num
  · push Not at h
    rw [dyadic, sum_eq_zero fun j hj => if_neg (h j hj),
      sum_eq_zero fun j hj => if_neg (h j hj)]
    simp

theorem dyadic_support (m : ℕ) : ∀ k, 2 ^ m ≤ k → dyadic m k = 0 := fun k hk =>
  sum_eq_zero fun j hj => if_neg fun h => by
    have : 2 ^ j ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by rw [mem_range] at hj; omega)
    omega

theorem dyadic_notMem {m k : ℕ} (hk : k ∉ dyadicSet m) : dyadic m k = 0 :=
  sum_eq_zero fun j hj => if_neg fun h => hk (mem_image.2 ⟨j, hj, by omega⟩)

theorem energy_dyadic (m : ℕ) : energy (dyadic m) = 3 / 4 * (m + 1) := by
  have h : HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ‖dyadic m k‖ ^ 2)
      (∑ j ∈ range (m + 1), (3 / 4 : ℝ)) := by
    simp_rw [norm_sq_dyadic, mul_sum]
    refine hasSum_sum fun j _ => ?_
    have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    convert hasSum_single (2 ^ j - 1) fun k hk => ?_ using 1
    · rw [if_pos (by omega), Nat.cast_sub hp]
      push_cast
      rw [sub_add_cancel, ← pow_mul, mul_comm j 2, pow_mul]
      norm_num
      field_simp
    · rw [if_neg (by omega), mul_zero]
  rw [energy, h.tsum_eq, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

theorem sum_tail_le (x N : ℕ) (hx : 1 ≤ x) :
    (x : ℝ) ^ 2 * ∑ j ∈ range N, (if x ≤ 2 ^ j then (3 / 4 / 4 ^ j : ℝ) else 0) ≤ 1 := by
  set p := Nat.clog 2 x with hp
  have hiff : ∀ j, x ≤ 2 ^ j ↔ p ≤ j := fun j => (Nat.clog_le_iff_le_pow (by norm_num)).symm
  have h1 : ∀ N, ∑ j ∈ range N, (if x ≤ 2 ^ j then (3 / 4 / 4 ^ j : ℝ) else 0) ≤
      1 / 4 ^ p - (if p ≤ N then 1 / 4 ^ N else 1 / 4 ^ p) := fun N => by
    induction N with
    | zero =>
      rw [sum_range_zero]
      split_ifs with h
      · rw [Nat.le_zero.1 h]; norm_num
      · norm_num
    | succ N ih =>
      rw [sum_range_succ]
      by_cases h : p ≤ N
      · rw [if_pos ((hiff N).2 h), if_pos (by omega)]
        rw [if_pos h] at ih
        have : (1 : ℝ) / 4 ^ (N + 1) = 1 / 4 ^ N - 3 / 4 / 4 ^ N := by
          rw [pow_succ]; field_simp; norm_num
        linarith
      · rw [if_neg (fun hh => h ((hiff N).1 hh))]
        rw [if_neg h] at ih
        split_ifs with h'
        · have : p = N + 1 := by omega
          rw [this] at ih ⊢
          linarith
        · linarith
  have h2 : ∑ j ∈ range N, (if x ≤ 2 ^ j then (3 / 4 / 4 ^ j : ℝ) else 0) ≤ 1 / 4 ^ p := by
    refine (h1 N).trans ?_
    split_ifs
    · linarith [(by positivity : (0 : ℝ) ≤ 1 / 4 ^ N)]
    · linarith [(by positivity : (0 : ℝ) ≤ 1 / 4 ^ p)]
  have h3 : (x : ℝ) ≤ 2 ^ p := by exact_mod_cast Nat.le_pow_clog (by norm_num) x
  have h4 : (x : ℝ) ^ 2 ≤ 4 ^ p := by
    have := pow_le_pow_left₀ (by positivity) h3 2
    rwa [← pow_mul, mul_comm p 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
  calc _ ≤ (x : ℝ) ^ 2 * (1 / 4 ^ p) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 4 ^ p * (1 / 4 ^ p) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = 1 := by field_simp

theorem tailLe_dyadic (m : ℕ) : TailLe (dyadic m) := fun k => by
  have h : HasSum (fun i : ℕ => ‖dyadic m (k + i)‖ ^ 2)
      (∑ j ∈ range (m + 1), if k + 1 ≤ 2 ^ j then (3 / 4 / 4 ^ j : ℝ) else 0) := by
    simp_rw [norm_sq_dyadic]
    refine hasSum_sum fun j _ => ?_
    split_ifs with hj
    · convert hasSum_single (2 ^ j - 1 - k) fun i hi => ?_ using 1
      · rw [if_pos (by omega)]
      · rw [if_neg (by omega)]
    · have : (fun i => if k + i + 1 = 2 ^ j then (3 / 4 / 4 ^ j : ℝ) else 0) = fun _ => 0 :=
        funext fun i => if_neg (by omega)
      rw [this]
      exact hasSum_zero
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq]
  have := sum_tail_le (k + 1) (m + 1) (by omega)
  push_cast at this
  exact this

end FoguelHankel

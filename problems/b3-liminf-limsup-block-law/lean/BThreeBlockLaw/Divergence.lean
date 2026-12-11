import BThreeBlockLaw.Bounded

set_option autoImplicit false

namespace BThreeBlockLaw

open Finset

/-! ### The block sums at ratio `1` are unbounded

`h_1(k) = (k + 1) ^ (1/3) - k ^ (1/3) ≥ 1 / (3 (k + 1) ^ (2/3))` by the factorisation
`x ^ 3 - y ^ 3 = (x - y) (x ^ 2 + x y + y ^ 2)`; on the strip `i ≤ j ≤ 2 i` every term of `S_I(1)`
is at least `1 / (108 (i + 1) ^ 2)`, the strip row `i` has `i + 1` terms, so
`S_{2m}(1) ≥ (1/108) ∑_{i=1}^m 1/(i+1) ≥ (log (m + 2) - log 2) / 108`. Uniform in `m`; no case
check. -/

/-- At ratio `1` the block profile is the difference of consecutive cube roots. -/
theorem blockProfile_one (k : ℕ) :
    blockProfile 1 k = ((k : ℝ) + 1) ^ (1 / 3 : ℝ) - (k : ℝ) ^ (1 / 3 : ℝ) := by
  have h : (k : ℝ) ^ (1 / 3 : ℝ) < ((k : ℝ) + 1) ^ (1 / 3 : ℝ) :=
    Real.rpow_lt_rpow (Nat.cast_nonneg k) (by linarith) (by norm_num)
  rw [blockProfile, one_mul]
  exact max_eq_right (by linarith)

/-- `1 ≤ 3 x ^ 2 h_1(k)` with `x = (k + 1) ^ (1/3)`: from `x ^ 3 - y ^ 3 = 1`, `y = k ^ (1/3)`,
and `3 x ^ 2 (x - y) - (x ^ 3 - y ^ 3) = (x - y) ^ 2 (2 x + y)`. -/
theorem one_le_profile_one (k : ℕ) :
    1 ≤ 3 * (((k : ℝ) + 1) ^ (1 / 3 : ℝ)) ^ 2 * blockProfile 1 k := by
  rw [blockProfile_one]
  set X := ((k : ℝ) + 1) ^ (1 / 3 : ℝ) with hX
  set Y := (k : ℝ) ^ (1 / 3 : ℝ) with hY
  have hX3 : X ^ 3 = (k : ℝ) + 1 := cbrt_cube (by positivity)
  have hY3 : Y ^ 3 = (k : ℝ) := cbrt_cube (Nat.cast_nonneg k)
  have hY0 : 0 ≤ Y := Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hX0 : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  have e : 3 * X ^ 2 * (X - Y) - (X ^ 3 - Y ^ 3) = (X - Y) ^ 2 * (2 * X + Y) := by ring
  have : 0 ≤ (X - Y) ^ 2 * (2 * X + Y) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- On the strip `1 ≤ i ≤ j ≤ 2 i`: `1 ≤ 108 (i + 1) ^ 2 h_1(i) h_1(j) h_1(i + j)`. -/
theorem one_le_term {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * i) :
    1 ≤ 108 * ((i : ℝ) + 1) ^ 2 *
      (blockProfile 1 i * blockProfile 1 j * blockProfile 1 (i + j)) := by
  have ha := one_le_profile_one i
  have hb := one_le_profile_one j
  have hc := one_le_profile_one (i + j)
  set X := ((i : ℝ) + 1) ^ (1 / 3 : ℝ)
  set Y := ((j : ℝ) + 1) ^ (1 / 3 : ℝ)
  set Z := (((i + j : ℕ) : ℝ) + 1) ^ (1 / 3 : ℝ)
  set a := blockProfile 1 i
  set b := blockProfile 1 j
  set c := blockProfile 1 (i + j)
  have ha0 : 0 ≤ a := profile_nonneg _ _
  have hb0 : 0 ≤ b := profile_nonneg _ _
  have hc0 : 0 ≤ c := profile_nonneg _ _
  have hX0 : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  have hY0 : 0 ≤ Y := Real.rpow_nonneg (by positivity) _
  have hZ0 : 0 ≤ Z := Real.rpow_nonneg (by positivity) _
  have hX3 : X ^ 3 = (i : ℝ) + 1 := cbrt_cube (by positivity)
  have hY3 : Y ^ 3 = (j : ℝ) + 1 := cbrt_cube (by positivity)
  have hZ3 : Z ^ 3 = ((i + j : ℕ) : ℝ) + 1 := cbrt_cube (by positivity)
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hj' : (j : ℝ) ≤ 2 * i := by exact_mod_cast hj
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  -- the product of the three cube roots
  set W := X * Y * Z with hW
  have hW0 : 0 ≤ W := by positivity
  have hW3 : W ^ 3 ≤ 6 * ((i : ℝ) + 1) ^ 3 := by
    have e : W ^ 3 = X ^ 3 * Y ^ 3 * Z ^ 3 := by rw [hW]; ring
    rw [e, hX3, hY3, hZ3]
    push_cast
    have h1 : (j : ℝ) + 1 ≤ 2 * ((i : ℝ) + 1) := by linarith
    have h2 : (i : ℝ) + j + 1 ≤ 3 * ((i : ℝ) + 1) := by linarith
    have h3 : ((i : ℝ) + 1) * ((j : ℝ) + 1) ≤ ((i : ℝ) + 1) * (2 * ((i : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    calc ((i : ℝ) + 1) * ((j : ℝ) + 1) * ((i : ℝ) + j + 1)
        ≤ ((i : ℝ) + 1) * (2 * ((i : ℝ) + 1)) * (3 * ((i : ℝ) + 1)) :=
          mul_le_mul h3 h2 (by positivity) (by positivity)
      _ = 6 * ((i : ℝ) + 1) ^ 3 := by ring
  have hW2 : W ^ 2 ≤ 4 * ((i : ℝ) + 1) ^ 2 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) ?_
    have e1 : (W ^ 2) ^ 3 = (W ^ 3) ^ 2 := by ring
    have e2 : (4 * ((i : ℝ) + 1) ^ 2) ^ 3 = 64 * (((i : ℝ) + 1) ^ 3) ^ 2 := by ring
    rw [e1, e2]
    have hp : 0 ≤ W ^ 3 := by positivity
    have hq : 0 ≤ ((i : ℝ) + 1) ^ 3 := by positivity
    nlinarith
  have hprod : 1 ≤ 3 * X ^ 2 * a * (3 * Y ^ 2 * b) * (3 * Z ^ 2 * c) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc
  have e : 3 * X ^ 2 * a * (3 * Y ^ 2 * b) * (3 * Z ^ 2 * c) = 27 * W ^ 2 * (a * b * c) := by
    rw [hW]; ring
  rw [e] at hprod
  have habc : 0 ≤ a * b * c := by positivity
  calc (1 : ℝ) ≤ 27 * W ^ 2 * (a * b * c) := hprod
    _ ≤ 27 * (4 * ((i : ℝ) + 1) ^ 2) * (a * b * c) := by gcongr
    _ = 108 * ((i : ℝ) + 1) ^ 2 * (a * b * c) := by ring

/-- `S_{2m}(1) ≥ (1/108) ∑_{i=1}^m 1/(i+1)`. -/
theorem harmonic_le_blockSum (m : ℕ) :
    (∑ i ∈ Icc 1 m, 1 / ((i : ℝ) + 1)) / 108 ≤ blockSum 1 (2 * m) := by
  set f : ℕ → ℕ → ℝ := fun i j => blockProfile 1 i * blockProfile 1 j * blockProfile 1 (i + j)
    with hf
  have hf0 : ∀ i j, 0 ≤ f i j := fun i j => by
    simp only [hf]
    exact mul_nonneg (mul_nonneg (profile_nonneg _ _) (profile_nonneg _ _))
      (profile_nonneg _ _)
  have row : ∀ i ∈ Icc 1 m, 1 / ((i : ℝ) + 1) / 108 ≤ ∑ j ∈ Icc i (2 * i), f i j := by
    intro i _
    have hlow : ∀ j ∈ Icc i (2 * i), 1 / (108 * ((i : ℝ) + 1) ^ 2) ≤ f i j := by
      intro j hj
      rw [mem_Icc] at hj
      rw [div_le_iff₀ (by positivity)]
      have := one_le_term hj.1 hj.2
      simp only [hf]
      linarith
    have hs := card_nsmul_le_sum _ _ _ hlow
    rw [Nat.card_Icc, nsmul_eq_mul] at hs
    have hc : ((2 * i + 1 - i : ℕ) : ℝ) = (i : ℝ) + 1 := by
      rw [show 2 * i + 1 - i = i + 1 by omega]
      push_cast
      ring
    rw [hc] at hs
    refine le_trans (le_of_eq ?_) hs
    field_simp
  calc (∑ i ∈ Icc 1 m, 1 / ((i : ℝ) + 1)) / 108
      = ∑ i ∈ Icc 1 m, 1 / ((i : ℝ) + 1) / 108 := by rw [sum_div]
    _ ≤ ∑ i ∈ Icc 1 m, ∑ j ∈ Icc i (2 * i), f i j := sum_le_sum row
    _ ≤ ∑ i ∈ Icc 1 m, ∑ j ∈ Icc 1 (2 * m), f i j := by
      refine sum_le_sum fun i hi => ?_
      rw [mem_Icc] at hi
      refine sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hf0 i j
      intro j hj
      rw [mem_Icc] at hj ⊢
      omega
    _ ≤ ∑ i ∈ Icc 1 (2 * m), ∑ j ∈ Icc 1 (2 * m), f i j := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => sum_nonneg fun j _ => hf0 i j
      intro i hi
      rw [mem_Icc] at hi ⊢
      omega
    _ = blockSum 1 (2 * m) := rfl

/-- `log (m + 2) - log 2 ≤ ∑_{i=1}^m 1/(i+1)`, by `log (1 + 1/x) ≤ 1/x` and induction. -/
theorem log_le_harmonic (m : ℕ) :
    Real.log ((m : ℝ) + 2) - Real.log 2 ≤ ∑ i ∈ Icc 1 m, 1 / ((i : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hstep : Real.log ((n : ℝ) + 3) - Real.log ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) := by
      rw [← Real.log_div (by positivity) hpos.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
      field_simp
      ring
    have e1 : ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 := by push_cast; ring
    have e2 : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [e1, e2]
    linarith

/-- `main_divergence`: the block sums at ratio `1` are unbounded. -/
theorem main_divergence : DivergenceStatement := by
  intro M
  set m := ⌈Real.exp (108 * M + Real.log 2)⌉₊ with hm
  refine ⟨2 * m, ?_⟩
  have h1 : Real.exp (108 * M + Real.log 2) < (m : ℝ) + 2 := by
    have := Nat.le_ceil (Real.exp (108 * M + Real.log 2))
    linarith
  have h2 : 108 * M + Real.log 2 < Real.log ((m : ℝ) + 2) :=
    (Real.lt_log_iff_exp_lt (by positivity)).2 h1
  have h3 := log_le_harmonic m
  have h4 := harmonic_le_blockSum m
  linarith

end BThreeBlockLaw

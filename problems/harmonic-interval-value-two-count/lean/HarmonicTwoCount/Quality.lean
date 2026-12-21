import HarmonicIntervalTwo.Convergents

/-!
# The quality of the convergents of `coth 1` to second order

With `m = 2 n + 3` (the partial quotient after the convergent `P (n+1) / Q (n+1)`), the quality
`qual n = Q (n+1) |Q (n+1) coth 1 - P (n+1)|` satisfies `(m + fpart n) qual n = 1` exactly, with
`fpart n = Q n / Q (n+1) + K (n+3) / K (n+2)` (`quality_exact`, from `delta_eq`, `K1_eq`,
`Q_rec`). The two ratios are squeezed by one more step of the recurrences:
`(m-4)/(m-3)² ≤ Q n / Q (n+1) ≤ (m-3)/(m²-5m+7)` and
`(m+4)/(m+3)² ≤ K (n+3) / K (n+2) ≤ (m+5)/(m²+7m+11)`. At the two corners
`m² (m f - 2) - 6` equals `-54 (m² + 9)/(m² - 9)²` and
`(2m³ - 52m² + 36m - 462)/((m²-5m+7)(m²+7m+11))`, so `|m² (m · fpart n - 2) - 6| ≤ 54 / m`
for `m ≥ 9` (`second_order`); the constant `54` is the leading coefficient of the first corner.
-/

set_option autoImplicit false

namespace HarmonicTwoCount

open HarmonicIntervalTwo (P Q seqK2 cothOne Q_rec Q_nonneg Q_le_succ Q_succ_ge seqK2_rec seqK2_pos
  seqK2_succ_lt delta_eq K1_eq)

/-- The quality of the convergent `P (n+1) / Q (n+1)` of `coth 1`. -/
noncomputable def qual (n : ℕ) : ℝ := (Q (n + 1) : ℝ) * |(Q (n + 1) : ℝ) * cothOne - P (n + 1)|

/-- The fractional part of the reciprocal of the quality. -/
noncomputable def fpart (n : ℕ) : ℝ := (Q n : ℝ) / Q (n + 1) + seqK2 (n + 3) / seqK2 (n + 2)

theorem Q_succ_pos (n : ℕ) : (0 : ℝ) < Q (n + 1) := by
  have := Q_succ_ge n
  have h : (1 : ℤ) ≤ Q (n + 1) := by omega
  exact_mod_cast h

theorem qual_eq (n : ℕ) : qual n = Q (n + 1) * (seqK2 (n + 2) / seqK2 1) := by
  have h1 := delta_eq (n + 1)
  have hK1 := seqK2_pos 1
  have hK2 := seqK2_pos (n + 2)
  rw [show n + 1 + 1 = n + 2 from rfl] at h1
  unfold qual
  rw [h1, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hK2,
    abs_of_pos hK1]

/-- The reciprocal of the quality is `2 n + 3 + fpart n`. -/
theorem quality_exact (n : ℕ) : ((2 * n + 3 : ℝ) + fpart n) * qual n = 1 := by
  have hK := K1_eq (n + 1)
  have hQ := Q_rec n
  have hK1 := seqK2_pos 1
  have hK2 := seqK2_pos (n + 2)
  have hQ1 := Q_succ_pos n
  rw [show n + 1 + 1 = n + 2 from rfl, show n + 1 + 2 = n + 3 from rfl] at hK
  have hQR : (Q (n + 2) : ℝ) = (2 * n + 3) * Q (n + 1) + Q n := by
    rw [hQ]
    push_cast
    ring
  rw [qual_eq, fpart]
  field_simp
  rw [hK, hQR]
  ring

theorem qual_pos (n : ℕ) : 0 < qual n := by
  rw [qual_eq]
  have := seqK2_pos 1
  have := seqK2_pos (n + 2)
  have := Q_succ_pos n
  positivity

theorem fpart_nonneg (n : ℕ) : 0 ≤ fpart n := by
  have := Q_succ_pos n
  have := seqK2_pos (n + 2)
  have := seqK2_pos (n + 3)
  have : (0 : ℝ) ≤ Q n := by exact_mod_cast Q_nonneg n
  unfold fpart
  positivity

theorem fpart_le_two (n : ℕ) : fpart n ≤ 2 := by
  have h1 := Q_succ_pos n
  have h2 := seqK2_pos (n + 3)
  have h3 : (Q n : ℝ) ≤ Q (n + 1) := by exact_mod_cast Q_le_succ n
  have h4 := seqK2_succ_lt (n + 2)
  have h5 : (Q n : ℝ) / Q (n + 1) ≤ 1 := (div_le_one h1).2 h3
  have h6 : seqK2 (n + 3) / seqK2 (n + 2) ≤ 1 := (div_le_one (seqK2_pos _)).2 h4.le
  unfold fpart
  linarith

/-- The ratio of two consecutive denominators, one step below. -/
theorem Q_ratio_bounds (j : ℕ) :
    ((2 * (j + 3) + 3 : ℝ) - 4) * Q (j + 4) ≤ Q (j + 3) * ((2 * (j + 3) + 3 : ℝ) - 3) ^ 2 ∧
      Q (j + 3) * ((2 * (j + 3) + 3 : ℝ) ^ 2 - 5 * (2 * (j + 3) + 3) + 7)
        ≤ ((2 * (j + 3) + 3 : ℝ) - 3) * Q (j + 4) := by
  have r1 : (Q (j + 4) : ℝ) = (2 * j + 7) * Q (j + 3) + Q (j + 2) := by
    rw [show j + 4 = (j + 2) + 2 from rfl, Q_rec]
    push_cast
    ring
  have r2 : (Q (j + 3) : ℝ) = (2 * j + 5) * Q (j + 2) + Q (j + 1) := by
    rw [show j + 3 = (j + 1) + 2 from rfl, Q_rec]
    push_cast
    ring
  have h0 : (0 : ℝ) ≤ Q (j + 1) := by exact_mod_cast Q_nonneg (j + 1)
  have h1 : (Q (j + 1) : ℝ) ≤ Q (j + 2) := by exact_mod_cast Q_le_succ (j + 1)
  rw [r1]
  constructor
  · nlinarith
  · nlinarith

/-- The ratio of two consecutive remainders, one step below. -/
theorem K_ratio_bounds (n : ℕ) :
    ((2 * n + 3 : ℝ) + 4) * seqK2 (n + 2) ≤ seqK2 (n + 3) * ((2 * n + 3 : ℝ) + 3) ^ 2 ∧
      seqK2 (n + 3) * ((2 * n + 3 : ℝ) ^ 2 + 7 * (2 * n + 3) + 11)
        ≤ ((2 * n + 3 : ℝ) + 5) * seqK2 (n + 2) := by
  have r1 := seqK2_rec (n + 2)
  have r2 := seqK2_rec (n + 3)
  have h4 := seqK2_pos (n + 4)
  have h5 := seqK2_pos (n + 5)
  have h45 := seqK2_succ_lt (n + 4)
  push_cast at r1 r2
  rw [show n + 2 + 1 = n + 3 from rfl, show n + 2 + 2 = n + 4 from rfl] at r1
  rw [show n + 3 + 1 = n + 4 from rfl, show n + 3 + 2 = n + 5 from rfl] at r2
  rw [show n + 4 + 1 = n + 5 from rfl] at h45
  rw [r1]
  constructor
  · nlinarith
  · nlinarith

/-- The algebra of the second order: the corners of the two squeezes. -/
theorem second_order_alg {m x y : ℝ} (hm : 9 ≤ m) (hx1 : m - 4 ≤ x * (m - 3) ^ 2)
    (hx2 : x * (m ^ 2 - 5 * m + 7) ≤ m - 3) (hy1 : m + 4 ≤ y * (m + 3) ^ 2)
    (hy2 : y * (m ^ 2 + 7 * m + 11) ≤ m + 5) :
    |m ^ 2 * (m * (x + y) - 2) - 6| ≤ 54 / m := by
  have hm0 : 0 < m := by linarith
  have hA : 0 < m ^ 2 - 5 * m + 7 := by nlinarith
  have hB : 0 < m ^ 2 + 7 * m + 11 := by nlinarith
  have hA2 : 0 < (m - 3) ^ 2 := by nlinarith
  have hB2 : 0 < (m + 3) ^ 2 := by positivity
  have xu : x ≤ (m - 3) / (m ^ 2 - 5 * m + 7) := (le_div_iff₀ hA).2 hx2
  have yu : y ≤ (m + 5) / (m ^ 2 + 7 * m + 11) := (le_div_iff₀ hB).2 hy2
  have xl : (m - 4) / (m - 3) ^ 2 ≤ x := (div_le_iff₀ hA2).2 hx1
  have yl : (m + 4) / (m + 3) ^ 2 ≤ y := (div_le_iff₀ hB2).2 hy1
  have m3 : 0 < m ^ 3 := by positivity
  have hA0 := hA.ne'
  have hB0 := hB.ne'
  have h30 : m - 3 ≠ 0 := by linarith
  have h31 : m + 3 ≠ 0 := by linarith
  have eu : m ^ 2 * (m * ((m - 3) / (m ^ 2 - 5 * m + 7) + (m + 5) / (m ^ 2 + 7 * m + 11)) - 2)
      - 6 = (2 * m ^ 3 - 52 * m ^ 2 + 36 * m - 462)
        / ((m ^ 2 - 5 * m + 7) * (m ^ 2 + 7 * m + 11)) := by
    generalize hAd : m ^ 2 - 5 * m + 7 = A at hA0 ⊢
    generalize hBd : m ^ 2 + 7 * m + 11 = B at hB0 ⊢
    field_simp
    rw [← hAd, ← hBd]
    ring
  have el : m ^ 2 * (m * ((m - 4) / (m - 3) ^ 2 + (m + 4) / (m + 3) ^ 2) - 2) - 6
      = -(54 * (m ^ 2 + 9) / ((m - 3) ^ 2 * (m + 3) ^ 2)) := by
    field_simp
    ring
  have up : m ^ 2 * (m * ((m - 3) / (m ^ 2 - 5 * m + 7) + (m + 5) / (m ^ 2 + 7 * m + 11)) - 2)
      - 6 ≤ 54 / m := by
    rw [eu, div_le_div_iff₀ (by positivity) hm0]
    nlinarith [sq_nonneg (m ^ 2), sq_nonneg m, mul_pos m3 hm0]
  have lo : -(54 / m) ≤ m ^ 2 * (m * ((m - 4) / (m - 3) ^ 2 + (m + 4) / (m + 3) ^ 2) - 2) - 6 := by
    rw [el, neg_le_neg_iff, div_le_div_iff₀ (by positivity) hm0]
    nlinarith [sq_nonneg (m ^ 2), sq_nonneg m, mul_pos m3 hm0, sq_nonneg (m ^ 2 - 9)]
  have e1 : m ^ 2 * (m * (x + y) - 2) - 6
      ≤ m ^ 2 * (m * ((m - 3) / (m ^ 2 - 5 * m + 7) + (m + 5) / (m ^ 2 + 7 * m + 11)) - 2)
        - 6 := by
    have : m * (x + y) ≤ m * ((m - 3) / (m ^ 2 - 5 * m + 7) + (m + 5) / (m ^ 2 + 7 * m + 11)) :=
      mul_le_mul_of_nonneg_left (by linarith) hm0.le
    nlinarith
  have e2 : m ^ 2 * (m * ((m - 4) / (m - 3) ^ 2 + (m + 4) / (m + 3) ^ 2) - 2) - 6
      ≤ m ^ 2 * (m * (x + y) - 2) - 6 := by
    have : m * ((m - 4) / (m - 3) ^ 2 + (m + 4) / (m + 3) ^ 2) ≤ m * (x + y) :=
      mul_le_mul_of_nonneg_left (by linarith) hm0.le
    nlinarith
  rw [abs_le]
  constructor <;> linarith

/-- For `n ≥ 3`, with `m = 2 n + 3`: `|m² (m · fpart n - 2) - 6| ≤ 54 / m`. -/
theorem second_order (n : ℕ) (hn : 3 ≤ n) :
    |(2 * (n : ℝ) + 3) ^ 2 * ((2 * (n : ℝ) + 3) * fpart n - 2) - 6| ≤ 54 / (2 * (n : ℝ) + 3) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
  obtain ⟨q1, q2⟩ := Q_ratio_bounds j
  obtain ⟨k1, k2⟩ := K_ratio_bounds (j + 3)
  have hQ := Q_succ_pos (j + 3)
  have hK := seqK2_pos (j + 3 + 2)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  push_cast at q1 q2 k1 k2 ⊢
  rw [show j + 3 + 1 = j + 4 from rfl] at hQ
  rw [show j + 3 + 2 = j + 5 from rfl] at hK k1 k2
  rw [show j + 3 + 3 = j + 6 from rfl] at k1 k2
  unfold fpart
  rw [show j + 3 + 1 = j + 4 from rfl, show j + 3 + 3 = j + 6 from rfl,
    show j + 3 + 2 = j + 5 from rfl]
  refine second_order_alg ?_ ?_ ?_ ?_ ?_
  · linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ hQ]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ hQ]
    linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ hK]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ hK]
    linarith

end HarmonicTwoCount

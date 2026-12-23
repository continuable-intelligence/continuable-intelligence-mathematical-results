import ExactGapFamilyTwo.RiccatiLinear

/-!
# The exact tail of the `γ = 0` chain

The linear recurrence `Q(m + 2) = (1 + a - b) Q(m) - a Q(m - 2)` of `next_mobius`
(`a = m²(m - 2)²/(m² - d²)²`, `b = d⁴/(m² - d²)²`) has the exact hypergeometric solution
`P(m + 2) = P(m) m²/(m² - d²)`: after multiplying by `(m² - d²)²` the step is
`(m² - d²)² Q(m + 2) = 2m²(m² - 2m + 2 - d²) Q(m) - m²(m - 2)² Q(m - 2)`, and the ratio
`R(m) = m²/(m² - d²)` satisfies `(m² - d²)² R(m) R(m - 2) - 2m²(m² - 2m + 2 - d²) R(m - 2)
+ m²(m - 2)² = 0` identically. Reduction of order (the Casoratian is multiplied by `a` at each
step) gives the second solution `P · S`, `S(i) = Σ_{k < i} 1/((m₀ + 2k)² - d²)`, and the chain from
`γ = 0` at `m₀` is `Q = P (1 - K S)` with `K = d²(m₀² - d²)/m₀²` (`tailQ`, `tailQ_rec`).

Since `1/((m₀ + 2k)² - d²) = (1/(2d)) (1/(m₀ - d + 2k) - 1/(m₀ + d + 2k))`, the sum telescopes
over windows of `d` terms (`tailS_tele`): `2d S(i) = W(0) - W(i)` with
`W(i) = Σ_{k < d} 1/(m₀ - d + 2(i + k))`, `W(i) → 0`. Hence the chain stays below `1` for ever
exactly when `K W(0) ≤ 2d` (`tailQ_pos_iff`). At the onset `m₀ = d²/2` this is
`Σ_{k < d} 1/(d² - 2d + 4k) ≤ d/(d² - 4)`, proved by the convexity bound
`1/x ≤ (log(x + 2) - log(x - 2))/4` (the series of `log(1 + t) - log(1 - t)`), the telescoping of
the logarithms, and the polynomial `d⁴ - 16d² + 12 ≥ 0` (`onset_sum_le`).

* `tailQ_pos_onset`: for `d ≥ 4` the chain from `γ = 0` at `m₀ = d²/2` stays in `[0, 1)` for ever.
* `column_onset`: for `d ≥ 4` with `d + 2j₀ = d²/2`, the promise problems for `2 ≤ j ≤ j₀` and the
  `γ = 0` promise at `d + 2j₀` give `U(d + 2j, d + j - 1)` for every `j ≥ 1`.

No `decide`; `omega` only for sizes and budgets.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

variable {X ι : Type}

/-- The dominant solution: `P(m₀ + 2(i + 1)) = P(m₀ + 2i) (m₀ + 2i)²/((m₀ + 2i)² - d²)`. -/
noncomputable def tailP (d m0 : ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => tailP d m0 i * ((m0 + 2 * i) ^ 2 / ((m0 + 2 * i) ^ 2 - d ^ 2))

/-- The partial sums `Σ_{k < i} 1/((m₀ + 2k)² - d²)`. -/
noncomputable def tailS (d m0 : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => tailS d m0 i + 1 / ((m0 + 2 * i) ^ 2 - d ^ 2)

/-- The Casoratian constant `d²(m₀² - d²)/m₀²` of the `γ = 0` start. -/
noncomputable def tailK (d m0 : ℝ) : ℝ := d ^ 2 * (m0 ^ 2 - d ^ 2) / m0 ^ 2

/-- **The `γ = 0` chain in closed form**: `Q = P (1 - K S)`. -/
noncomputable def tailQ (d m0 : ℝ) (i : ℕ) : ℝ :=
  tailP d m0 i * (1 - tailK d m0 * tailS d m0 i)

/-- `1/(m₀ - d + 2n)`. -/
noncomputable def tailF (d m0 : ℝ) (n : ℕ) : ℝ := 1 / (m0 - d + 2 * n)

/-- The window `Σ_{k < d} 1/(m₀ - d + 2(i + k))`. -/
noncomputable def tailW (dn : ℕ) (m0 : ℝ) (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range dn, tailF dn m0 (i + k)

theorem tailQ_zero (d m0 : ℝ) : tailQ d m0 0 = 1 := by
  simp [tailQ, tailP, tailS]

theorem tailQ_one {d m0 : ℝ} (h0 : m0 ≠ 0) (h1 : m0 ^ 2 - d ^ 2 ≠ 0) : tailQ d m0 1 = 1 := by
  have e : tailQ d m0 1 = m0 ^ 2 / (m0 ^ 2 - d ^ 2) *
      (1 - d ^ 2 * (m0 ^ 2 - d ^ 2) / m0 ^ 2 * (1 / (m0 ^ 2 - d ^ 2))) := by
    simp [tailQ, tailP, tailS, tailK]
  rw [e]
  field_simp

/-- The algebra of one step of the closed form. -/
theorem tail_alg (p s K M d : ℝ) (hA : (M - 2) ^ 2 - d ^ 2 ≠ 0) (hB : M ^ 2 - d ^ 2 ≠ 0) :
    p * ((M - 2) ^ 2 / ((M - 2) ^ 2 - d ^ 2)) * (M ^ 2 / (M ^ 2 - d ^ 2)) *
        (1 - K * (s + 1 / ((M - 2) ^ 2 - d ^ 2) + 1 / (M ^ 2 - d ^ 2))) =
      (1 + M ^ 2 * (M - 2) ^ 2 / (M ^ 2 - d ^ 2) ^ 2 - d ^ 4 / (M ^ 2 - d ^ 2) ^ 2) *
          (p * ((M - 2) ^ 2 / ((M - 2) ^ 2 - d ^ 2)) *
            (1 - K * (s + 1 / ((M - 2) ^ 2 - d ^ 2)))) -
        M ^ 2 * (M - 2) ^ 2 / (M ^ 2 - d ^ 2) ^ 2 * (p * (1 - K * s)) := by
  field_simp
  ring

/-- **The closed form solves the linear recurrence** of `next_mobius`. -/
theorem tailQ_rec {d m0 : ℝ} (i : ℕ) (hA : (m0 + 2 * (i : ℝ)) ^ 2 - d ^ 2 ≠ 0)
    (hB : (m0 + 2 * ((i : ℝ) + 1)) ^ 2 - d ^ 2 ≠ 0) :
    tailQ d m0 (i + 2) =
      (1 + mobA d (m0 + 2 * ((i : ℝ) + 1)) - mobB d (m0 + 2 * ((i : ℝ) + 1))) *
          tailQ d m0 (i + 1) -
        mobA d (m0 + 2 * ((i : ℝ) + 1)) * tailQ d m0 i := by
  have hM : m0 + 2 * (i : ℝ) = m0 + 2 * ((i : ℝ) + 1) - 2 := by ring
  have hA' : (m0 + 2 * ((i : ℝ) + 1) - 2) ^ 2 - d ^ 2 ≠ 0 := by
    rw [← hM]
    exact hA
  have h := tail_alg (tailP d m0 i) (tailS d m0 i) (tailK d m0) (m0 + 2 * ((i : ℝ) + 1)) d hA' hB
  rw [← hM] at h
  have e2 : tailQ d m0 (i + 2) = tailP d m0 i * ((m0 + 2 * (i : ℝ)) ^ 2 /
      ((m0 + 2 * (i : ℝ)) ^ 2 - d ^ 2)) * ((m0 + 2 * ((i : ℝ) + 1)) ^ 2 /
      ((m0 + 2 * ((i : ℝ) + 1)) ^ 2 - d ^ 2)) * (1 - tailK d m0 * (tailS d m0 i +
      1 / ((m0 + 2 * (i : ℝ)) ^ 2 - d ^ 2) + 1 / ((m0 + 2 * ((i : ℝ) + 1)) ^ 2 - d ^ 2))) := by
    simp only [tailQ, tailP, tailS]
    push_cast
    ring
  have e1 : tailQ d m0 (i + 1) = tailP d m0 i * ((m0 + 2 * (i : ℝ)) ^ 2 /
      ((m0 + 2 * (i : ℝ)) ^ 2 - d ^ 2)) * (1 - tailK d m0 * (tailS d m0 i +
      1 / ((m0 + 2 * (i : ℝ)) ^ 2 - d ^ 2))) := by
    simp only [tailQ, tailP, tailS]
  rw [e2, e1, h]
  simp only [tailQ, mobA, mobB]
  rw [← hM]

/-- The dominant solution is positive above `d`. -/
theorem tailP_pos {d m0 : ℝ} (hd : 0 ≤ d) (hm : d < m0) : ∀ i, 0 < tailP d m0 i := by
  intro i
  induction i with
  | zero => simp [tailP]
  | succ i ih =>
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h1 : d < m0 + 2 * (i : ℝ) := by linarith
    have h2 : d ^ 2 < (m0 + 2 * (i : ℝ)) ^ 2 := by nlinarith
    have h3 : 0 < (m0 + 2 * (i : ℝ)) ^ 2 := by nlinarith
    simp only [tailP]
    exact mul_pos ih (div_pos h3 (by linarith))

/-- The window moves by one step. -/
theorem tailW_shift (dn : ℕ) (m0 : ℝ) (i : ℕ) :
    tailW dn m0 i + tailF dn m0 (i + dn) = tailW dn m0 (i + 1) + tailF dn m0 i := by
  unfold tailW
  have h1 : ∑ k ∈ Finset.range (dn + 1), tailF dn m0 (i + k) =
      ∑ k ∈ Finset.range dn, tailF dn m0 (i + k) + tailF dn m0 (i + dn) :=
    Finset.sum_range_succ _ _
  have h2 : ∑ k ∈ Finset.range (dn + 1), tailF dn m0 (i + k) =
      ∑ k ∈ Finset.range dn, tailF dn m0 (i + (k + 1)) + tailF dn m0 i :=
    Finset.sum_range_succ' _ _
  have h3 : ∑ k ∈ Finset.range dn, tailF dn m0 (i + (k + 1)) =
      ∑ k ∈ Finset.range dn, tailF dn m0 (i + 1 + k) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [show i + (k + 1) = i + 1 + k by omega]
  linarith

/-- **The telescoping of the partial sums**: `2d S(i) = W(0) - W(i)`. -/
theorem tailS_tele {dn : ℕ} {m0 : ℝ} (hm : (dn : ℝ) < m0) (i : ℕ) :
    2 * (dn : ℝ) * tailS dn m0 i = tailW dn m0 0 - tailW dn m0 i := by
  induction i with
  | zero => simp [tailS]
  | succ i ih =>
    have hs := tailW_shift dn m0 i
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hd : (0 : ℝ) ≤ dn := Nat.cast_nonneg dn
    have h1 : m0 - dn + 2 * (i : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have h2 : m0 - dn + 2 * ((i : ℝ) + dn) ≠ 0 := ne_of_gt (by linarith)
    have h3 : (m0 + 2 * (i : ℝ)) ^ 2 - (dn : ℝ) ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
    have hf : tailF dn m0 i - tailF dn m0 (i + dn) =
        2 * dn / ((m0 + 2 * (i : ℝ)) ^ 2 - (dn : ℝ) ^ 2) := by
      unfold tailF
      push_cast
      rw [div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
      ring
    simp only [tailS]
    rw [mul_add, ih, mul_one_div]
    linarith

/-- The window is positive. -/
theorem tailW_pos {dn : ℕ} {m0 : ℝ} (hdn : 0 < dn) (hm : (dn : ℝ) < m0) (i : ℕ) :
    0 < tailW dn m0 i := by
  unfold tailW
  apply Finset.sum_pos
  · intro k _
    unfold tailF
    have : (0 : ℝ) ≤ ((i + k : ℕ) : ℝ) := Nat.cast_nonneg _
    exact div_pos one_pos (by linarith)
  · exact ⟨0, Finset.mem_range.2 hdn⟩

/-- The window tends to `0`: `W(i) ≤ d/(m₀ - d + 2i)`. -/
theorem tailW_le {dn : ℕ} {m0 : ℝ} (hm : (dn : ℝ) < m0) (i : ℕ) :
    tailW dn m0 i ≤ dn / (m0 - dn + 2 * i) := by
  unfold tailW tailF
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hpos : 0 < m0 - dn + 2 * (i : ℝ) := by linarith
  calc ∑ k ∈ Finset.range dn, 1 / (m0 - dn + 2 * ((i + k : ℕ) : ℝ))
      ≤ ∑ _k ∈ Finset.range dn, 1 / (m0 - dn + 2 * (i : ℝ)) := by
        apply Finset.sum_le_sum
        intro k _
        apply one_div_le_one_div_of_le hpos
        push_cast
        have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
        linarith
    _ = dn / (m0 - dn + 2 * i) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]

theorem tailK_pos {dn : ℕ} {m0 : ℝ} (hdn : 0 < dn) (hm : (dn : ℝ) < m0) : 0 < tailK dn m0 := by
  unfold tailK
  have hd : (0 : ℝ) < dn := by exact_mod_cast hdn
  have h1 : (dn : ℝ) ^ 2 < m0 ^ 2 := by nlinarith
  exact div_pos (mul_pos (by positivity) (by linarith)) (by nlinarith)

/-- **The positive side**: `K W(0) ≤ 2d` keeps the chain below `1` for ever. -/
theorem tailQ_pos {dn : ℕ} {m0 : ℝ} (hdn : 0 < dn) (hm : (dn : ℝ) < m0)
    (hL : tailK dn m0 * tailW dn m0 0 ≤ 2 * dn) : ∀ i, 0 < tailQ dn m0 i := by
  intro i
  have hd : (0 : ℝ) < dn := by exact_mod_cast hdn
  have hP := tailP_pos (le_of_lt hd) hm i
  have hT := tailS_tele hm i
  have hW := tailW_pos hdn hm i
  have hK := tailK_pos hdn hm
  have h1 : 2 * (dn : ℝ) * tailS dn m0 i < tailW dn m0 0 := by linarith
  have h2 : 2 * (dn : ℝ) * (tailK dn m0 * tailS dn m0 i) < 2 * (dn : ℝ) * 1 := by
    calc 2 * (dn : ℝ) * (tailK dn m0 * tailS dn m0 i)
        = tailK dn m0 * (2 * (dn : ℝ) * tailS dn m0 i) := by ring
      _ < tailK dn m0 * tailW dn m0 0 := mul_lt_mul_of_pos_left h1 hK
      _ ≤ 2 * (dn : ℝ) * 1 := by linarith
  have h3 : tailK dn m0 * tailS dn m0 i < 1 := lt_of_mul_lt_mul_left h2 (by positivity)
  unfold tailQ
  exact mul_pos hP (by linarith)

/-- **The negative side**: `K W(0) > 2d` sends the chain to `γ ≥ 1` after finitely many steps. -/
theorem tailQ_neg_of_gt {dn : ℕ} {m0 : ℝ} (hdn : 0 < dn) (hm : (dn : ℝ) < m0)
    (hL : 2 * dn < tailK dn m0 * tailW dn m0 0) : ∃ i, tailQ dn m0 i < 0 := by
  have hd : (0 : ℝ) < dn := by exact_mod_cast hdn
  have hK := tailK_pos hdn hm
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (tailK dn m0 * tailW dn m0 0 - 2 * dn) / tailK dn m0 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact div_pos (by linarith) hK
  have hKe : tailK dn m0 * ε = tailK dn m0 * tailW dn m0 0 - 2 * dn := by
    rw [hε]
    field_simp
  obtain ⟨i, hi⟩ := exists_nat_gt (dn / ε)
  refine ⟨i, ?_⟩
  have hi0 : (0 : ℝ) < i := lt_of_le_of_lt (div_nonneg (le_of_lt hd) (le_of_lt hε0)) hi
  have hdi : (dn : ℝ) < i * ε := (div_lt_iff₀ hε0).1 hi
  have h1 : tailW dn m0 i < ε := by
    calc tailW dn m0 i ≤ dn / (m0 - dn + 2 * i) := tailW_le hm i
      _ ≤ dn / (2 * i) := by
          rw [div_le_div_iff₀ (by linarith) (by positivity)]
          nlinarith
      _ < ε := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
  have hT := tailS_tele hm i
  have h2 : 2 * (dn : ℝ) * 1 < 2 * (dn : ℝ) * (tailK dn m0 * tailS dn m0 i) := by
    calc 2 * (dn : ℝ) * 1 = tailK dn m0 * (tailW dn m0 0 - ε) := by
          rw [mul_sub, hKe]
          ring
      _ < tailK dn m0 * (tailW dn m0 0 - tailW dn m0 i) := by
          refine mul_lt_mul_of_pos_left ?_ hK
          linarith
      _ = 2 * (dn : ℝ) * (tailK dn m0 * tailS dn m0 i) := by
          rw [← hT]
          ring
  have h3 : 1 < tailK dn m0 * tailS dn m0 i := lt_of_mul_lt_mul_left h2 (by positivity)
  have hP := tailP_pos (le_of_lt hd) hm i
  unfold tailQ
  exact mul_neg_of_pos_of_neg hP (by linarith)

/-- **The exact law of the `γ = 0` start**: the chain from `γ = 0` at `m₀ > d` stays below `1`
for ever if and only if `K W(0) ≤ 2d`. -/
theorem tailQ_pos_iff {dn : ℕ} {m0 : ℝ} (hdn : 0 < dn) (hm : (dn : ℝ) < m0) :
    (∀ i, 0 < tailQ dn m0 i) ↔ tailK dn m0 * tailW dn m0 0 ≤ 2 * dn := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨i, hi⟩ := tailQ_neg_of_gt hdn hm (lt_of_not_ge hc)
    linarith [h i]
  · exact tailQ_pos hdn hm

/-- The convexity bound `1/x ≤ (log(x + 2) - log(x - 2))/4`. -/
theorem inv_le_log_gap {x : ℝ} (hx : 2 < x) :
    1 / x ≤ (Real.log (x + 2) - Real.log (x - 2)) / 4 := by
  have hx0 : 0 < x := by linarith
  have ht0 : 0 ≤ 2 / x := div_nonneg (by norm_num) (le_of_lt hx0)
  have ht1 : |2 / x| < 1 := by
    rw [abs_of_nonneg ht0, div_lt_one hx0]
    exact hx
  have hS := Real.hasSum_log_sub_log_of_abs_lt_one ht1
  have h1 := sum_le_hasSum (Finset.range 1)
    (fun k _ => mul_nonneg (by positivity) (pow_nonneg ht0 _)) hS
  have h0 : ∑ k ∈ Finset.range 1, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (2 / x) ^ (2 * k + 1) =
      2 * (2 / x) := by
    rw [Finset.sum_range_one]
    push_cast
    ring
  rw [h0] at h1
  have e1 : 1 + 2 / x = (x + 2) / x := by field_simp
  have e2 : 1 - 2 / x = (x - 2) / x := by field_simp
  rw [e1, e2, Real.log_div (by linarith) (by linarith),
    Real.log_div (by linarith) (by linarith)] at h1
  have e3 : 1 / x = 2 * (2 / x) / 4 := by ring
  rw [e3]
  linarith

/-- The logarithms telescope over the onset sum. -/
theorem onset_sum_le_log {d : ℝ} (hd : 4 ≤ d) (n : ℕ) :
    ∑ k ∈ Finset.range n, 1 / (d ^ 2 - 2 * d + 4 * (k : ℝ)) ≤
      (Real.log (d ^ 2 - 2 * d - 2 + 4 * (n : ℝ)) - Real.log (d ^ 2 - 2 * d - 2)) / 4 := by
  have hc : 2 < d ^ 2 - 2 * d := by nlinarith
  calc ∑ k ∈ Finset.range n, 1 / (d ^ 2 - 2 * d + 4 * (k : ℝ))
      ≤ ∑ k ∈ Finset.range n, (Real.log (d ^ 2 - 2 * d - 2 + 4 * ((k + 1 : ℕ) : ℝ)) -
          Real.log (d ^ 2 - 2 * d - 2 + 4 * (k : ℝ))) / 4 := by
        apply Finset.sum_le_sum
        intro k _
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have h := inv_le_log_gap (x := d ^ 2 - 2 * d + 4 * (k : ℝ)) (by linarith)
        have e1 : d ^ 2 - 2 * d + 4 * (k : ℝ) + 2 = d ^ 2 - 2 * d - 2 + 4 * ((k + 1 : ℕ) : ℝ) := by
          push_cast
          ring
        have e2 : d ^ 2 - 2 * d + 4 * (k : ℝ) - 2 = d ^ 2 - 2 * d - 2 + 4 * (k : ℝ) := by ring
        rw [e1, e2] at h
        exact h
    _ = (Real.log (d ^ 2 - 2 * d - 2 + 4 * (n : ℝ)) - Real.log (d ^ 2 - 2 * d - 2)) / 4 := by
        rw [← Finset.sum_div,
          Finset.sum_range_sub (fun k : ℕ => Real.log (d ^ 2 - 2 * d - 2 + 4 * (k : ℝ))) n]
        simp

/-- The series bound `log(1 + t) - log(1 - t) ≤ (2/3) t/(1 - t²) + (4/3) t` on `[0, 1)`. -/
theorem log_ratio_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    Real.log (1 + t) - Real.log (1 - t) ≤ 2 / 3 * (t / (1 - t ^ 2)) + 4 / 3 * t := by
  have ht : |t| < 1 := by
    rw [abs_of_nonneg h0]
    exact h1
  have hS := Real.hasSum_log_sub_log_of_abs_lt_one ht
  have ht2 : t ^ 2 < 1 := by nlinarith
  have hG := (hasSum_geometric_of_lt_one (sq_nonneg t) ht2).mul_left (2 / 3 * t)
  have hI := hasSum_ite_eq (0 : ℕ) (4 / 3 * t)
  have hT := hG.add hI
  have hle : ∀ k : ℕ, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * t ^ (2 * k + 1) ≤
      2 / 3 * t * (t ^ 2) ^ k + (if k = 0 then 4 / 3 * t else 0) := by
    intro k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [if_pos rfl]
      have e : (2 : ℝ) * (1 / (2 * ((0 : ℕ) : ℝ) + 1)) * t ^ (2 * 0 + 1) =
          2 / 3 * t * (t ^ 2) ^ 0 + 4 / 3 * t := by
        push_cast
        ring
      exact le_of_eq e
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [if_neg (by omega), add_zero]
      have hp : t ^ (2 * k + 1) = t * (t ^ 2) ^ k := by
        rw [← pow_mul, pow_succ]
        ring
      rw [hp]
      have hq : 0 ≤ t * (t ^ 2) ^ k := mul_nonneg h0 (pow_nonneg (sq_nonneg t) k)
      have hc : (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) ≤ 2 / 3 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hc hq]
  have h := hasSum_le hle hS hT
  have e : 2 / 3 * t * (1 - t ^ 2)⁻¹ = 2 / 3 * (t / (1 - t ^ 2)) := by ring
  linarith

/-- **The onset sum**: `Σ_{k < d} 1/(d² - 2d + 4k) ≤ d/(d² - 4)` for `d ≥ 4`. -/
theorem onset_sum_le {d : ℝ} (hd : 4 ≤ d) (n : ℕ) (hn : (n : ℝ) = d) :
    ∑ k ∈ Finset.range n, 1 / (d ^ 2 - 2 * d + 4 * (k : ℝ)) ≤ d / (d ^ 2 - 4) := by
  have h1 := onset_sum_le_log hd n
  rw [hn] at h1
  have hq : 0 < d ^ 2 - 2 := by nlinarith
  have hq' : d ^ 2 - 2 ≠ 0 := ne_of_gt hq
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * d / (d ^ 2 - 2) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact div_nonneg (by linarith) (le_of_lt hq)
  have ht1 : t < 1 := by
    rw [ht, div_lt_one hq]
    nlinarith
  have e1 : d ^ 2 - 2 * d - 2 + 4 * d = (d ^ 2 - 2) * (1 + t) := by
    rw [ht]
    field_simp
    ring
  have e2 : d ^ 2 - 2 * d - 2 = (d ^ 2 - 2) * (1 - t) := by
    rw [ht]
    field_simp
    ring
  rw [e1, e2, Real.log_mul hq' (by linarith), Real.log_mul hq' (by linarith)] at h1
  have h2 := log_ratio_le ht0 ht1
  have hr : 0 < d ^ 4 - 8 * d ^ 2 + 4 := by nlinarith
  have hr' : d ^ 4 - 8 * d ^ 2 + 4 ≠ 0 := ne_of_gt hr
  have h4 : 0 < d ^ 2 - 4 := by nlinarith
  have h4' : d ^ 2 - 4 ≠ 0 := ne_of_gt h4
  have e3 : t / (1 - t ^ 2) = 2 * d * (d ^ 2 - 2) / (d ^ 4 - 8 * d ^ 2 + 4) := by
    rw [ht]
    field_simp
    ring
  have h5 : 2 / 3 * (t / (1 - t ^ 2)) + 4 / 3 * t = 4 * ((d * (d ^ 2 - 2) /
      (d ^ 4 - 8 * d ^ 2 + 4) + 2 * d / (d ^ 2 - 2)) / 3) := by
    rw [e3, ht]
    ring
  have hd16 : 16 ≤ d ^ 2 := by nlinarith
  have hnum : 0 ≤ d ^ 4 - 16 * d ^ 2 + 12 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hd16) (sq_nonneg d)]
  have hfin : d * (d ^ 2 - 2) / (d ^ 4 - 8 * d ^ 2 + 4) + 2 * d / (d ^ 2 - 2) ≤
      3 * (d / (d ^ 2 - 4)) := by
    rw [mul_div_assoc', div_add_div _ _ hr' hq', div_le_div_iff₀ (mul_pos hr hq) h4]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) hnum]
  linarith

/-- **The exact tail at the onset**: for `d ≥ 4` the chain from `γ = 0` at `m₀ = d²/2` stays in
`[0, 1)` for ever. -/
theorem tailQ_pos_onset {dn : ℕ} (hd : 4 ≤ dn) : ∀ i, 0 < tailQ dn ((dn : ℝ) ^ 2 / 2) i := by
  have hd' : (4 : ℝ) ≤ dn := by exact_mod_cast hd
  have hm : (dn : ℝ) < (dn : ℝ) ^ 2 / 2 := by nlinarith
  apply tailQ_pos (by omega) hm
  have hK : tailK dn ((dn : ℝ) ^ 2 / 2) = (dn : ℝ) ^ 2 - 4 := by
    unfold tailK
    have : (dn : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hW : tailW dn ((dn : ℝ) ^ 2 / 2) 0 =
      2 * ∑ k ∈ Finset.range dn, 1 / ((dn : ℝ) ^ 2 - 2 * dn + 4 * (k : ℝ)) := by
    unfold tailW tailF
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Nat.zero_add,
      show (dn : ℝ) ^ 2 / 2 - dn + 2 * (k : ℝ) = ((dn : ℝ) ^ 2 - 2 * dn + 4 * k) / 2 by ring,
      one_div_div, mul_one_div]
  rw [hK, hW]
  have hS := onset_sum_le hd' dn rfl
  have h4 : 0 < (dn : ℝ) ^ 2 - 4 := by nlinarith
  have h5 : ((dn : ℝ) ^ 2 - 4) * (dn / ((dn : ℝ) ^ 2 - 4)) = dn := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left hS (le_of_lt h4)]

/-- **The column from the window**: for `d ≥ 4` with `d + 2j₀ = d²/2`, the promise problems for
`2 ≤ j ≤ j₀` and the `γ = 0` promise at `d + 2j₀` give `U(d + 2j, d + j - 1)` for every `j ≥ 1`. -/
theorem column_onset [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {d : ℕ}
    (hf : IsUnb χ f d) (hd : 4 ≤ d) {j0 : ℕ} (hj0 : 2 * (d + 2 * j0) = d ^ 2)
    (hP : ∀ j, 2 ≤ j → j ≤ j0 → ∃ b, 1 ≤ b ∧ b ≤ d + 2 * j ∧ Prom χ f d j b)
    (hZ : Prom χ f d j0 (d + 2 * j0)) :
    ∀ j, 1 ≤ j → U χ f (d + 2 * j) (d + j - 1) := by
  intro j hj
  have hj02 : 2 ≤ j0 := by nlinarith [Nat.mul_le_mul_right d hd]
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : (2 : ℝ) * ((d : ℝ) + 2 * (j0 : ℝ)) = (d : ℝ) ^ 2 := by exact_mod_cast hj0
  have hcast : (((d + 2 * j0 : ℕ) : ℝ)) = (d : ℝ) ^ 2 / 2 := by
    push_cast
    linarith
  have hgt : (d : ℝ) < (d : ℝ) ^ 2 / 2 := by nlinarith
  refine column_linear hχ hf (by omega) hj02 hP hZ (tailQ d (((d + 2 * j0 : ℕ) : ℝ)))
    (tailQ_zero _ _) (tailQ_one ?_ ?_) (fun i => ?_) j (fun k _ => ?_) j hj (by omega)
  · rw [hcast]
    positivity
  · rw [hcast]
    have : (d : ℝ) ^ 2 < ((d : ℝ) ^ 2 / 2) ^ 2 := by nlinarith
    exact ne_of_gt (by linarith)
  · have e : ((d + 2 * j0 + 2 * (i + 1) : ℕ) : ℝ) =
        ((d + 2 * j0 : ℕ) : ℝ) + 2 * ((i : ℝ) + 1) := by
      push_cast
      ring
    rw [e]
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    refine tailQ_rec i ?_ ?_
    · rw [hcast]
      exact ne_of_gt (by nlinarith)
    · rw [hcast]
      exact ne_of_gt (by nlinarith)
  · rw [hcast]
    exact tailQ_pos_onset hd k

end ExactGapFamilyTwo

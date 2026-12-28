import ZarembaSeven.InsertionPairs

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The root law of two inserted letters.

For a form `f = c Q ^ 2 + d Q B + e B ^ 2` with seven dividing neither `c` nor `d ^ 2 - 4 c e`,
two primitive rows with `7 ^ n ∣ f`, `n ≥ 1`, on one branch modulo seven have `7 ^ n` dividing
the cross term `D = Q₁ B₂ - Q₂ B₁` (`form_branch_cross_dvd`): `B₂ ^ 2 f₁ - B₁ ^ 2 f₂ = D S` and
seven does not divide `S`. The window of the pair `(1, 4)`, `b_x ≤ q_x < 2 b_x`, with
`7 μ b_x ^ 2 ≤ 8 * 7 ^ n` bounds `|D|` below `7 ^ n`, or below `2 * 7 ^ n` with `D` even when
`μ = 1`; the window of `(2, 3)`, `b_x ≤ q_x`, `2 q_x ≤ 3 b_x`, with `7 b_x ^ 2 ≤ 6 * 7 ^ n` bounds
`2 |D|` below `7 ^ n`. So `D = 0`: at each level `a ≥ 2` each of the two classes has at most one
member per branch (`pair_one_four_branch_unique`, `pair_two_three_branch_unique`), with the
branches `q_x ≡ b_x`, `q_x ≡ 3 b_x` for `(1, 4)` and `q_x ≡ b_x`, `q_x ≡ 2 b_x` for `(2, 3)`
(`pair_one_four_branch`, `pair_two_three_branch`).

Decide sites: none. -/

/-- A multiple of `M > 0` strictly between `-M` and `M` is zero. -/
theorem cross_eq_zero_of_dvd (M D : ℤ) (hM : 0 < M) (h : M ∣ D) (h1 : -M < D) (h2 : D < M) :
    D = 0 := by
  obtain ⟨k, rfl⟩ := h
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have hk' : k ≤ -1 := by omega
    nlinarith
  · rw [hk, mul_zero]
  · have hk' : 1 ≤ k := by omega
    nlinarith

/-- Two primitive rows with positive second entries and zero cross term are equal. -/
theorem rows_eq_of_cross_eq_zero (Q₁ B₁ Q₂ B₂ : ℤ) (h₁ : IsCoprime Q₁ B₁)
    (h₂ : IsCoprime Q₂ B₂) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (h : Q₁ * B₂ - Q₂ * B₁ = 0) :
    Q₁ = Q₂ ∧ B₁ = B₂ := by
  have e : Q₁ * B₂ = Q₂ * B₁ := by linarith
  have d1 : B₁ ∣ B₂ := h₁.symm.dvd_of_dvd_mul_left ⟨Q₂, by rw [e]; ring⟩
  have d2 : B₂ ∣ B₁ := h₂.symm.dvd_of_dvd_mul_left ⟨Q₁, by rw [← e]; ring⟩
  have hB : B₁ = B₂ := Int.dvd_antisymm hB₁.le hB₂.le d1 d2
  have e2 : (Q₁ - Q₂) * B₁ = 0 := by linear_combination e + Q₁ * hB
  rcases mul_eq_zero.mp e2 with h0 | h0
  · exact ⟨by linarith, hB⟩
  · exact absurd h0 hB₁.ne'

/-- On one branch modulo seven, two primitive rows whose values of a form
`c Q ^ 2 + d Q B + e B ^ 2` are divisible by `7 ^ n`, `n ≥ 1`, with seven dividing neither `c` nor
the discriminant, have `7 ^ n` dividing their cross term. -/
theorem form_branch_cross_dvd (c d e : ℤ) (hc : ¬ (7 : ℤ) ∣ c)
    (hΔ : ¬ (7 : ℤ) ∣ d ^ 2 - 4 * c * e) (n : ℕ) (hn : 1 ≤ n) (Q₁ B₁ Q₂ B₂ : ℤ)
    (h₁ : IsCoprime Q₁ B₁) (h₂ : IsCoprime Q₂ B₂)
    (hf₁ : (7 : ℤ) ^ n ∣ c * Q₁ ^ 2 + d * Q₁ * B₁ + e * B₁ ^ 2)
    (hf₂ : (7 : ℤ) ^ n ∣ c * Q₂ ^ 2 + d * Q₂ * B₂ + e * B₂ ^ 2)
    (h7 : (7 : ℤ) ∣ Q₁ * B₂ - Q₂ * B₁) : (7 : ℤ) ^ n ∣ Q₁ * B₂ - Q₂ * B₁ := by
  have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have h7n : (7 : ℤ) ∣ 7 ^ n := dvd_pow_self 7 (by omega)
  have hB : ∀ Q B : ℤ, IsCoprime Q B → (7 : ℤ) ∣ c * Q ^ 2 + d * Q * B + e * B ^ 2 →
      ¬ (7 : ℤ) ∣ B := by
    intro Q B hQB hf hB
    have hcQ : (7 : ℤ) ∣ c * Q ^ 2 := by
      have e1 : c * Q ^ 2 = (c * Q ^ 2 + d * Q * B + e * B ^ 2) - B * (d * Q + e * B) := by
        ring
      rw [e1]
      exact dvd_sub hf (dvd_mul_of_dvd_left hB _)
    rcases hp.dvd_or_dvd hcQ with h | h
    · exact hc h
    · exact hp.not_isUnit (hQB.isUnit_of_dvd' (hp.dvd_of_dvd_pow h) hB)
  have hB₁ := hB Q₁ B₁ h₁ (h7n.trans hf₁)
  have hB₂ := hB Q₂ B₂ h₂ (h7n.trans hf₂)
  have hR : ¬ (7 : ℤ) ∣ 2 * c * Q₂ + d * B₂ := by
    intro hR
    have e1 : (d ^ 2 - 4 * c * e) * B₂ ^ 2 = (2 * c * Q₂ + d * B₂) ^ 2
        - 4 * c * (c * Q₂ ^ 2 + d * Q₂ * B₂ + e * B₂ ^ 2) := by ring
    have h' : (7 : ℤ) ∣ (d ^ 2 - 4 * c * e) * B₂ ^ 2 := by
      rw [e1]
      exact dvd_sub (dvd_pow hR two_ne_zero) (dvd_mul_of_dvd_right (h7n.trans hf₂) _)
    rcases hp.dvd_or_dvd h' with h | h
    · exact hΔ h
    · exact hB₂ (hp.dvd_of_dvd_pow h)
  have hS : ¬ (7 : ℤ) ∣ c * (Q₁ * B₂ + Q₂ * B₁) + d * B₁ * B₂ := by
    intro hS
    have e1 : B₁ * (2 * c * Q₂ + d * B₂) =
        (c * (Q₁ * B₂ + Q₂ * B₁) + d * B₁ * B₂) - c * (Q₁ * B₂ - Q₂ * B₁) := by ring
    have h' : (7 : ℤ) ∣ B₁ * (2 * c * Q₂ + d * B₂) := by
      rw [e1]
      exact dvd_sub hS (dvd_mul_of_dvd_right h7 _)
    rcases hp.dvd_or_dvd h' with h | h
    · exact hB₁ h
    · exact hR h
  have hcop : IsCoprime ((7 : ℤ) ^ n) (c * (Q₁ * B₂ + Q₂ * B₁) + d * B₁ * B₂) :=
    ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hS).pow_left
  have hprod : (7 : ℤ) ^ n ∣ (Q₁ * B₂ - Q₂ * B₁) * (c * (Q₁ * B₂ + Q₂ * B₁) + d * B₁ * B₂) := by
    have e1 : (Q₁ * B₂ - Q₂ * B₁) * (c * (Q₁ * B₂ + Q₂ * B₁) + d * B₁ * B₂) =
        B₂ ^ 2 * (c * Q₁ ^ 2 + d * Q₁ * B₁ + e * B₁ ^ 2)
          - B₁ ^ 2 * (c * Q₂ ^ 2 + d * Q₂ * B₂ + e * B₂ ^ 2) := by ring
    rw [e1]
    exact dvd_sub (dvd_mul_of_dvd_right hf₁ _) (dvd_mul_of_dvd_right hf₂ _)
  exact hcop.dvd_of_dvd_mul_right hprod

/-- The rows of the pair `(1, 4)`: two primitive rows in the window `B ≤ Q < 2 B` with
`μ (Q ^ 2 - 4 Q B - 4 B ^ 2) = -8 * 7 ^ n`, `μ ∈ {1, 2, 4, 8}`, `n ≥ 1`, on one branch modulo seven
are equal. -/
theorem one_four_rows_eq (n : ℕ) (hn : 1 ≤ n) (μ₁ μ₂ Q₁ B₁ Q₂ B₂ : ℤ)
    (hμ₁ : μ₁ = 1 ∨ μ₁ = 2 ∨ μ₁ = 4 ∨ μ₁ = 8) (hμ₂ : μ₂ = 1 ∨ μ₂ = 2 ∨ μ₂ = 4 ∨ μ₂ = 8)
    (hc₁ : IsCoprime Q₁ B₁) (hc₂ : IsCoprime Q₂ B₂) (hB₁ : 1 ≤ B₁) (hBQ₁ : B₁ ≤ Q₁)
    (hQB₁ : Q₁ < 2 * B₁) (hB₂ : 1 ≤ B₂) (hBQ₂ : B₂ ≤ Q₂) (hQB₂ : Q₂ < 2 * B₂)
    (hn₁ : μ₁ * (Q₁ ^ 2 - 4 * Q₁ * B₁ - 4 * B₁ ^ 2) = -(8 * 7 ^ n))
    (hn₂ : μ₂ * (Q₂ ^ 2 - 4 * Q₂ * B₂ - 4 * B₂ ^ 2) = -(8 * 7 ^ n))
    (hbr : (7 : ℤ) ∣ Q₁ * B₂ - Q₂ * B₁) : Q₁ = Q₂ ∧ B₁ = B₂ := by
  have hN : (0 : ℤ) < 7 ^ n := by positivity
  have hf : ∀ μ Q B : ℤ, (μ = 1 ∨ μ = 2 ∨ μ = 4 ∨ μ = 8) →
      μ * (Q ^ 2 - 4 * Q * B - 4 * B ^ 2) = -(8 * 7 ^ n) →
      (7 : ℤ) ^ n ∣ 1 * Q ^ 2 + (-4) * Q * B + (-4) * B ^ 2 := by
    intro μ Q B hμ h
    rcases hμ with rfl | rfl | rfl | rfl
    · exact ⟨-8, by linear_combination h⟩
    · exact ⟨-4, mul_left_cancel₀ two_ne_zero (by linear_combination h)⟩
    · exact ⟨-2, mul_left_cancel₀ four_ne_zero (by linear_combination h)⟩
    · exact ⟨-1, mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) (by linear_combination h)⟩
  have hs : ∀ μ Q B : ℤ, (μ = 1 ∨ μ = 2 ∨ μ = 4 ∨ μ = 8) → 1 ≤ B → B ≤ Q → Q < 2 * B →
      μ * (Q ^ 2 - 4 * Q * B - 4 * B ^ 2) = -(8 * 7 ^ n) → 7 * μ * B ^ 2 ≤ 8 * 7 ^ n := by
    intro μ Q B hμ hB hBQ hQB h
    have hμ0 : 0 < μ := by rcases hμ with rfl | rfl | rfl | rfl <;> norm_num
    have h1 : (Q - B) * (Q - 3 * B) ≤ 0 := by
      have h2 := mul_le_mul_of_nonneg_left (show Q - 3 * B ≤ 0 by linarith)
        (show (0 : ℤ) ≤ Q - B by linarith)
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 hμ0.le
    linarith
  have hD := form_branch_cross_dvd 1 (-4) (-4) (by norm_num) (by norm_num) n hn Q₁ B₁ Q₂ B₂ hc₁
    hc₂ (hf μ₁ Q₁ B₁ hμ₁ hn₁) (hf μ₂ Q₂ B₂ hμ₂ hn₂) hbr
  have hs₁ := hs μ₁ Q₁ B₁ hμ₁ hB₁ hBQ₁ hQB₁ hn₁
  have hs₂ := hs μ₂ Q₂ B₂ hμ₂ hB₂ hBQ₂ hQB₂ hn₂
  have hμ₁0 : 1 ≤ μ₁ := by rcases hμ₁ with rfl | rfl | rfl | rfl <;> norm_num
  have hμ₂0 : 1 ≤ μ₂ := by rcases hμ₂ with rfl | rfl | rfl | rfl <;> norm_num
  have p1 := mul_lt_mul_of_pos_right hQB₁ (show (0 : ℤ) < B₂ by linarith)
  have p2 := mul_le_mul_of_nonneg_right hBQ₂ (show (0 : ℤ) ≤ B₁ by linarith)
  have p3 := mul_le_mul_of_nonneg_right hBQ₁ (show (0 : ℤ) ≤ B₂ by linarith)
  have p4 := mul_lt_mul_of_pos_right hQB₂ (show (0 : ℤ) < B₁ by linarith)
  have hDu : Q₁ * B₂ - Q₂ * B₁ < B₁ * B₂ := by linarith
  have hDl : -(B₁ * B₂) < Q₁ * B₂ - Q₂ * B₁ := by linarith
  have hBB : (0 : ℤ) ≤ B₁ * B₂ := by nlinarith
  have hP := mul_le_mul hs₁ hs₂ (by nlinarith) (by positivity)
  have hD0 : Q₁ * B₂ - Q₂ * B₁ = 0 := by
    rcases (show (μ₁ = 1 ∧ μ₂ = 1) ∨ 2 ≤ μ₁ * μ₂ by
        rcases hμ₁ with rfl | rfl | rfl | rfl <;> rcases hμ₂ with rfl | rfl | rfl | rfl <;>
          norm_num) with ⟨rfl, rfl⟩ | h2
    · have hev : ∀ Q B : ℤ, 1 * (Q ^ 2 - 4 * Q * B - 4 * B ^ 2) = -(8 * 7 ^ n) → (2 : ℤ) ∣ Q := by
        intro Q B h
        have h' : (2 : ℤ) ∣ Q ^ 2 :=
          ⟨2 * Q * B + 2 * B ^ 2 - 4 * 7 ^ n, by linear_combination h⟩
        exact Int.prime_two.dvd_of_dvd_pow h'
      have h2D : (2 : ℤ) ∣ Q₁ * B₂ - Q₂ * B₁ :=
        dvd_sub (dvd_mul_of_dvd_left (hev Q₁ B₁ hn₁) _) (dvd_mul_of_dvd_left (hev Q₂ B₂ hn₂) _)
      have hcop : IsCoprime (2 : ℤ) (7 ^ n) :=
        (show IsCoprime (2 : ℤ) 7 from ⟨-3, 1, by norm_num⟩).pow_right
      have hM := hcop.mul_dvd h2D hD
      have hlt : B₁ * B₂ < 2 * 7 ^ n := by
        by_contra hcon0
        have hcon := not_lt.mp hcon0
        have h' := mul_le_mul hcon hcon (by positivity) hBB
        nlinarith
      exact cross_eq_zero_of_dvd (2 * 7 ^ n) _ (by positivity) hM (by linarith) (by linarith)
    · have hlt : B₁ * B₂ < 7 ^ n := by
        by_contra hcon0
        have hcon := not_lt.mp hcon0
        have h' := mul_le_mul hcon hcon hN.le hBB
        have h'' := mul_le_mul_of_nonneg_right h2 (mul_nonneg (sq_nonneg B₁) (sq_nonneg B₂))
        nlinarith [mul_pos hN hN]
      exact cross_eq_zero_of_dvd (7 ^ n) _ hN hD (by linarith) (by linarith)
  exact rows_eq_of_cross_eq_zero Q₁ B₁ Q₂ B₂ hc₁ hc₂ (by linarith) (by linarith) hD0

/-- The rows of the pair `(2, 3)`: two primitive rows in the window `B ≤ Q`, `2 Q ≤ 3 B` with
`μ (2 Q ^ 2 - 6 Q B - 3 B ^ 2) = 6 * 7 ^ n`, `μ ≤ -1`, `μ ∣ 6`, `n ≥ 1`, on one branch modulo seven
are equal. -/
theorem two_three_rows_eq (n : ℕ) (hn : 1 ≤ n) (μ₁ μ₂ Q₁ B₁ Q₂ B₂ : ℤ) (hμ₁ : μ₁ ≤ -1)
    (hd₁ : μ₁ ∣ 6) (hμ₂ : μ₂ ≤ -1) (hd₂ : μ₂ ∣ 6) (hc₁ : IsCoprime Q₁ B₁)
    (hc₂ : IsCoprime Q₂ B₂) (hB₁ : 1 ≤ B₁) (hBQ₁ : B₁ ≤ Q₁) (hQB₁ : 2 * Q₁ ≤ 3 * B₁)
    (hB₂ : 1 ≤ B₂) (hBQ₂ : B₂ ≤ Q₂) (hQB₂ : 2 * Q₂ ≤ 3 * B₂)
    (hn₁ : μ₁ * (2 * Q₁ ^ 2 - 6 * Q₁ * B₁ - 3 * B₁ ^ 2) = 6 * 7 ^ n)
    (hn₂ : μ₂ * (2 * Q₂ ^ 2 - 6 * Q₂ * B₂ - 3 * B₂ ^ 2) = 6 * 7 ^ n)
    (hbr : (7 : ℤ) ∣ Q₁ * B₂ - Q₂ * B₁) : Q₁ = Q₂ ∧ B₁ = B₂ := by
  have hN : (0 : ℤ) < 7 ^ n := by positivity
  have hf : ∀ μ Q B : ℤ, μ ≤ -1 → μ ∣ 6 → μ * (2 * Q ^ 2 - 6 * Q * B - 3 * B ^ 2) = 6 * 7 ^ n →
      (7 : ℤ) ^ n ∣ 2 * Q ^ 2 + (-6) * Q * B + (-3) * B ^ 2 := by
    intro μ Q B hμ hd h
    obtain ⟨k, hk⟩ := hd
    exact ⟨k, mul_left_cancel₀ (show μ ≠ 0 by omega) (by linear_combination h + 7 ^ n * hk)⟩
  have hs : ∀ μ Q B : ℤ, μ ≤ -1 → B ≤ Q → 2 * Q ≤ 3 * B →
      μ * (2 * Q ^ 2 - 6 * Q * B - 3 * B ^ 2) = 6 * 7 ^ n → 7 * B ^ 2 ≤ 6 * 7 ^ n := by
    intro μ Q B hμ hBQ hQB h
    have h1 : 7 * B ^ 2 ≤ -(2 * Q ^ 2 - 6 * Q * B - 3 * B ^ 2) := by
      have h2 := mul_le_mul_of_nonneg_left (show Q - 2 * B ≤ 0 by linarith)
        (show (0 : ℤ) ≤ Q - B by linarith)
      linarith
    have h0 : (0 : ℤ) ≤ -(2 * Q ^ 2 - 6 * Q * B - 3 * B ^ 2) := by
      have := sq_nonneg B
      linarith
    have h3 := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ -μ by linarith) h0
    linarith
  have hD := form_branch_cross_dvd 2 (-6) (-3) (by norm_num) (by norm_num) n hn Q₁ B₁ Q₂ B₂ hc₁
    hc₂ (hf μ₁ Q₁ B₁ hμ₁ hd₁ hn₁) (hf μ₂ Q₂ B₂ hμ₂ hd₂ hn₂) hbr
  have hs₁ := hs μ₁ Q₁ B₁ hμ₁ hBQ₁ hQB₁ hn₁
  have hs₂ := hs μ₂ Q₂ B₂ hμ₂ hBQ₂ hQB₂ hn₂
  have p1 := mul_le_mul_of_nonneg_right hQB₁ (show (0 : ℤ) ≤ B₂ by linarith)
  have p2 := mul_le_mul_of_nonneg_right hBQ₂ (show (0 : ℤ) ≤ B₁ by linarith)
  have p3 := mul_le_mul_of_nonneg_right hBQ₁ (show (0 : ℤ) ≤ B₂ by linarith)
  have p4 := mul_le_mul_of_nonneg_right hQB₂ (show (0 : ℤ) ≤ B₁ by linarith)
  have hDu : 2 * (Q₁ * B₂ - Q₂ * B₁) ≤ B₁ * B₂ := by linarith
  have hDl : -(B₁ * B₂) ≤ 2 * (Q₁ * B₂ - Q₂ * B₁) := by linarith
  have hBB : (0 : ℤ) ≤ B₁ * B₂ := by nlinarith
  have hP := mul_le_mul hs₁ hs₂ (by positivity) (by positivity)
  have hlt : B₁ * B₂ < 7 ^ n := by
    by_contra hcon0
    have hcon := not_lt.mp hcon0
    have h' := mul_le_mul hcon hcon hN.le hBB
    nlinarith [mul_pos hN hN]
  have hD0 : Q₁ * B₂ - Q₂ * B₁ = 0 :=
    cross_eq_zero_of_dvd (7 ^ n) _ hN hD (by linarith) (by linarith)
  exact rows_eq_of_cross_eq_zero Q₁ B₁ Q₂ B₂ hc₁ hc₂ (by linarith) (by linarith) hD0

/-- The window of the pair `(1, 4)` at a level `a ≥ 2`. -/
theorem pair_one_four_window (a : ℕ) (ha : 2 ≤ a) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1)) (h : den (x ++ [1, 4] ++ y) = 7 ^ a) :
    ∃ μ : ℤ, (μ = 1 ∨ μ = 2 ∨ μ = 4 ∨ μ = 8) ∧ 1 ≤ (mat x).b ∧ (mat x).b ≤ (mat x).q ∧
      (mat x).q < 2 * (mat x).b ∧ 8 * (mat y).q = μ * (6 * (mat x).b - (mat x).q) ∧
      8 * (mat y).a = μ * (4 * (mat x).b - 2 * (mat x).q) ∧
      μ * ((mat x).q ^ 2 - 4 * (mat x).q * (mat x).b - 4 * (mat x).b ^ 2)
        = -(8 * 7 ^ (a - 1)) := by
  have hkl : Letters [1, 4] :=
    letters_cons 1 _ le_rfl (by norm_num)
      (letters_cons 4 _ (by norm_num) (by norm_num) letters_nil)
  have hd' : den (x ++ y) = 1 * 7 ^ (a - 1) := by rw [hd, one_mul]
  have hx0 : x ≠ [] := by
    rintro rfl
    exact (one_sided_ascent_empty a 1 ha y [1, 4] hy hkl (List.cons_ne_nil _ _)
      (by simpa using hd')).2 (by simpa using h)
  have hy0 : y ≠ [] := by
    rintro rfl
    exact (one_sided_ascent_empty a 1 ha x [1, 4] hx hkl (List.cons_ne_nil _ _)
      (by simpa using hd')).1 (by simpa using h)
  obtain ⟨hB1, hBQ, -, -, -⟩ := mat_bounds x hx0 (pos_of_letters hx)
  obtain ⟨-, -, -, -, haq⟩ := mat_bounds y hy0 (pos_of_letters hy)
  have ha1 := one_le_mat_a y hy0 (pos_of_letters hy)
  obtain ⟨μ, hμ, hq8, ha8, hn⟩ := pair_one_four_column a (by omega) x y hd h
  have hN : (0 : ℤ) < 7 ^ (a - 1) := by positivity
  have e0 : 0 ≤ μ * (2 * (mat x).b + (mat x).q) := by linarith
  have hμ0 : 0 < μ := by
    rcases lt_trichotomy μ 0 with hm | hm | hm
    · nlinarith
    · subst hm
      linarith
    · exact hm
  have hQ2 : (mat x).q < 2 * (mat x).b := by
    rcases lt_or_ge (mat x).q (2 * (mat x).b) with hq | hq
    · exact hq
    · nlinarith
  have hμ8 : μ ≤ 8 := Int.le_of_dvd (by norm_num) hμ
  refine ⟨μ, ?_, hB1, hBQ, hQ2, hq8, ha8, hn⟩
  interval_cases μ <;> first | (norm_num at hμ; done) | norm_num

/-- The window of the pair `(2, 3)` at a level `a ≥ 2`. -/
theorem pair_two_three_window (a : ℕ) (ha : 2 ≤ a) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1)) (h : den (x ++ [2, 3] ++ y) = 7 ^ a) :
    ∃ μ : ℤ, μ ≤ -1 ∧ μ ∣ 6 ∧ 1 ≤ (mat x).b ∧ (mat x).b ≤ (mat x).q ∧
      2 * (mat x).q ≤ 3 * (mat x).b ∧ 3 * (mat y).q = μ * ((mat x).q - 3 * (mat x).b) ∧
      2 * (mat y).a = -(μ * (mat x).b) ∧
      μ * (2 * (mat x).q ^ 2 - 6 * (mat x).q * (mat x).b - 3 * (mat x).b ^ 2)
        = 6 * 7 ^ (a - 1) := by
  have hkl : Letters [2, 3] :=
    letters_cons 2 _ (by norm_num) (by norm_num)
      (letters_cons 3 _ (by norm_num) (by norm_num) letters_nil)
  have hd' : den (x ++ y) = 1 * 7 ^ (a - 1) := by rw [hd, one_mul]
  have hx0 : x ≠ [] := by
    rintro rfl
    exact (one_sided_ascent_empty a 1 ha y [2, 3] hy hkl (List.cons_ne_nil _ _)
      (by simpa using hd')).2 (by simpa using h)
  have hy0 : y ≠ [] := by
    rintro rfl
    exact (one_sided_ascent_empty a 1 ha x [2, 3] hx hkl (List.cons_ne_nil _ _)
      (by simpa using hd')).1 (by simpa using h)
  obtain ⟨hB1, hBQ, -, -, -⟩ := mat_bounds x hx0 (pos_of_letters hx)
  obtain ⟨-, -, -, -, haq⟩ := mat_bounds y hy0 (pos_of_letters hy)
  have ha1 := one_le_mat_a y hy0 (pos_of_letters hy)
  obtain ⟨μ, hμ, h3q, h2a, hn⟩ := pair_two_three_column a (by omega) x y hd h
  have hN : (0 : ℤ) < 7 ^ (a - 1) := by positivity
  have hμ0 : μ < 0 := by
    rcases lt_trichotomy μ 0 with hm | hm | hm
    · exact hm
    · subst hm
      linarith
    · nlinarith
  have hQ : 2 * (mat x).q ≤ 3 * (mat x).b := by
    rcases le_or_gt (2 * (mat x).q) (3 * (mat x).b) with hq | hq
    · exact hq
    · nlinarith
  exact ⟨μ, by omega, hμ, hB1, hBQ, hQ, h3q, h2a, hn⟩

/-- The two branches of the pair `(1, 4)`: `q_x ≡ b_x` or `q_x ≡ 3 b_x` modulo seven. -/
theorem pair_one_four_branch (a : ℕ) (ha : 2 ≤ a) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1)) (h : den (x ++ [1, 4] ++ y) = 7 ^ a) :
    (7 : ℤ) ∣ (mat x).q - (mat x).b ∨ (7 : ℤ) ∣ (mat x).q - 3 * (mat x).b := by
  obtain ⟨μ, hμ, -, -, -, -, -, hn⟩ := pair_one_four_window a ha x y hx hy hd h
  have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have h7 : (7 : ℤ) ∣ μ * ((mat x).q ^ 2 - 4 * (mat x).q * (mat x).b - 4 * (mat x).b ^ 2) := by
    rw [hn]
    exact (dvd_neg).mpr (dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega)) _)
  have hf : (7 : ℤ) ∣ (mat x).q ^ 2 - 4 * (mat x).q * (mat x).b - 4 * (mat x).b ^ 2 := by
    rcases hp.dvd_or_dvd h7 with h' | h'
    · exfalso
      rcases hμ with rfl | rfl | rfl | rfl <;> norm_num at h'
    · exact h'
  have e : ((mat x).q - (mat x).b) * ((mat x).q - 3 * (mat x).b) =
      ((mat x).q ^ 2 - 4 * (mat x).q * (mat x).b - 4 * (mat x).b ^ 2) + 7 * (mat x).b ^ 2 := by
    ring
  exact hp.dvd_or_dvd (by rw [e]; exact dvd_add hf (dvd_mul_right 7 _))

/-- The two branches of the pair `(2, 3)`: `q_x ≡ b_x` or `q_x ≡ 2 b_x` modulo seven. -/
theorem pair_two_three_branch (a : ℕ) (ha : 2 ≤ a) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1)) (h : den (x ++ [2, 3] ++ y) = 7 ^ a) :
    (7 : ℤ) ∣ (mat x).q - (mat x).b ∨ (7 : ℤ) ∣ (mat x).q - 2 * (mat x).b := by
  obtain ⟨μ, -, hμ, -, -, -, -, -, hn⟩ := pair_two_three_window a ha x y hx hy hd h
  have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have h7 : (7 : ℤ) ∣
      μ * (2 * (mat x).q ^ 2 - 6 * (mat x).q * (mat x).b - 3 * (mat x).b ^ 2) := by
    rw [hn]
    exact dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega)) _
  have hf : (7 : ℤ) ∣ 2 * (mat x).q ^ 2 - 6 * (mat x).q * (mat x).b - 3 * (mat x).b ^ 2 := by
    rcases hp.dvd_or_dvd h7 with h' | h'
    · exfalso
      have h76 : (7 : ℤ) ∣ 6 := h'.trans hμ
      norm_num at h76
    · exact h'
  have e : 2 * (((mat x).q - (mat x).b) * ((mat x).q - 2 * (mat x).b)) =
      (2 * (mat x).q ^ 2 - 6 * (mat x).q * (mat x).b - 3 * (mat x).b ^ 2)
        + 7 * (mat x).b ^ 2 := by ring
  have h2 : (7 : ℤ) ∣ 2 * (((mat x).q - (mat x).b) * ((mat x).q - 2 * (mat x).b)) := by
    rw [e]
    exact dvd_add hf (dvd_mul_right 7 _)
  rcases hp.dvd_or_dvd h2 with h' | h'
  · exfalso
    norm_num at h'
  · exact hp.dvd_or_dvd h'

/-- Two members of the class of the pair `(1, 4)` at one level `a ≥ 2`, on one branch modulo
seven, have one prefix row and one suffix column. -/
theorem pair_one_four_branch_unique (a : ℕ) (ha : 2 ≤ a) (x₁ y₁ x₂ y₂ : List ℕ)
    (hx₁ : Letters x₁) (hy₁ : Letters y₁) (hx₂ : Letters x₂) (hy₂ : Letters y₂)
    (hd₁ : den (x₁ ++ y₁) = 7 ^ (a - 1)) (h₁ : den (x₁ ++ [1, 4] ++ y₁) = 7 ^ a)
    (hd₂ : den (x₂ ++ y₂) = 7 ^ (a - 1)) (h₂ : den (x₂ ++ [1, 4] ++ y₂) = 7 ^ a)
    (hbr : (7 : ℤ) ∣ (mat x₁).q * (mat x₂).b - (mat x₂).q * (mat x₁).b) :
    (mat x₁).q = (mat x₂).q ∧ (mat x₁).b = (mat x₂).b ∧ (mat y₁).q = (mat y₂).q ∧
      (mat y₁).a = (mat y₂).a := by
  obtain ⟨μ₁, hμ₁, hB₁, hBQ₁, hQB₁, hq₁, ha₁, hn₁⟩ :=
    pair_one_four_window a ha x₁ y₁ hx₁ hy₁ hd₁ h₁
  obtain ⟨μ₂, hμ₂, hB₂, hBQ₂, hQB₂, hq₂, ha₂, hn₂⟩ :=
    pair_one_four_window a ha x₂ y₂ hx₂ hy₂ hd₂ h₂
  obtain ⟨hQ, hB⟩ := one_four_rows_eq (a - 1) (by omega) μ₁ μ₂ _ _ _ _ hμ₁ hμ₂
    (isCoprime_mat_b_q x₁).symm (isCoprime_mat_b_q x₂).symm hB₁ hBQ₁ hQB₁ hB₂ hBQ₂ hQB₂ hn₁ hn₂
    hbr
  have hN : (0 : ℤ) < 7 ^ (a - 1) := by positivity
  rw [← hQ, ← hB] at hn₂ hq₂ ha₂
  have hf0 : (mat x₁).q ^ 2 - 4 * (mat x₁).q * (mat x₁).b - 4 * (mat x₁).b ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hn₁
    linarith
  have hμ : μ₁ = μ₂ := mul_right_cancel₀ hf0 (hn₁.trans hn₂.symm)
  rw [← hμ] at hq₂ ha₂
  exact ⟨hQ, hB, by linarith, by linarith⟩

/-- Two members of the class of the pair `(2, 3)` at one level `a ≥ 2`, on one branch modulo
seven, have one prefix row and one suffix column. -/
theorem pair_two_three_branch_unique (a : ℕ) (ha : 2 ≤ a) (x₁ y₁ x₂ y₂ : List ℕ)
    (hx₁ : Letters x₁) (hy₁ : Letters y₁) (hx₂ : Letters x₂) (hy₂ : Letters y₂)
    (hd₁ : den (x₁ ++ y₁) = 7 ^ (a - 1)) (h₁ : den (x₁ ++ [2, 3] ++ y₁) = 7 ^ a)
    (hd₂ : den (x₂ ++ y₂) = 7 ^ (a - 1)) (h₂ : den (x₂ ++ [2, 3] ++ y₂) = 7 ^ a)
    (hbr : (7 : ℤ) ∣ (mat x₁).q * (mat x₂).b - (mat x₂).q * (mat x₁).b) :
    (mat x₁).q = (mat x₂).q ∧ (mat x₁).b = (mat x₂).b ∧ (mat y₁).q = (mat y₂).q ∧
      (mat y₁).a = (mat y₂).a := by
  obtain ⟨μ₁, hμ₁, hd₁', hB₁, hBQ₁, hQB₁, hq₁, ha₁, hn₁⟩ :=
    pair_two_three_window a ha x₁ y₁ hx₁ hy₁ hd₁ h₁
  obtain ⟨μ₂, hμ₂, hd₂', hB₂, hBQ₂, hQB₂, hq₂, ha₂, hn₂⟩ :=
    pair_two_three_window a ha x₂ y₂ hx₂ hy₂ hd₂ h₂
  obtain ⟨hQ, hB⟩ := two_three_rows_eq (a - 1) (by omega) μ₁ μ₂ _ _ _ _ hμ₁ hd₁' hμ₂ hd₂'
    (isCoprime_mat_b_q x₁).symm (isCoprime_mat_b_q x₂).symm hB₁ hBQ₁ hQB₁ hB₂ hBQ₂ hQB₂ hn₁ hn₂
    hbr
  have hN : (0 : ℤ) < 7 ^ (a - 1) := by positivity
  rw [← hQ, ← hB] at hn₂ hq₂
  rw [← hB] at ha₂
  have hf0 : 2 * (mat x₁).q ^ 2 - 6 * (mat x₁).q * (mat x₁).b - 3 * (mat x₁).b ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hn₁
    linarith
  have hμ : μ₁ = μ₂ := mul_right_cancel₀ hf0 (hn₁.trans hn₂.symm)
  rw [← hμ] at hq₂ ha₂
  exact ⟨hQ, hB, by linarith, by linarith⟩

end ZarembaSeven

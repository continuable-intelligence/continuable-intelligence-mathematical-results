import ZarembaSeven.InsertionPairRows

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Parity of the level and one root per level for two inserted letters.

The norm law of the pair `(1, 4)`, `μ (q ^ 2 - 4 q b - 4 b ^ 2) = -8 * 7 ^ n`, read modulo eight
with the integral column `8 q_y = μ (6 b - q)`, `8 a_y = μ (4 b - 2 q)` and `gcd (q, b) = 1`, leaves
`μ ∈ {1, 8}` and `n` odd (`one_four_norm_parity`). The norm law of the pair `(2, 3)`,
`μ (2 q ^ 2 - 6 q b - 3 b ^ 2) = 6 * 7 ^ n` with `3 q_y = μ (q - 3 b)`, `2 a_y = -μ b`, leaves
`μ ∈ {-6, -3}` with `n` odd or `μ = -2` with `n` even (`two_three_norm_parity`). So at an odd
level `a ≥ 3` two letters inserted into a word of denominator `j * 7 ^ (a - 1)` to reach
`7 ^ a` are `(2, 3)` or `(3, 2)` (`pair_insertion_odd_level`).

The rows `(4 b - q, b)` and `(3 b - q, b)` carry the two forms to themselves and exchange the two
branches modulo seven, so `form_branch_cross_dvd` applies across the branches; with the windows
and the norm of the product this leaves no pair of rows on opposite branches
(`one_four_rows_opposite`, `two_three_rows_opposite`), and each class has at most one row and
one column per level (`pair_one_four_level_unique`, `pair_two_three_level_unique`).

Decide sites: none. -/

/-- `7 ^ (2 k) = 1 + 8 t`. -/
theorem seven_pow_even_mod_eight (k : ℕ) : ∃ t : ℤ, (7 : ℤ) ^ (2 * k) = 1 + 8 * t := by
  induction k with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨6 + 49 * t, by rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, ht]; ring⟩

/-- `7 ^ (2 k + 1) = 7 + 8 t`. -/
theorem seven_pow_odd_mod_eight (k : ℕ) : ∃ t : ℤ, (7 : ℤ) ^ (2 * k + 1) = 7 + 8 * t := by
  obtain ⟨t, ht⟩ := seven_pow_even_mod_eight k
  exact ⟨7 * t, by rw [pow_succ, ht]; ring⟩

/-- `7 ^ n = 1 + 3 t`. -/
theorem seven_pow_mod_three (n : ℕ) : ∃ t : ℤ, (7 : ℤ) ^ n = 1 + 3 * t := by
  induction n with
  | zero => exact ⟨0, by norm_num⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨2 + 7 * t, by rw [pow_succ, ht]; ring⟩

/-- Powers of seven are odd. -/
theorem not_two_dvd_seven_pow (n : ℕ) : ¬ (2 : ℤ) ∣ 7 ^ n := by
  intro h
  have h2 := Int.prime_two.dvd_of_dvd_pow h
  norm_num at h2

/-- An odd square is one modulo eight. -/
theorem odd_sq_mod_eight (r : ℤ) : ∃ s : ℤ, (2 * r + 1) ^ 2 = 8 * s + 1 := by
  obtain ⟨s, hs⟩ := Int.even_mul_succ_self r
  exact ⟨s, by linear_combination 4 * hs⟩

/-- The norm law of the pair `(1, 4)` with an integral column and a primitive row: `μ ∈ {1, 8}`
and `n` is odd. -/
theorem one_four_norm_parity (n : ℕ) (μ Q B qy ay : ℤ) (hμ : μ = 1 ∨ μ = 2 ∨ μ = 4 ∨ μ = 8)
    (hc : IsCoprime Q B) (hq : 8 * qy = μ * (6 * B - Q)) (ha : 8 * ay = μ * (4 * B - 2 * Q))
    (hn : μ * (Q ^ 2 - 4 * Q * B - 4 * B ^ 2) = -(8 * 7 ^ n)) : (μ = 1 ∨ μ = 8) ∧ Odd n := by
  rcases hμ with rfl | rfl | rfl | rfl
  · refine ⟨Or.inl rfl, ?_⟩
    have hQ : Q = 6 * B - 8 * qy := by linarith
    subst hQ
    have hf : B ^ 2 - 8 * B * qy + 8 * qy ^ 2 = -7 ^ n :=
      mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) (by linear_combination hn)
    rcases Int.even_or_odd' B with ⟨r, rfl | rfl⟩
    · exfalso
      obtain ⟨u, v, huv⟩ := hc
      have h2 : (2 : ℤ) ∣ 1 := ⟨u * (6 * r - 4 * qy) + v * r, by linear_combination -huv⟩
      norm_num at h2
    · obtain ⟨s, hs⟩ := odd_sq_mod_eight r
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exfalso
        obtain ⟨t, ht⟩ := seven_pow_even_mod_eight k
        have h8 : (8 : ℤ) ∣ 2 :=
          ⟨(2 * r + 1) * qy - qy ^ 2 - s - t, by linear_combination hf - hs - ht⟩
        norm_num at h8
      · exact ⟨k, rfl⟩
  · exfalso
    have hQ : Q = 6 * B - 4 * qy := by linarith
    subst hQ
    apply not_two_dvd_seven_pow n
    exact ⟨-B ^ 2 + 4 * B * qy - 2 * qy ^ 2,
      mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) (by linear_combination hn)⟩
  · exfalso
    have hQ : Q = 6 * B - 2 * qy := by linarith
    subst hQ
    apply not_two_dvd_seven_pow n
    exact ⟨-2 * B ^ 2 + 4 * B * qy - qy ^ 2,
      mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) (by linear_combination hn)⟩
  · refine ⟨Or.inr rfl, ?_⟩
    have hf : Q ^ 2 - 4 * Q * B - 4 * B ^ 2 = -7 ^ n :=
      mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) (by linear_combination hn)
    rcases Int.even_or_odd' Q with ⟨r, rfl | rfl⟩
    · exact absurd ⟨-2 * r ^ 2 + 4 * r * B + 2 * B ^ 2, by linear_combination hf⟩
        (not_two_dvd_seven_pow n)
    · obtain ⟨s, hs⟩ := odd_sq_mod_eight r
      obtain ⟨s', hs'⟩ := Int.even_mul_succ_self B
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exfalso
        obtain ⟨t, ht⟩ := seven_pow_even_mod_eight k
        have h8 : (8 : ℤ) ∣ 2 :=
          ⟨r * B + s' - s - t, by linear_combination hf - hs + 4 * hs' - ht⟩
        norm_num at h8
      · exact ⟨k, rfl⟩

/-- The norm law of the pair `(2, 3)` with an integral column and a primitive row:
`μ ∈ {-6, -3}` with `n` odd, or `μ = -2` with `n` even. -/
theorem two_three_norm_parity (n : ℕ) (μ Q B qy ay : ℤ) (hμ : μ ≤ -1) (hd : μ ∣ 6)
    (hc : IsCoprime Q B) (hq : 3 * qy = μ * (Q - 3 * B)) (ha : 2 * ay = -(μ * B))
    (hn : μ * (2 * Q ^ 2 - 6 * Q * B - 3 * B ^ 2) = 6 * 7 ^ n) :
    ((μ = -6 ∨ μ = -3) ∧ Odd n) ∨ (μ = -2 ∧ Even n) := by
  have h6 : -μ ≤ 6 := Int.le_of_dvd (by norm_num) (neg_dvd.mpr hd)
  have hcases : μ = -6 ∨ μ = -3 ∨ μ = -2 ∨ μ = -1 := by
    have h6' : -6 ≤ μ := by linarith
    interval_cases μ <;> first | (norm_num at hd; done) | norm_num
  rcases hcases with rfl | rfl | rfl | rfl
  · refine Or.inl ⟨Or.inl rfl, ?_⟩
    have hf : 2 * Q ^ 2 - 6 * Q * B - 3 * B ^ 2 = -7 ^ n :=
      mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) (by linear_combination -hn)
    rcases Int.even_or_odd' B with ⟨r, rfl | rfl⟩
    · exact absurd ⟨-Q ^ 2 + 6 * Q * r + 6 * r ^ 2, by linear_combination hf⟩
        (not_two_dvd_seven_pow n)
    · obtain ⟨s, hs⟩ := odd_sq_mod_eight r
      obtain ⟨s₄, hs₄⟩ := Int.even_mul_succ_self (Q - 1)
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exfalso
        obtain ⟨t, ht⟩ := seven_pow_even_mod_eight k
        have h4 : (4 : ℤ) ∣ 2 :=
          ⟨s₄ - Q - 3 * Q * r - 6 * s + 2 * t,
            by linear_combination -hf - 3 * hs + 2 * hs₄ + ht⟩
        norm_num at h4
      · exact ⟨k, rfl⟩
  · refine Or.inl ⟨Or.inr rfl, ?_⟩
    have hQ : Q = 3 * B - qy := by linarith
    subst hQ
    rcases Int.even_or_odd' B with ⟨r, rfl | rfl⟩
    · have hf : 6 * r ^ 2 + 6 * r * qy - qy ^ 2 = 7 ^ n :=
        mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) (by linear_combination hn)
      rcases Int.even_or_odd' qy with ⟨p, rfl | rfl⟩
      · exact absurd ⟨3 * r ^ 2 + 6 * r * p - 2 * p ^ 2, by linear_combination -hf⟩
          (not_two_dvd_seven_pow n)
      · obtain ⟨s, hs⟩ := odd_sq_mod_eight p
        obtain ⟨s₃, hs₃⟩ := Int.even_mul_succ_self r
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · exfalso
          obtain ⟨t, ht⟩ := seven_pow_even_mod_eight k
          have h4 : (4 : ℤ) ∣ 2 :=
            ⟨3 * s₃ + 3 * r * p - 2 * s - 2 * t,
              by linear_combination -hf - hs + 6 * hs₃ - ht⟩
          norm_num at h4
        · exact ⟨k, rfl⟩
    · exfalso
      omega
  · refine Or.inr ⟨rfl, ?_⟩
    rcases Int.even_or_odd' qy with ⟨w, rfl | rfl⟩
    · have hQ : Q = 3 * B - 3 * w := by linarith
      subst hQ
      have hf : B ^ 2 + 6 * B * w - 6 * w ^ 2 = 7 ^ n :=
        mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) (by linear_combination hn)
      rcases Int.even_or_odd' B with ⟨r, rfl | rfl⟩
      · exact absurd ⟨2 * r ^ 2 + 6 * r * w - 3 * w ^ 2, by linear_combination -hf⟩
          (not_two_dvd_seven_pow n)
      · obtain ⟨s, hs⟩ := odd_sq_mod_eight r
        obtain ⟨s₂, hs₂⟩ := Int.even_mul_succ_self (w - 1)
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · exact ⟨k, by ring⟩
        · exfalso
          obtain ⟨t, ht⟩ := seven_pow_odd_mod_eight k
          have h4 : (4 : ℤ) ∣ 6 :=
            ⟨3 * r * w - 3 * s₂ + 2 * s - 2 * t,
              by linear_combination -hf + hs - 6 * hs₂ - ht⟩
          norm_num at h4
    · exfalso
      omega
  · exfalso
    have hQ : Q = 3 * B - 3 * qy := by linarith
    subst hQ
    have hB : B = 2 * ay := by linarith
    subst hB
    have hf : 2 * ay ^ 2 + 6 * ay * qy - 3 * qy ^ 2 = 7 ^ n :=
      mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) (by linear_combination hn)
    obtain ⟨t, ht⟩ := seven_pow_mod_three n
    obtain ⟨w, ρ, hρ0, hρ3, rfl⟩ : ∃ w ρ : ℤ, 0 ≤ ρ ∧ ρ < 3 ∧ ay = 3 * w + ρ :=
      ⟨ay / 3, ay % 3, by omega, by omega, by omega⟩
    obtain ⟨K, hK⟩ : ∃ K : ℤ, 2 * ρ ^ 2 - 1 = 3 * K :=
      ⟨t - 6 * w ^ 2 - 4 * w * ρ - 2 * (3 * w + ρ) * qy + qy ^ 2,
        by linear_combination hf + ht⟩
    interval_cases ρ <;> omega

/-- At a level `a ≥ 2` the pair `(1, 4)` inserts only when `a` is even. -/
theorem pair_one_four_level_even (a : ℕ) (ha : 2 ≤ a) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1)) (h : den (x ++ [1, 4] ++ y) = 7 ^ a) :
    Even a := by
  obtain ⟨μ, hμ, -, -, -, hq, ha', hn⟩ := pair_one_four_window a ha x y hx hy hd h
  obtain ⟨-, k, hk⟩ :=
    one_four_norm_parity (a - 1) μ _ _ _ _ hμ (isCoprime_mat_b_q x).symm hq ha' hn
  exact ⟨k + 1, by omega⟩

/-- At a level `a ≥ 2` the pair `(4, 1)` inserts only when `a` is even. -/
theorem pair_four_one_level_even (a : ℕ) (ha : 2 ≤ a) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1)) (h : den (x ++ [4, 1] ++ y) = 7 ^ a) :
    Even a := by
  have hxr : Letters x.reverse := fun z hz => hx z (List.mem_reverse.mp hz)
  have hyr : Letters y.reverse := fun z hz => hy z (List.mem_reverse.mp hz)
  have hdr : den (y.reverse ++ x.reverse) = 7 ^ (a - 1) := by
    rw [← List.reverse_append, den_reverse, hd]
  apply pair_one_four_level_even a ha y.reverse x.reverse hyr hxr hdr
  have e : y.reverse ++ [1, 4] ++ x.reverse = (x ++ [4, 1] ++ y).reverse := by simp
  rw [e, den_reverse, h]

/-- The window of the pair `(2, 3)` with the parity of the level: `μ ∈ {-6, -3}` at even
`a`, `μ = -2` at odd `a`. -/
theorem pair_two_three_level_parity (a : ℕ) (ha : 2 ≤ a) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1)) (h : den (x ++ [2, 3] ++ y) = 7 ^ a) :
    ∃ μ : ℤ, ((μ = -6 ∨ μ = -3) ∧ Even a ∨ μ = -2 ∧ Odd a) ∧
      3 * (mat y).q = μ * ((mat x).q - 3 * (mat x).b) ∧ 2 * (mat y).a = -(μ * (mat x).b) ∧
      μ * (2 * (mat x).q ^ 2 - 6 * (mat x).q * (mat x).b - 3 * (mat x).b ^ 2)
        = 6 * 7 ^ (a - 1) := by
  obtain ⟨μ, hμ, hd6, -, -, -, hq, ha', hn⟩ := pair_two_three_window a ha x y hx hy hd h
  refine ⟨μ, ?_, hq, ha', hn⟩
  rcases two_three_norm_parity (a - 1) μ _ _ _ _ hμ hd6 (isCoprime_mat_b_q x).symm hq ha' hn with
    ⟨h1, k, hk⟩ | ⟨h1, k, hk⟩
  · exact Or.inl ⟨h1, k + 1, by omega⟩
  · exact Or.inr ⟨h1, k, by omega⟩

/-- At an odd level `a ≥ 3` two letters from one to five inserted into a word of denominator
`j * 7 ^ (a - 1)` to reach `7 ^ a` are `(2, 3)` or `(3, 2)`, with `j = 1`. -/
theorem pair_insertion_odd_level (a j k₁ k₂ : ℕ) (ha : 3 ≤ a) (hodd : Odd a) (x y : List ℕ)
    (hx : Letters x) (hy : Letters y) (hk₁ : 1 ≤ k₁) (hk₁' : k₁ ≤ 5) (hk₂ : 1 ≤ k₂)
    (hk₂' : k₂ ≤ 5) (hd : den (x ++ y) = j * 7 ^ (a - 1)) (h : den (x ++ [k₁, k₂] ++ y) = 7 ^ a) :
    j = 1 ∧ (k₁ = 2 ∧ k₂ = 3 ∨ k₁ = 3 ∧ k₂ = 2) := by
  obtain ⟨hj, hk⟩ :=
    pair_insertion_index a j k₁ k₂ (by omega) x y hx hy hk₁ hk₁' hk₂ hk₂' hd h
  subst hj
  have hd1 : den (x ++ y) = 7 ^ (a - 1) := by simpa using hd
  refine ⟨rfl, ?_⟩
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd (pair_one_four_level_even a (by omega) x y hx hy hd1 h)
      (Nat.not_even_iff_odd.mpr hodd)
  · exact absurd (pair_four_one_level_even a (by omega) x y hx hy hd1 h)
      (Nat.not_even_iff_odd.mpr hodd)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Two rows of the pair `(1, 4)` at one level, one on each branch modulo seven, do not
exist. -/
theorem one_four_rows_opposite (n : ℕ) (hn : 1 ≤ n) (μ₁ μ₂ Q₁ B₁ Q₂ B₂ : ℤ)
    (hμ₁ : μ₁ = 1 ∨ μ₁ = 8) (hμ₂ : μ₂ = 1 ∨ μ₂ = 8) (hc₁ : IsCoprime Q₁ B₁)
    (hc₂ : IsCoprime Q₂ B₂) (hB₁ : 1 ≤ B₁) (hBQ₁ : B₁ ≤ Q₁) (hQB₁ : Q₁ < 2 * B₁)
    (hB₂ : 1 ≤ B₂) (hBQ₂ : B₂ ≤ Q₂) (hQB₂ : Q₂ < 2 * B₂)
    (hn₁ : μ₁ * (Q₁ ^ 2 - 4 * Q₁ * B₁ - 4 * B₁ ^ 2) = -(8 * 7 ^ n))
    (hn₂ : μ₂ * (Q₂ ^ 2 - 4 * Q₂ * B₂ - 4 * B₂ ^ 2) = -(8 * 7 ^ n))
    (hb₁ : (7 : ℤ) ∣ Q₁ - B₁) (hb₂ : (7 : ℤ) ∣ Q₂ - 3 * B₂) : False := by
  have hN : (0 : ℤ) < 7 ^ n := by positivity
  have hf : ∀ μ Q B : ℤ, (μ = 1 ∨ μ = 8) → μ * (Q ^ 2 - 4 * Q * B - 4 * B ^ 2) = -(8 * 7 ^ n) →
      (7 : ℤ) ^ n ∣ 1 * Q ^ 2 + (-4) * Q * B + (-4) * B ^ 2 := by
    intro μ Q B hμ h
    rcases hμ with rfl | rfl
    · exact ⟨-8, by linear_combination h⟩
    · exact ⟨-1, mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) (by linear_combination h)⟩
  have hc₂' : IsCoprime (4 * B₂ - Q₂) B₂ := by
    obtain ⟨u, v, huv⟩ := hc₂
    exact ⟨-u, v + 4 * u, by linear_combination huv⟩
  have hf₂' : (7 : ℤ) ^ n ∣
      1 * (4 * B₂ - Q₂) ^ 2 + (-4) * (4 * B₂ - Q₂) * B₂ + (-4) * B₂ ^ 2 := by
    have e : 1 * (4 * B₂ - Q₂) ^ 2 + (-4) * (4 * B₂ - Q₂) * B₂ + (-4) * B₂ ^ 2 =
        1 * Q₂ ^ 2 + (-4) * Q₂ * B₂ + (-4) * B₂ ^ 2 := by ring
    rw [e]
    exact hf μ₂ Q₂ B₂ hμ₂ hn₂
  have h7 : (7 : ℤ) ∣ Q₁ * B₂ - (4 * B₂ - Q₂) * B₁ := by
    have e : Q₁ * B₂ - (4 * B₂ - Q₂) * B₁ = (Q₁ - B₁) * B₂ + (Q₂ - 3 * B₂) * B₁ := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left hb₁ _) (dvd_mul_of_dvd_left hb₂ _)
  obtain ⟨c, hc⟩ := form_branch_cross_dvd 1 (-4) (-4) (by norm_num) (by norm_num) n hn Q₁ B₁
    (4 * B₂ - Q₂) B₂ hc₁ hc₂' (hf μ₁ Q₁ B₁ hμ₁ hn₁) hf₂' h7
  have hK : ∃ K : ℤ, (K = 1 ∨ K = 8 ∨ K = 64) ∧
      ((Q₁ - 2 * B₁) * (Q₂ - 2 * B₂) + 8 * B₁ * B₂) ^ 2
        - 8 * (Q₁ * B₂ - (4 * B₂ - Q₂) * B₁) ^ 2 = K * (7 ^ n) ^ 2 := by
    have e : ((Q₁ - 2 * B₁) * (Q₂ - 2 * B₂) + 8 * B₁ * B₂) ^ 2
        - 8 * (Q₁ * B₂ - (4 * B₂ - Q₂) * B₁) ^ 2 =
        (Q₁ ^ 2 - 4 * Q₁ * B₁ - 4 * B₁ ^ 2) * (Q₂ ^ 2 - 4 * Q₂ * B₂ - 4 * B₂ ^ 2) := by ring
    rw [e]
    rcases hμ₁ with rfl | rfl <;> rcases hμ₂ with rfl | rfl
    · refine ⟨64, by norm_num, ?_⟩
      linear_combination (Q₂ ^ 2 - 4 * Q₂ * B₂ - 4 * B₂ ^ 2) * hn₁ - 8 * 7 ^ n * hn₂
    · refine ⟨8, by norm_num, ?_⟩
      have hf₂ : Q₂ ^ 2 - 4 * Q₂ * B₂ - 4 * B₂ ^ 2 = -7 ^ n :=
        mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) (by linear_combination hn₂)
      linear_combination (Q₂ ^ 2 - 4 * Q₂ * B₂ - 4 * B₂ ^ 2) * hn₁ - 8 * 7 ^ n * hf₂
    · refine ⟨8, by norm_num, ?_⟩
      have hf₁ : Q₁ ^ 2 - 4 * Q₁ * B₁ - 4 * B₁ ^ 2 = -7 ^ n :=
        mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) (by linear_combination hn₁)
      linear_combination (Q₂ ^ 2 - 4 * Q₂ * B₂ - 4 * B₂ ^ 2) * hf₁ - 7 ^ n * hn₂
    · refine ⟨1, by norm_num, ?_⟩
      have hf₁ : Q₁ ^ 2 - 4 * Q₁ * B₁ - 4 * B₁ ^ 2 = -7 ^ n :=
        mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) (by linear_combination hn₁)
      have hf₂ : Q₂ ^ 2 - 4 * Q₂ * B₂ - 4 * B₂ ^ 2 = -7 ^ n :=
        mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) (by linear_combination hn₂)
      linear_combination (Q₂ ^ 2 - 4 * Q₂ * B₂ - 4 * B₂ ^ 2) * hf₁ - 7 ^ n * hf₂
  obtain ⟨K, hK3, hKe⟩ := hK
  rw [hc] at hKe
  have hA : (7 : ℤ) ^ n ∣ (Q₁ - 2 * B₁) * (Q₂ - 2 * B₂) + 8 * B₁ * B₂ := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨K + 8 * c ^ 2, by linear_combination hKe⟩
  obtain ⟨a, ha⟩ := hA
  rw [ha] at hKe
  have hN2 : ((7 : ℤ) ^ n) ^ 2 ≠ 0 := by positivity
  have hac : a ^ 2 - 8 * c ^ 2 = K :=
    mul_left_cancel₀ hN2 (by linear_combination hKe)
  have p1 := mul_lt_mul_of_pos_right hQB₁ (show (0 : ℤ) < B₂ by linarith)
  have p2 := mul_lt_mul_of_pos_right hQB₂ (show (0 : ℤ) < B₁ by linarith)
  have p3 := mul_le_mul_of_nonneg_right hBQ₁ (show (0 : ℤ) ≤ B₂ by linarith)
  have p4 := mul_le_mul_of_nonneg_right hBQ₂ (show (0 : ℤ) ≤ B₁ by linarith)
  have p5 : 0 < (Q₁ - 2 * B₁) * (Q₂ - 2 * B₂) :=
    mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hDneg : 7 ^ n * c < 0 := by rw [← hc]; linarith
  have hDA : 4 * (-(7 ^ n * c)) < 7 ^ n * a := by rw [← hc, ← ha]; linarith
  have hc0 : c < 0 := by
    by_contra hc0
    have : 0 ≤ 7 ^ n * c := mul_nonneg hN.le (not_lt.mp hc0)
    linarith
  have hca : -4 * c < a := by
    by_contra hca
    have h' := mul_le_mul_of_nonneg_left (not_lt.mp hca) hN.le
    linarith
  have hsq : 16 * c ^ 2 < a ^ 2 := by nlinarith
  have hK64 : K = 64 := by
    rcases hK3 with rfl | rfl | rfl
    · nlinarith
    · nlinarith
    · rfl
  subst hK64
  have hc2 : -2 ≤ c := by nlinarith
  have ha0 : 0 ≤ a := by linarith
  interval_cases c
  · have ha2 : a ^ 2 = 96 := by linear_combination hac
    exact sq_strict_between a 9 ha0 (by norm_num) (by rw [ha2]; norm_num) (by rw [ha2]; norm_num)
  · have ha2 : a ^ 2 = 72 := by linear_combination hac
    exact sq_strict_between a 8 ha0 (by norm_num) (by rw [ha2]; norm_num) (by rw [ha2]; norm_num)

/-- Two rows of the pair `(2, 3)` at one level, one on each branch modulo seven, do not
exist. -/
theorem two_three_rows_opposite (n : ℕ) (hn : 1 ≤ n) (μ₁ μ₂ Q₁ B₁ Q₂ B₂ : ℤ) (hμ₁ : μ₁ ≤ -1)
    (hd₁ : μ₁ ∣ 6) (hμ₂ : μ₂ ≤ -1) (hd₂ : μ₂ ∣ 6) (hc₁ : IsCoprime Q₁ B₁)
    (hc₂ : IsCoprime Q₂ B₂) (hB₁ : 1 ≤ B₁) (hBQ₁ : B₁ ≤ Q₁) (hQB₁ : 2 * Q₁ ≤ 3 * B₁)
    (hB₂ : 1 ≤ B₂) (hBQ₂ : B₂ ≤ Q₂) (hQB₂ : 2 * Q₂ ≤ 3 * B₂)
    (hn₁ : μ₁ * (2 * Q₁ ^ 2 - 6 * Q₁ * B₁ - 3 * B₁ ^ 2) = 6 * 7 ^ n)
    (hn₂ : μ₂ * (2 * Q₂ ^ 2 - 6 * Q₂ * B₂ - 3 * B₂ ^ 2) = 6 * 7 ^ n)
    (hb₁ : (7 : ℤ) ∣ Q₁ - B₁) (hb₂ : (7 : ℤ) ∣ Q₂ - 2 * B₂) : False := by
  have hN : (0 : ℤ) < 7 ^ n := by positivity
  have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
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
  have hc₂' : IsCoprime (3 * B₂ - Q₂) B₂ := by
    obtain ⟨u, v, huv⟩ := hc₂
    exact ⟨-u, v + 3 * u, by linear_combination huv⟩
  have hf₂' : (7 : ℤ) ^ n ∣
      2 * (3 * B₂ - Q₂) ^ 2 + (-6) * (3 * B₂ - Q₂) * B₂ + (-3) * B₂ ^ 2 := by
    have e : 2 * (3 * B₂ - Q₂) ^ 2 + (-6) * (3 * B₂ - Q₂) * B₂ + (-3) * B₂ ^ 2 =
        2 * Q₂ ^ 2 + (-6) * Q₂ * B₂ + (-3) * B₂ ^ 2 := by ring
    rw [e]
    exact hf μ₂ Q₂ B₂ hμ₂ hd₂ hn₂
  have h7 : (7 : ℤ) ∣ Q₁ * B₂ - (3 * B₂ - Q₂) * B₁ := by
    have e : Q₁ * B₂ - (3 * B₂ - Q₂) * B₁ = (Q₁ - B₁) * B₂ + (Q₂ - 2 * B₂) * B₁ := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left hb₁ _) (dvd_mul_of_dvd_left hb₂ _)
  have hD := form_branch_cross_dvd 2 (-6) (-3) (by norm_num) (by norm_num) n hn Q₁ B₁
    (3 * B₂ - Q₂) B₂ hc₁ hc₂' (hf μ₁ Q₁ B₁ hμ₁ hd₁ hn₁) hf₂' h7
  have hs₁ := hs μ₁ Q₁ B₁ hμ₁ hBQ₁ hQB₁ hn₁
  have hs₂ := hs μ₂ Q₂ B₂ hμ₂ hBQ₂ hQB₂ hn₂
  have hBB : (0 : ℤ) ≤ B₁ * B₂ := by nlinarith
  have hP := mul_le_mul hs₁ hs₂ (by positivity) (by positivity)
  have hlt : B₁ * B₂ < 7 ^ n := by
    by_contra hcon0
    have hcon := not_lt.mp hcon0
    have h' := mul_le_mul hcon hcon hN.le hBB
    nlinarith [mul_pos hN hN]
  have p1 := mul_le_mul_of_nonneg_right hQB₁ (show (0 : ℤ) ≤ B₂ by linarith)
  have p2 := mul_le_mul_of_nonneg_right hBQ₂ (show (0 : ℤ) ≤ B₁ by linarith)
  have p3 := mul_le_mul_of_nonneg_right hBQ₁ (show (0 : ℤ) ≤ B₂ by linarith)
  have p4 := mul_le_mul_of_nonneg_right hQB₂ (show (0 : ℤ) ≤ B₁ by linarith)
  have hD0 : Q₁ * B₂ - (3 * B₂ - Q₂) * B₁ = 0 :=
    cross_eq_zero_of_dvd (7 ^ n) _ hN hD (by linarith) (by linarith)
  have h2 : (2 * Q₁ - 3 * B₁) * B₂ = 0 := by linarith
  have h2' : 2 * Q₁ = 3 * B₁ := by
    rcases mul_eq_zero.mp h2 with h0 | h0
    · linarith
    · linarith
  have h7B : (7 : ℤ) ∣ B₁ := by
    have e : B₁ = 2 * (Q₁ - B₁) := by linarith
    rw [e]
    exact dvd_mul_of_dvd_right hb₁ 2
  have h7Q : (7 : ℤ) ∣ Q₁ := by
    have e : Q₁ = (Q₁ - B₁) + B₁ := by ring
    rw [e]
    exact dvd_add hb₁ h7B
  exact hp.not_isUnit (hc₁.isUnit_of_dvd' h7Q h7B)

/-- Two members of the class of the pair `(1, 4)` at one level `a ≥ 2` have one prefix row and one
suffix column. -/
theorem pair_one_four_level_unique (a : ℕ) (ha : 2 ≤ a) (x₁ y₁ x₂ y₂ : List ℕ)
    (hx₁ : Letters x₁) (hy₁ : Letters y₁) (hx₂ : Letters x₂) (hy₂ : Letters y₂)
    (hd₁ : den (x₁ ++ y₁) = 7 ^ (a - 1)) (h₁ : den (x₁ ++ [1, 4] ++ y₁) = 7 ^ a)
    (hd₂ : den (x₂ ++ y₂) = 7 ^ (a - 1)) (h₂ : den (x₂ ++ [1, 4] ++ y₂) = 7 ^ a) :
    (mat x₁).q = (mat x₂).q ∧ (mat x₁).b = (mat x₂).b ∧ (mat y₁).q = (mat y₂).q ∧
      (mat y₁).a = (mat y₂).a := by
  have opp : ∀ u₁ v₁ u₂ v₂ : List ℕ, Letters u₁ → Letters v₁ → Letters u₂ → Letters v₂ →
      den (u₁ ++ v₁) = 7 ^ (a - 1) → den (u₁ ++ [1, 4] ++ v₁) = 7 ^ a →
      den (u₂ ++ v₂) = 7 ^ (a - 1) → den (u₂ ++ [1, 4] ++ v₂) = 7 ^ a →
      (7 : ℤ) ∣ (mat u₁).q - (mat u₁).b → (7 : ℤ) ∣ (mat u₂).q - 3 * (mat u₂).b → False := by
    intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ he₁ g₁ he₂ g₂ hb₁ hb₂
    obtain ⟨μ₁, hμ₁, hB₁, hBQ₁, hQB₁, hq₁, ha₁, hn₁⟩ :=
      pair_one_four_window a ha u₁ v₁ hu₁ hv₁ he₁ g₁
    obtain ⟨μ₂, hμ₂, hB₂, hBQ₂, hQB₂, hq₂, ha₂, hn₂⟩ :=
      pair_one_four_window a ha u₂ v₂ hu₂ hv₂ he₂ g₂
    exact one_four_rows_opposite (a - 1) (by omega) μ₁ μ₂ _ _ _ _
      (one_four_norm_parity _ _ _ _ _ _ hμ₁ (isCoprime_mat_b_q u₁).symm hq₁ ha₁ hn₁).1
      (one_four_norm_parity _ _ _ _ _ _ hμ₂ (isCoprime_mat_b_q u₂).symm hq₂ ha₂ hn₂).1
      (isCoprime_mat_b_q u₁).symm (isCoprime_mat_b_q u₂).symm hB₁ hBQ₁ hQB₁ hB₂ hBQ₂ hQB₂
      hn₁ hn₂ hb₁ hb₂
  rcases pair_one_four_branch a ha x₁ y₁ hx₁ hy₁ hd₁ h₁ with hb₁ | hb₁ <;>
    rcases pair_one_four_branch a ha x₂ y₂ hx₂ hy₂ hd₂ h₂ with hb₂ | hb₂
  · apply pair_one_four_branch_unique a ha x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ hd₁ h₁ hd₂ h₂
    have e : (mat x₁).q * (mat x₂).b - (mat x₂).q * (mat x₁).b =
        ((mat x₁).q - (mat x₁).b) * (mat x₂).b - ((mat x₂).q - (mat x₂).b) * (mat x₁).b := by
      ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left hb₁ _) (dvd_mul_of_dvd_left hb₂ _)
  · exact (opp x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ hd₁ h₁ hd₂ h₂ hb₁ hb₂).elim
  · exact (opp x₂ y₂ x₁ y₁ hx₂ hy₂ hx₁ hy₁ hd₂ h₂ hd₁ h₁ hb₂ hb₁).elim
  · apply pair_one_four_branch_unique a ha x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ hd₁ h₁ hd₂ h₂
    have e : (mat x₁).q * (mat x₂).b - (mat x₂).q * (mat x₁).b =
        ((mat x₁).q - 3 * (mat x₁).b) * (mat x₂).b
          - ((mat x₂).q - 3 * (mat x₂).b) * (mat x₁).b := by
      ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left hb₁ _) (dvd_mul_of_dvd_left hb₂ _)

/-- Two members of the class of the pair `(2, 3)` at one level `a ≥ 2` have one prefix row and one
suffix column. -/
theorem pair_two_three_level_unique (a : ℕ) (ha : 2 ≤ a) (x₁ y₁ x₂ y₂ : List ℕ)
    (hx₁ : Letters x₁) (hy₁ : Letters y₁) (hx₂ : Letters x₂) (hy₂ : Letters y₂)
    (hd₁ : den (x₁ ++ y₁) = 7 ^ (a - 1)) (h₁ : den (x₁ ++ [2, 3] ++ y₁) = 7 ^ a)
    (hd₂ : den (x₂ ++ y₂) = 7 ^ (a - 1)) (h₂ : den (x₂ ++ [2, 3] ++ y₂) = 7 ^ a) :
    (mat x₁).q = (mat x₂).q ∧ (mat x₁).b = (mat x₂).b ∧ (mat y₁).q = (mat y₂).q ∧
      (mat y₁).a = (mat y₂).a := by
  have opp : ∀ u₁ v₁ u₂ v₂ : List ℕ, Letters u₁ → Letters v₁ → Letters u₂ → Letters v₂ →
      den (u₁ ++ v₁) = 7 ^ (a - 1) → den (u₁ ++ [2, 3] ++ v₁) = 7 ^ a →
      den (u₂ ++ v₂) = 7 ^ (a - 1) → den (u₂ ++ [2, 3] ++ v₂) = 7 ^ a →
      (7 : ℤ) ∣ (mat u₁).q - (mat u₁).b → (7 : ℤ) ∣ (mat u₂).q - 2 * (mat u₂).b → False := by
    intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ he₁ g₁ he₂ g₂ hb₁ hb₂
    obtain ⟨μ₁, hμ₁, hd₁', hB₁, hBQ₁, hQB₁, -, -, hn₁⟩ :=
      pair_two_three_window a ha u₁ v₁ hu₁ hv₁ he₁ g₁
    obtain ⟨μ₂, hμ₂, hd₂', hB₂, hBQ₂, hQB₂, -, -, hn₂⟩ :=
      pair_two_three_window a ha u₂ v₂ hu₂ hv₂ he₂ g₂
    exact two_three_rows_opposite (a - 1) (by omega) μ₁ μ₂ _ _ _ _ hμ₁ hd₁' hμ₂ hd₂'
      (isCoprime_mat_b_q u₁).symm (isCoprime_mat_b_q u₂).symm hB₁ hBQ₁ hQB₁ hB₂ hBQ₂ hQB₂
      hn₁ hn₂ hb₁ hb₂
  rcases pair_two_three_branch a ha x₁ y₁ hx₁ hy₁ hd₁ h₁ with hb₁ | hb₁ <;>
    rcases pair_two_three_branch a ha x₂ y₂ hx₂ hy₂ hd₂ h₂ with hb₂ | hb₂
  · apply pair_two_three_branch_unique a ha x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ hd₁ h₁ hd₂ h₂
    have e : (mat x₁).q * (mat x₂).b - (mat x₂).q * (mat x₁).b =
        ((mat x₁).q - (mat x₁).b) * (mat x₂).b - ((mat x₂).q - (mat x₂).b) * (mat x₁).b := by
      ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left hb₁ _) (dvd_mul_of_dvd_left hb₂ _)
  · exact (opp x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ hd₁ h₁ hd₂ h₂ hb₁ hb₂).elim
  · exact (opp x₂ y₂ x₁ y₁ hx₂ hy₂ hx₁ hy₁ hd₂ h₂ hd₁ h₁ hb₂ hb₁).elim
  · apply pair_two_three_branch_unique a ha x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ hd₁ h₁ hd₂ h₂
    have e : (mat x₁).q * (mat x₂).b - (mat x₂).q * (mat x₁).b =
        ((mat x₁).q - 2 * (mat x₁).b) * (mat x₂).b
          - ((mat x₂).q - 2 * (mat x₂).b) * (mat x₁).b := by
      ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left hb₁ _) (dvd_mul_of_dvd_left hb₂ _)

end ZarembaSeven

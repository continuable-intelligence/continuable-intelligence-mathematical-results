import ZarembaSeven.RowShape

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The five-free demand of a pure name.

Let `* = F(P, x, Q)` be the odd production of a pure name of a lettered binary carried system
(`P = X 1 *`, `Q = Y 1 *`), with the demand row `Row (s_P s_Q) s_P s_Q f₁ L₁ f₂ L₂` of
`pure_odd_demand` (`f₁ = s (X 0 P)`, `L₁ = s (Y 0 P)`, `f₂ = s (X 0 Q)`, `L₂ = s (Y 0 Q)`).

* `not_dvd_of_dvd_sq_le_three`: a prime `r ≥ 5` divides no divisor of `k ^ 2` with `1 ≤ k ≤ 3`.
* `not_dvd_forty_eight`: a prime `r ≥ 5` does not divide `48 = 7 ^ 2 - 1`.
* `demand_prime_transfer`: in a demand row a prime `r ≥ 5` dividing `q` divides `L₁`, and one
  dividing `p` divides `L₂` (`row_square_law`: `L₁ f₂ = k q`, `f₂ ∣ k ^ 2`, `k ≤ 3`).
* `rough_free_demand` (every prime `r ≥ 5`): if the demand link has the denominator
  `s (Y 0 P) s (Y 0 Q) = s_P s_Q` (`t = 1`), then no prime `r ≥ 5` divides `s_P s_Q`. The
  demand link is then a link of denominator `L₁ L₂`; `link_parent_row` and `row_square_law` on it
  make `s (Y 0 (Y 0 P))` and `s (Y 0 (Y 0 Q))` divisors of `k' ^ 2` with `k' ≤ 3`, and the right
  period law `cofactor_period_law_right` (`U = P`, `β = π = 0`) gives
  `L₁ ∣ 48 s_P ε s (Y 0 (Y 0 P))`; a prime `r ≥ 5` of `s_Q` would divide `s_P`, against
  `IsCoprime s_P s_Q`; the mirror at `Q`.
* `five_free_demand`: the case `r = 5`.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). -/

/-- A prime `r ≥ 5` divides no divisor of `k ^ 2` when `1 ≤ k ≤ 3`. -/
theorem not_dvd_of_dvd_sq_le_three {r f k : ℤ} (hr : Prime r) (hr5 : 5 ≤ r) (hk1 : 1 ≤ k)
    (hk3 : k ≤ 3) (hd : f ∣ k ^ 2) : ¬ r ∣ f := by
  intro h
  have hrk : r ∣ k := hr.dvd_of_dvd_pow (h.trans hd)
  have := Int.le_of_dvd (by omega) hrk
  omega

/-- A prime `r ≥ 5` does not divide `48`. -/
theorem not_dvd_forty_eight {r : ℤ} (hr : Prime r) (hr5 : 5 ≤ r) : ¬ r ∣ 48 := by
  intro h
  have e : (48 : ℤ) = 2 ^ 4 * 3 := by norm_num
  rw [e] at h
  rcases hr.dvd_or_dvd h with h2 | h3
  · have := Int.le_of_dvd (by norm_num) (hr.dvd_of_dvd_pow h2)
    omega
  · have := Int.le_of_dvd (by norm_num) h3
    omega

/-- In a demand row a prime `r ≥ 5` of `q` divides `L₁` and a prime `r ≥ 5` of `p` divides
`L₂`. -/
theorem demand_prime_transfer {r p q f₁ L₁ f₂ L₂ : ℤ} (hr : Prime r) (hr5 : 5 ≤ r)
    (h : Row (p * q) p q f₁ L₁ f₂ L₂) : (r ∣ q → r ∣ L₁) ∧ (r ∣ p → r ∣ L₂) := by
  obtain ⟨k, t, -, -, hkk, e1, e2, hk1, hk3⟩ := row_square_law h
  have hd₁ : f₁ ∣ k ^ 2 := ⟨t * f₂, by rw [← hkk]; ring⟩
  have hd₂ : f₂ ∣ k ^ 2 := ⟨t * f₁, by rw [← hkk]; ring⟩
  constructor
  · intro hq
    have h' : r ∣ L₁ * f₂ := by rw [e1]; exact dvd_mul_of_dvd_right hq k
    rcases hr.dvd_or_dvd h' with h'' | h''
    · exact h''
    · exact absurd h'' (not_dvd_of_dvd_sq_le_three hr hr5 hk1 hk3 hd₂)
  · intro hp
    have h' : r ∣ L₂ * f₁ := by rw [e2]; exact dvd_mul_of_dvd_right hp k
    rcases hr.dvd_or_dvd h' with h'' | h''
    · exact h''
    · exact absurd h'' (not_dvd_of_dvd_sq_le_three hr hr5 hk1 hk3 hd₁)

/-- The right period law at the base digits closes a prime `r ≥ 5`: if `r ∣ s (Y 0 U)`, the
cofactor `s (Y 0 (Y 0 U))` divides `k ^ 2` with `1 ≤ k ≤ 3`, and `s (Y 0 U)` divides
`48 s_U ε s (Y 0 (Y 0 U))`, then `r ∣ s_U`. -/
theorem prime_of_period_right {r sYU sU e sYYU k : ℤ} (hr : Prime r) (hr5 : 5 ≤ r)
    (he : e = 1 ∨ e = -1) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hd : sYYU ∣ k ^ 2)
    (hP : sYU ∣ 48 * sU * e * sYYU) (hrY : r ∣ sYU) : r ∣ sU := by
  have h := hrY.trans hP
  rcases hr.dvd_or_dvd h with h' | h'
  · rcases hr.dvd_or_dvd h' with h'' | h''
    · rcases hr.dvd_or_dvd h'' with h3 | h3
      · exact absurd h3 (not_dvd_forty_eight hr hr5)
      · exact h3
    · exfalso
      apply hr.not_isUnit
      rcases he with rfl | rfl
      · exact isUnit_of_dvd_one h''
      · exact isUnit_of_dvd_one ((dvd_neg).1 h'')
  · exact absurd h' (not_dvd_of_dvd_sq_le_three hr hr5 hk1 hk3 hd)

/-- (every prime `r ≥ 5`) If the demand link of the odd production `* = F(P, x, Q)` of a pure
name has the denominator `s (Y 0 P) s (Y 0 Q) = s_P s_Q`, then no prime `r ≥ 5` divides
`s_P s_Q`. -/
theorem rough_free_demand {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (star : ι)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
    (hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hkap : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X γ B) * ε (X γ A) * s (Y γ A) - s A * s (X γ A) * ε (X γ B) * s (Y γ B)) = 0)
    (hclosed : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ → (X γ A, X γ B, n, m) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (h1 : s star = 1)
    (ht : s (Y 0 (X 1 star)) * s (Y 0 (Y 1 star)) = s (X 1 star) * s (Y 1 star))
    (r : ℤ) (hr : Prime r) (hr5 : 5 ≤ r) : ¬ r ∣ s (X 1 star) * s (Y 1 star) := by
  obtain ⟨-, -, hcop, hrow⟩ :=
    pure_odd_demand N₀ s ε x X Y Λ W star hW hq hdet hs hε h7 hx hends hlam
    hprod hlink h1
  set P := X 1 star with hP
  set Q := Y 1 star with hQ
  obtain ⟨tq, tp⟩ := demand_prime_transfer hr hr5 hrow
  -- the demand link, read as a link of denominator s (Y 0 P) s (Y 0 Q)
  have hl : (Y 0 P, Y 0 Q, 7 ^ 1 * s star - x 1 star * s P * s Q,
      s (Y 0 P) * s (Y 0 Q)) ∈ Λ := by
    rw [ht]
    exact hprod 1 (by norm_num) 0 (by norm_num) star
  have h7PQ : IsCoprime (s P * s Q) 7 := (h7 P).mul_left (h7 Q)
  have hmn : IsCoprime (s (Y 0 P) * s (Y 0 Q)) (7 ^ 1 * s star - x 1 star * s P * s Q) := by
    rw [ht]
    have e : (7 : ℤ) ^ 1 * s star - x 1 star * s P * s Q = 7 + s P * s Q * (-x 1 star) := by
      rw [h1]; ring
    rw [e]
    exact h7PQ.add_mul_left_right _
  have hrow2 := link_parent_row N₀ s ε x X Y Λ W hW hq hdet hs hε h7 hx hends hkap hclosed hlink
    _ _ _ _ hl (mul_pos (hs _) (hs _)) ((h7 _).mul_left (h7 _)) hmn
  obtain ⟨k', t', -, -, hkk', -, -, hk1', hk3'⟩ := row_square_law hrow2
  have hdA : s (Y 0 (Y 0 P)) ∣ k' ^ 2 := ⟨t' * s (Y 0 (Y 0 Q)), by rw [← hkk']; ring⟩
  have hdB : s (Y 0 (Y 0 Q)) ∣ k' ^ 2 := ⟨t' * s (Y 0 (Y 0 P)), by rw [← hkk']; ring⟩
  -- the right period law at P and at Q
  have lawP := cofactor_period_law_right N₀ s ε x X Y W hW hq hdet P 0 0 (by norm_num)
    (by norm_num) (h7 _)
  have lawQ := cofactor_period_law_right N₀ s ε x X Y W hW hq hdet Q 0 0 (by norm_num)
    (by norm_num) (h7 _)
  intro hr'
  have hnu : ¬ (r ∣ s P ∧ r ∣ s Q) := fun ⟨a, b⟩ => hr.not_isUnit (hcop.isUnit_of_dvd' a b)
  rcases hr.dvd_or_dvd hr' with hrP | hrQ
  · exact hnu ⟨hrP, prime_of_period_right hr hr5 (hε _) hk1' hk3' hdB lawQ (tp hrP)⟩
  · exact hnu ⟨prime_of_period_right hr hr5 (hε _) hk1' hk3' hdA lawP (tq hrQ), hrQ⟩

/-- `five_free_demand`: under `t = 1` the prime five does not divide `s_P s_Q`. -/
theorem five_free_demand {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (star : ι)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
    (hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hkap : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X γ B) * ε (X γ A) * s (Y γ A) - s A * s (X γ A) * ε (X γ B) * s (Y γ B)) = 0)
    (hclosed : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ → (X γ A, X γ B, n, m) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (h1 : s star = 1)
    (ht : s (Y 0 (X 1 star)) * s (Y 0 (Y 1 star)) = s (X 1 star) * s (Y 1 star)) :
    ¬ 5 ∣ s (X 1 star) * s (Y 1 star) :=
  rough_free_demand N₀ s ε x X Y Λ W star hW hq hdet hs hε h7 hx hends
    hlam hprod hkap hclosed hlink h1 ht 5
    (Int.prime_iff_natAbs_prime.2 (by norm_num)) le_rfl

end ZarembaSeven

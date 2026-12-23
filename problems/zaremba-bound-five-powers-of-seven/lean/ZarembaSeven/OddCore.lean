import ZarembaSeven.FiveFreeDemand

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The rough-free odd demand and the scaled square law.

* `rough_core`: the arithmetic of one side. If an integer `r ≥ 5` divides the linked half `L` and
  is at most `q` and both cofactors `a, b` of the even production of the linked name
  (`13 a b ≤ 42 L`), while `13 f L ≤ 42 p`, `p q ≤ 22` and `(p, f, L)` is gcd-closed, then
  `False`: the heights give `169 r ^ 2 ≤ 1764 p` and `p r ≤ 22`, so `r = 5`, `L = 10`, `f = 1`,
  `p = 4`, and the common divisor two of `p` and `L` does not divide `f`.
* `dvd_of_period_right`: a prime `r ≥ 5` of `L ∣ 48 s_U ε b` prime to `s_U` divides `b`.
* `rough_free_odd_demand` (with no hypothesis on `t`): under the hypotheses of
  `pure_odd_demand` alone, no prime `r ≥ 5` divides `s_P s_Q`. A prime `r ≥ 5` of `s_Q` divides
  `L₁ = s (Y 0 P)` (`demand_prime_transfer`), then `s (Y 0 (Y 0 P))` (right period law at
  `(P, 0, 0)`), then `s (X 0 (Y 0 P))` (the gcd-closed triple of the even production of `Y 0 P`),
  and `rough_core` closes; the mirror at `Q`.
* `five_free_odd_demand`: the case `r = 5`.
* `row_square_law_scaled`: a `Row m p q f₁ L₁ f₂ L₂` with `m u = p q` and `L₁ L₂ = t m` has
  `t u f₁ f₂ = j ^ 2`, `L₁ f₂ u = j q`, `L₂ f₁ u = j p` with `j ≥ 1`, and `169 f₁ f₂ t ≤ 1764 u`.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`); the case split
`r = 5 ∨ r = 6` in `rough_core` is derived by `omega` from the law bound `r ≤ 6`. -/

/-- The arithmetic of one side of a demand row with a prime `r ≥ 5` carried down two levels. -/
theorem rough_core {r p q f L a b : ℤ} (hr5 : 5 ≤ r) (hp : 0 < p) (hf : 0 < f) (hL : 0 < L)
    (ha : 0 < a) (h22 : p * q ≤ 22) (hrq : r ≤ q) (hra : r ≤ a) (hrb : r ≤ b)
    (hrL : r ∣ L) (hab : 13 * (a * b) ≤ 42 * L) (hfL : 13 * (f * L) ≤ 42 * p)
    (g : GcdClosed p f L) : False := by
  have h1 : 13 * (r * r) ≤ 42 * L := by
    have : r * r ≤ a * b := mul_le_mul hra hrb (by omega) ha.le
    linarith
  have h2 : 13 * L ≤ 42 * p := by nlinarith
  have h3 : p * r ≤ 22 := by nlinarith
  have h4 : 169 * (r * r) ≤ 1764 * p := by linarith
  have h5 : r ≤ 6 := by nlinarith
  have hr' : r = 5 ∨ r = 6 := by omega
  rcases hr' with rfl | rfl
  · obtain ⟨c, rfl⟩ := hrL
    have hp4 : p ≤ 4 := by omega
    have hc : c = 2 := by omega
    subst hc
    have hf1 : f = 1 := by nlinarith
    subst hf1
    have hp4' : p = 4 := by omega
    subst hp4'
    have h2f := (g 2).2.1 (by norm_num) (by norm_num)
    norm_num at h2f
  · omega

/-- A prime `r ≥ 5` of `L`, with `L ∣ 48 s_U ε b`, `ε = ± 1` and `r` prime to `s_U`, divides `b`. -/
theorem dvd_of_period_right {r L sU e b : ℤ} (hr : Prime r) (hr5 : 5 ≤ r)
    (he : e = 1 ∨ e = -1) (hP : L ∣ 48 * sU * e * b) (hrL : r ∣ L) (hrU : ¬ r ∣ sU) :
    r ∣ b := by
  have h := hrL.trans hP
  rcases hr.dvd_or_dvd h with h' | h'
  · exfalso
    rcases hr.dvd_or_dvd h' with h'' | h''
    · rcases hr.dvd_or_dvd h'' with h3 | h3
      · exact not_dvd_forty_eight hr hr5 h3
      · exact hrU h3
    · apply hr.not_isUnit
      rcases he with rfl | rfl
      · exact isUnit_of_dvd_one h''
      · exact isUnit_of_dvd_one ((dvd_neg).1 h'')
  · exact h'

/-- (general form) The odd production `* = F(P, x, Q)` of a pure name of a lettered system:
no prime `r ≥ 5` divides `s_P s_Q`; no hypothesis on the demand denominator. -/
theorem rough_free_odd_demand {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (h1 : s star = 1)
    (r : ℤ) (hr : Prime r) (hr5 : 5 ≤ r) : ¬ r ∣ s (X 1 star) * s (Y 1 star) := by
  obtain ⟨-, h22, hcop, hrow⟩ :=
    pure_odd_demand N₀ s ε x X Y Λ W star hW hq hdet hs hε h7 hx hends hlam
    hprod hlink h1
  set P := X 1 star with hP
  set Q := Y 1 star with hQ
  obtain ⟨tq, tp⟩ := demand_prime_transfer hr hr5 hrow
  have lawP := cofactor_period_law_right N₀ s ε x X Y W hW hq hdet P 0 0 (by norm_num)
    (by norm_num) (h7 _)
  have lawQ := cofactor_period_law_right N₀ s ε x X Y W hW hq hdet Q 0 0 (by norm_num)
    (by norm_num) (h7 _)
  obtain ⟨loA, -, gA⟩ := even_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends (Y 0 P)
  obtain ⟨loB, -, gB⟩ := even_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends (Y 0 Q)
  have hnu : ∀ a b : ℤ, a = s P → b = s Q → ¬ (r ∣ a ∧ r ∣ b) := by
    rintro a b rfl rfl ⟨u, v⟩
    exact hr.not_isUnit (hcop.isUnit_of_dvd' u v)
  intro hr'
  rcases hr.dvd_or_dvd hr' with hrP | hrQ
  · have hL := tp hrP
    have hb := dvd_of_period_right hr hr5 (hε _) lawQ hL (fun h => hnu _ _ rfl rfl ⟨hrP, h⟩)
    have ha := (gB r).2.1 hL hb
    exact rough_core hr5 (hs Q) hrow.pos.2.2.2.2.2.1 (hs _) (hs _)
      (by rw [mul_comm]; exact h22) (Int.le_of_dvd (hs _) hrP) (Int.le_of_dvd (hs _) ha)
      (Int.le_of_dvd (hs _) hb) hL loB hrow.height_right hrow.gcd_right
  · have hL := tq hrQ
    have hb := dvd_of_period_right hr hr5 (hε _) lawP hL (fun h => hnu _ _ rfl rfl ⟨h, hrQ⟩)
    have ha := (gA r).2.1 hL hb
    exact rough_core hr5 (hs P) hrow.pos.2.2.2.1 (hs _) (hs _) h22
      (Int.le_of_dvd (hs _) hrQ) (Int.le_of_dvd (hs _) ha) (Int.le_of_dvd (hs _) hb) hL loA
      hrow.height_left hrow.gcd_left

/-- (general form at five) The prime five does not divide `s_P s_Q`. -/
theorem five_free_odd_demand {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (h1 : s star = 1) :
    ¬ 5 ∣ s (X 1 star) * s (Y 1 star) :=
  rough_free_odd_demand N₀ s ε x X Y Λ W star hW hq hdet hs hε h7 hx hends hlam
    hprod hlink h1 5
    (Int.prime_iff_natAbs_prime.2 (by norm_num)) le_rfl

/-- The scaled square law of a `Row`: with `m u = p q` and `L₁ L₂ = t m`, the number
`t u f₁ f₂` is a square `j ^ 2` with `j ≥ 1`, `L₁ f₂ u = j q`, `L₂ f₁ u = j p`, and
`169 f₁ f₂ t ≤ 1764 u`. -/
theorem row_square_law_scaled {m u p q f₁ L₁ f₂ L₂ t : ℤ} (h : Row m p q f₁ L₁ f₂ L₂)
    (hmu : m * u = p * q) (ht : L₁ * L₂ = t * m) :
    ∃ j : ℤ, t * u * f₁ * f₂ = j ^ 2 ∧ L₁ * f₂ * u = j * q ∧ L₂ * f₁ * u = j * p ∧ 1 ≤ j ∧
      169 * (f₁ * f₂ * t) ≤ 1764 * u := by
  obtain ⟨⟨hm, hp, hq, hf₁, hL₁, hf₂, hL₂⟩, hk, -, -, -, h1, h2, -, -, -, -⟩ := h
  have hu : 0 < u := by
    by_contra hneg
    have : m * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm.le (not_lt.mp hneg)
    nlinarith [mul_pos hp hq]
  have c1 : q ^ 2 * (t * u * f₁ * f₂) = (L₁ * f₂ * u) ^ 2 := by
    have e : p * (q ^ 2 * f₁ * t - f₂ * L₁ ^ 2 * u) = 0 := by
      linear_combination (-(q * f₁ * t)) * hmu + (L₁ * u) * hk - (q * f₁ * u) * ht
    rcases mul_eq_zero.1 e with h0 | h0
    · exact absurd h0 hp.ne'
    · linear_combination (f₂ * u) * h0
  have hq2 : q ^ 2 ∣ (L₁ * f₂ * u) ^ 2 := ⟨t * u * f₁ * f₂, c1.symm⟩
  obtain ⟨j, hj⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 hq2
  have hjj : t * u * f₁ * f₂ = j ^ 2 := by
    have e : q ^ 2 * (t * u * f₁ * f₂) = q ^ 2 * j ^ 2 := by rw [c1, hj]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hq.ne') e
  have hj0 : 0 < j := by
    by_contra hneg
    have h0 : q * j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq.le (not_lt.mp hneg)
    have : 0 < L₁ * f₂ * u := mul_pos (mul_pos hL₁ hf₂) hu
    linarith
  have c2 : (L₂ * f₁ * u - j * p) * (L₂ * f₁ * u + j * p) = 0 := by
    have e : q * (L₂ ^ 2 * f₁ * u - t * f₂ * p ^ 2) = 0 := by
      linear_combination (L₂ * u) * hk + (p * f₂ * u) * ht + (p * f₂ * t) * hmu
    rcases mul_eq_zero.1 e with h0 | h0
    · exact absurd h0 hq.ne'
    · linear_combination (f₁ * u) * h0 + p ^ 2 * hjj
  have hpos : 0 < L₂ * f₁ * u + j * p := by
    have := mul_pos (mul_pos hL₂ hf₁) hu
    have := mul_pos hj0 hp
    linarith
  have e2 : L₂ * f₁ * u = j * p := by
    rcases mul_eq_zero.1 c2 with h0 | h0
    · linear_combination h0
    · exact absurd h0 hpos.ne'
  have hprod : 13 * (f₁ * L₁) * (13 * (f₂ * L₂)) ≤ 42 * p * (42 * q) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have e : 13 * (f₁ * L₁) * (13 * (f₂ * L₂)) = 169 * (f₁ * f₂ * t) * m := by
    rw [show 13 * (f₁ * L₁) * (13 * (f₂ * L₂)) = 169 * (f₁ * f₂) * (L₁ * L₂) by ring, ht]
    ring
  have e' : 42 * p * (42 * q) = 1764 * u * m := by
    rw [show 42 * p * (42 * q) = 1764 * (p * q) by ring, ← hmu]
    ring
  rw [e, e'] at hprod
  have hb : 169 * (f₁ * f₂ * t) ≤ 1764 * u := le_of_mul_le_mul_right hprod hm
  exact ⟨j, hjj, by rw [hj]; ring, e2, hj0, hb⟩

end ZarembaSeven

import ZarembaSeven.PureRowLaws
import ZarembaSeven.OddCoreSet

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The exchange law at a pure name.

At a pure name (s star = 1) the odd production has halves of cofactors {1, 2}, {2, 3} or {3, 4}
(pure_odd_shapes: odd_core_set, pure_half_odd_demand and pure_three_half), and in every case the
even rows of the halves are the exchange rows: the X-child of each half is pure and the Y-child of
each half carries the cofactor of the other half (pure_odd_exchange). The cases {2, 3} and {3, 4}
are exch_core_23 (three-adic) and exch_core_34 (two-adic) read through the production link at the
level N₀, hlam at (star, 1, 0) and the shaped windows; the case {1, 2} is twohalf_cascade.

Decide sites: none. -/

/-- Four divides n when it divides an odd multiple of n. -/
theorem dvd_four_of_odd_mul {k n : ℤ} (hk : Odd k) (h : (4 : ℤ) ∣ k * n) : (4 : ℤ) ∣ n := by
  obtain ⟨r, rfl⟩ := hk
  have hc : IsCoprime (4 : ℤ) (2 * r + 1) := ⟨-(r * r + r), 2 * r + 1, by ring⟩
  have h' : (4 : ℤ) ∣ n * (2 * r + 1) := by rwa [mul_comm] at h
  exact hc.dvd_of_dvd_mul_right h'

/-- Two divides n when it divides an odd multiple of n. -/
theorem dvd_two_of_odd_mul {k n : ℤ} (hk : Odd k) (h : (2 : ℤ) ∣ k * n) : (2 : ℤ) ∣ n := by
  obtain ⟨r, rfl⟩ := hk
  have hc : IsCoprime (2 : ℤ) (2 * r + 1) := ⟨-r, 1, by ring⟩
  have h' : (2 : ℤ) ∣ n * (2 * r + 1) := by rwa [mul_comm] at h
  exact hc.dvd_of_dvd_mul_right h'

/-- An odd multiple of a power of seven is odd. -/
theorem odd_five_pow_seven (c : ℤ) (hc : Odd c) (N : ℕ) : Odd (c * 7 ^ N) :=
  hc.mul (Odd.pow ⟨3, by norm_num⟩)

/-- Arithmetic core of the exchange for the halves {2, 3}: the even rows (a, u) of the 2-half and
(c, w) of the 3-half, joined by hlam and by a link of denominator six, are (1, 3) and (1, 2). -/
theorem exch_core_23 (a u c w aP aQ k : ℤ) (ha : 0 < a) (hu : 0 < u) (hc : 0 < c) (hw : 0 < w)
    (hP : 2 * (a * u) < 5 * 2) (hQ : 2 * (c * w) < 5 * 3) (hl : 3 * a * w = 2 * c * u)
    (hk : ¬ (3 : ℤ) ∣ k) (hlink : 6 * (w * aP - u * aQ) = k * u * w) :
    a = 1 ∧ u = 3 ∧ c = 1 ∧ w = 2 := by
  have h3l : (3 : ℤ) ∣ k * u * w := ⟨2 * (w * aP - u * aQ), by linear_combination (-1 : ℤ) * hlink⟩
  have h3r : (3 : ℤ) ∣ 2 * c * u := ⟨a * w, by linear_combination (-1 : ℤ) * hl⟩
  by_cases h3u : (3 : ℤ) ∣ u
  · obtain ⟨t, rfl⟩ := h3u
    have ht : t = 1 := by nlinarith
    subst ht
    have ha1 : a = 1 := by nlinarith
    subst ha1
    have hw2 : w = 2 * c := by linarith
    subst hw2
    have hc1 : c = 1 := by nlinarith
    subst hc1
    norm_num
  · have h3w : (3 : ℤ) ∣ w := by
      rcases Int.prime_three.dvd_or_dvd h3l with h | h
      · rcases Int.prime_three.dvd_or_dvd h with h | h
        · exact absurd h hk
        · exact absurd h h3u
      · exact h
    have h3c : (3 : ℤ) ∣ c := by
      rcases Int.prime_three.dvd_or_dvd h3r with h | h
      · rcases Int.prime_three.dvd_or_dvd h with h | h
        · norm_num at h
        · exact h
      · exact absurd h h3u
    have e1 := Int.le_of_dvd hw h3w
    have e2 := Int.le_of_dvd hc h3c
    nlinarith

/-- Arithmetic core of the exchange for the halves {3, 4}: the even rows (a, u) of the 3-half and
(c, w) of the 4-half, joined by hlam and by a link of denominator twelve with an odd numerator,
are (1, 4) and (1, 3). -/
theorem exch_core_34 (a u c w aP aQ k : ℤ) (ha : 0 < a) (hu : 0 < u) (hc : 0 < c) (hw : 0 < w)
    (hP : 2 * (a * u) < 5 * 3) (hQ : 2 * (c * w) < 5 * 4) (hl : 4 * a * w = 3 * c * u)
    (hk : Odd k) (hlink : 12 * (w * aP - u * aQ) = k * u * w) :
    a = 1 ∧ u = 4 ∧ c = 1 ∧ w = 3 := by
  have h4uw : (4 : ℤ) ∣ k * (u * w) :=
    ⟨3 * (w * aP - u * aQ), by linear_combination (-1 : ℤ) * hlink⟩
  have huw : (4 : ℤ) ∣ u * w := dvd_four_of_odd_mul hk h4uw
  have h4cu : (4 : ℤ) ∣ 3 * (c * u) := ⟨a * w, by linear_combination (-1 : ℤ) * hl⟩
  have hcu : (4 : ℤ) ∣ c * u := dvd_four_of_odd_mul ⟨1, by norm_num⟩ h4cu
  rcases Int.even_or_odd u with ⟨u1, hu1⟩ | huo
  · rcases Int.even_or_odd u1 with ⟨u2, hu2⟩ | hu1o
    · -- four divides u: u = 4, then a = 1 and w = 3 c
      have hu4 : u = 4 * u2 := by omega
      subst hu4
      have hu2p : 1 ≤ u2 := by omega
      have ha1 : a = 1 := by nlinarith
      subst ha1
      have hu21 : u2 = 1 := by linarith
      subst hu21
      have hw3 : w = 3 * c := by linarith
      subst hw3
      have hc1 : c = 1 := by nlinarith
      subst hc1
      norm_num
    · -- u = 2 u1 with u1 odd: c and w are even, and the link makes w = 4, against u1 odd
      have hu' : u = 2 * u1 := by omega
      subst hu'
      have h2c : (2 : ℤ) ∣ c := by
        obtain ⟨t, ht⟩ := hcu
        have h2 : (2 : ℤ) ∣ u1 * c := ⟨t, by linarith⟩
        exact dvd_two_of_odd_mul hu1o h2
      obtain ⟨c', rfl⟩ := h2c
      have h2w : (2 : ℤ) ∣ w := by
        obtain ⟨t, ht⟩ := huw
        have h2 : (2 : ℤ) ∣ u1 * w := ⟨t, by linarith⟩
        exact dvd_two_of_odd_mul hu1o h2
      obtain ⟨w', rfl⟩ := h2w
      have hc' : 0 < c' := by omega
      have hw' : 0 < w' := by omega
      have hcw : c' * w' ≤ 2 := by nlinarith
      have h2w' : (2 : ℤ) ∣ w' := by
        have h2 : (2 : ℤ) ∣ k * (u1 * w') := ⟨3 * (w' * aP - u1 * aQ), by linarith⟩
        exact dvd_two_of_odd_mul hu1o (dvd_two_of_odd_mul hk h2)
      have hw'2 : 2 ≤ w' := Int.le_of_dvd hw' h2w'
      have hc'1 : c' = 1 := by nlinarith
      subst hc'1
      have hw'2' : w' = 2 := by linarith
      subst hw'2'
      obtain ⟨r, hr⟩ := hu1o
      omega
  · -- u odd: four divides c and w, against the window of the 4-half
    have h4c : (4 : ℤ) ∣ c := dvd_four_of_odd_mul huo (by rwa [mul_comm] at hcu)
    have h4w : (4 : ℤ) ∣ w := dvd_four_of_odd_mul huo huw
    have e1 := Int.le_of_dvd hc h4c
    have e2 := Int.le_of_dvd hw h4w
    nlinarith

/-- (Exchange, halves {2, 3}) At a pure name whose odd production has halves of cofactors 2 (P)
and 3 (Q), in either order, the connector is 1 and the even rows of the halves are the exchange
rows: s (X 0 P) = 1, s (Y 0 P) = 3, s (X 0 Q) = 1, s (Y 0 Q) = 2. -/
theorem pure_odd_exchange_23 {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (hs : ∀ U, 0 < s U)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1) (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hq : ∀ U, (W N₀ U).q = s U * 7 ^ N₀)
    (hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hlink : ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W N₀ A).a - s A * (W N₀ B).a) = c₂ * s A * s B * 7 ^ N₀)
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U) (star : ι) (h1 : s star = 1)
    (P Q : ι) (hPQ : (P = X 1 star ∧ Q = Y 1 star) ∨ (P = Y 1 star ∧ Q = X 1 star))
    (hP : s P = 2) (hQ : s Q = 3) :
    x 1 star = 1 ∧ s (X 0 P) = 1 ∧ s (Y 0 P) = s Q ∧ s (X 0 Q) = 1 ∧ s (Y 0 Q) = s P := by
  have hwin := prod_window N₀ s x X Y Λ W hs hq hprod hlink h0
  have wl : ∀ V, 2 * (s (X 0 V) * s (Y 0 V)) < 5 * s V := by
    intro V
    have h := window_prod_lt _ _ _ _ (hx 0 V).1 (hs _) (hs _) (hwin 0 (by norm_num) V)
    rw [pow_zero, one_mul] at h
    exact h
  have hl := hlink _ _ _ _ (hprod 1 (by norm_num) 0 (by norm_num) star)
  have hlm := hlam 1 (by norm_num) 0 (by norm_num) star
  have w1 := hwin 1 (by norm_num) star
  have hR := three_not_dvd_pow_seven N₀
  have hx1 := hx 1 star
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hP, hQ, h1] at w1 hl
    rw [hP, hQ] at hlm
    have e1 := le_abs_self (7 ^ 1 * 1 - x 1 star * 2 * 3)
    have e2 := neg_abs_le (7 ^ 1 * 1 - x 1 star * 2 * 3)
    have hx1' : x 1 star = 1 := by linarith
    rw [hx1'] at hl
    have hsig := eq_of_signed (3 * s (X 0 (X 1 star)) * s (Y 0 (Y 1 star)))
      (2 * s (X 0 (Y 1 star)) * s (Y 0 (X 1 star))) (ε (Y 0 (X 1 star))) (ε (Y 0 (Y 1 star)))
      (by have := hs (X 0 (X 1 star)); have := hs (Y 0 (Y 1 star)); positivity)
      (by have := hs (X 0 (Y 1 star)); have := hs (Y 0 (X 1 star)); positivity)
      (hε _) (hε _) (by linear_combination hlm)
    have hP' := wl (X 1 star)
    have hQ' := wl (Y 1 star)
    rw [hP] at hP'
    rw [hQ] at hQ'
    obtain ⟨f1, f2, f3, f4⟩ := exch_core_23 (s (X 0 (X 1 star))) (s (Y 0 (X 1 star)))
      (s (X 0 (Y 1 star))) (s (Y 0 (Y 1 star))) (W N₀ (Y 0 (X 1 star))).a
      (W N₀ (Y 0 (Y 1 star))).a (7 ^ N₀) (hs _) (hs _) (hs _) (hs _) hP' hQ' hsig hR
      (by linear_combination hl)
    exact ⟨hx1', f1, by rw [f2, hQ], f3, by rw [f4, hP]⟩
  · rw [hP, hQ, h1] at w1 hl
    rw [hP, hQ] at hlm
    have e1 := le_abs_self (7 ^ 1 * 1 - x 1 star * 3 * 2)
    have e2 := neg_abs_le (7 ^ 1 * 1 - x 1 star * 3 * 2)
    have hx1' : x 1 star = 1 := by linarith
    rw [hx1'] at hl
    have hsig := eq_of_signed (3 * s (X 0 (Y 1 star)) * s (Y 0 (X 1 star)))
      (2 * s (X 0 (X 1 star)) * s (Y 0 (Y 1 star))) (ε (Y 0 (Y 1 star))) (ε (Y 0 (X 1 star)))
      (by have := hs (X 0 (Y 1 star)); have := hs (Y 0 (X 1 star)); positivity)
      (by have := hs (X 0 (X 1 star)); have := hs (Y 0 (Y 1 star)); positivity)
      (hε _) (hε _) (by linear_combination (-1 : ℤ) * hlm)
    have hP' := wl (Y 1 star)
    have hQ' := wl (X 1 star)
    rw [hP] at hP'
    rw [hQ] at hQ'
    obtain ⟨f1, f2, f3, f4⟩ := exch_core_23 (s (X 0 (Y 1 star))) (s (Y 0 (Y 1 star)))
      (s (X 0 (X 1 star))) (s (Y 0 (X 1 star))) (W N₀ (Y 0 (Y 1 star))).a
      (W N₀ (Y 0 (X 1 star))).a (-(7 ^ N₀)) (hs _) (hs _) (hs _) (hs _) hP' hQ' hsig
      (fun h => hR (dvd_neg.mp h))
      (by linear_combination (-1 : ℤ) * hl)
    exact ⟨hx1', f1, by rw [f2, hQ], f3, by rw [f4, hP]⟩

/-- (Exchange, halves {3, 4}) At a pure name whose odd production has halves of cofactors 3 (P)
and 4 (Q), in either order, the connector is 1, the link value is -5/12 and the even rows of the
halves are the exchange rows: s (X 0 P) = 1, s (Y 0 P) = 4, s (X 0 Q) = 1, s (Y 0 Q) = 3. -/
theorem pure_odd_exchange_34 {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (hs : ∀ U, 0 < s U)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1) (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hq : ∀ U, (W N₀ U).q = s U * 7 ^ N₀)
    (hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hlink : ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W N₀ A).a - s A * (W N₀ B).a) = c₂ * s A * s B * 7 ^ N₀)
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U) (star : ι) (h1 : s star = 1)
    (P Q : ι) (hPQ : (P = X 1 star ∧ Q = Y 1 star) ∨ (P = Y 1 star ∧ Q = X 1 star))
    (hP : s P = 3) (hQ : s Q = 4) :
    x 1 star = 1 ∧ s (X 0 P) = 1 ∧ s (Y 0 P) = s Q ∧ s (X 0 Q) = 1 ∧ s (Y 0 Q) = s P := by
  have hwin := prod_window N₀ s x X Y Λ W hs hq hprod hlink h0
  have wl : ∀ V, 2 * (s (X 0 V) * s (Y 0 V)) < 5 * s V := by
    intro V
    have h := window_prod_lt _ _ _ _ (hx 0 V).1 (hs _) (hs _) (hwin 0 (by norm_num) V)
    rw [pow_zero, one_mul] at h
    exact h
  have hl := hlink _ _ _ _ (hprod 1 (by norm_num) 0 (by norm_num) star)
  have hlm := hlam 1 (by norm_num) 0 (by norm_num) star
  have w1 := hwin 1 (by norm_num) star
  have hR := three_not_dvd_pow_seven N₀
  have hx1 := hx 1 star
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hP, hQ, h1] at w1 hl
    rw [hP, hQ] at hlm
    have e1 := le_abs_self (7 ^ 1 * 1 - x 1 star * 3 * 4)
    have e2 := neg_abs_le (7 ^ 1 * 1 - x 1 star * 3 * 4)
    have hx1' : x 1 star = 1 := by linarith
    rw [hx1'] at hl
    have hsig := eq_of_signed (4 * s (X 0 (X 1 star)) * s (Y 0 (Y 1 star)))
      (3 * s (X 0 (Y 1 star)) * s (Y 0 (X 1 star))) (ε (Y 0 (X 1 star))) (ε (Y 0 (Y 1 star)))
      (by have := hs (X 0 (X 1 star)); have := hs (Y 0 (Y 1 star)); positivity)
      (by have := hs (X 0 (Y 1 star)); have := hs (Y 0 (X 1 star)); positivity)
      (hε _) (hε _) (by linear_combination hlm)
    have hP' := wl (X 1 star)
    have hQ' := wl (Y 1 star)
    rw [hP] at hP'
    rw [hQ] at hQ'
    obtain ⟨f1, f2, f3, f4⟩ := exch_core_34 (s (X 0 (X 1 star))) (s (Y 0 (X 1 star)))
      (s (X 0 (Y 1 star))) (s (Y 0 (Y 1 star))) (W N₀ (Y 0 (X 1 star))).a
      (W N₀ (Y 0 (Y 1 star))).a (-5 * 7 ^ N₀) (hs _) (hs _) (hs _) (hs _) hP' hQ' hsig
      (odd_five_pow_seven (-5) ⟨-3, by norm_num⟩ N₀)
      (by linear_combination hl)
    exact ⟨hx1', f1, by rw [f2, hQ], f3, by rw [f4, hP]⟩
  · rw [hP, hQ, h1] at w1 hl
    rw [hP, hQ] at hlm
    have e1 := le_abs_self (7 ^ 1 * 1 - x 1 star * 4 * 3)
    have e2 := neg_abs_le (7 ^ 1 * 1 - x 1 star * 4 * 3)
    have hx1' : x 1 star = 1 := by linarith
    rw [hx1'] at hl
    have hsig := eq_of_signed (4 * s (X 0 (Y 1 star)) * s (Y 0 (X 1 star)))
      (3 * s (X 0 (X 1 star)) * s (Y 0 (Y 1 star))) (ε (Y 0 (Y 1 star))) (ε (Y 0 (X 1 star)))
      (by have := hs (X 0 (Y 1 star)); have := hs (Y 0 (X 1 star)); positivity)
      (by have := hs (X 0 (X 1 star)); have := hs (Y 0 (Y 1 star)); positivity)
      (hε _) (hε _) (by linear_combination (-1 : ℤ) * hlm)
    have hP' := wl (Y 1 star)
    have hQ' := wl (X 1 star)
    rw [hP] at hP'
    rw [hQ] at hQ'
    obtain ⟨f1, f2, f3, f4⟩ := exch_core_34 (s (X 0 (Y 1 star))) (s (Y 0 (Y 1 star)))
      (s (X 0 (X 1 star))) (s (Y 0 (X 1 star))) (W N₀ (Y 0 (Y 1 star))).a
      (W N₀ (Y 0 (X 1 star))).a (5 * 7 ^ N₀) (hs _) (hs _) (hs _) (hs _) hP' hQ' hsig
      (odd_five_pow_seven 5 ⟨2, by norm_num⟩ N₀)
      (by linear_combination (-1 : ℤ) * hl)
    exact ⟨hx1', f1, by rw [f2, hQ], f3, by rw [f4, hP]⟩

/-- The odd production of a pure name has halves of cofactors (1, 2), (2, 1), (2, 3),
(3, 2), (3, 4) or (4, 3). -/
theorem pure_odd_shapes {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (star : ι)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, Mat.det (W n U) = ε U)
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
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U) (h1 : s star = 1) :
    (s (X 1 star) = 1 ∧ s (Y 1 star) = 2) ∨ (s (X 1 star) = 2 ∧ s (Y 1 star) = 1) ∨
      (s (X 1 star) = 2 ∧ s (Y 1 star) = 3) ∨ (s (X 1 star) = 3 ∧ s (Y 1 star) = 2) ∨
      (s (X 1 star) = 3 ∧ s (Y 1 star) = 4) ∨ (s (X 1 star) = 4 ∧ s (Y 1 star) = 3) := by
  have h3 : ¬ (3 : ℤ) ∣ s star := by rw [h1]; norm_num
  have no3 := fun hhalf => pure_three_half N₀ s ε x X Y Λ W hs hε hx (hq N₀ le_rfl) hlam hprod
    (hlink N₀ le_rfl) h0 star 1 (by norm_num) h3 hhalf
  obtain ⟨dX, dY⟩ := pure_half_odd_demand N₀ s ε x X Y Λ W star hW hq hdet hs hε h7 hx hends
    hlam hprod hlink h1
  have pX := hs (X 1 star)
  have pY := hs (Y 1 star)
  rcases (show s (X 1 star) = 1 ∨ 2 ≤ s (X 1 star) by omega) with hX | hX
  · rcases dX hX with h | h | h
    · exact Or.inl ⟨hX, h⟩
    · exact absurd (Or.inl ⟨hX, ⟨1, by rw [h]; norm_num⟩⟩) no3
    · exact absurd (Or.inl ⟨hX, ⟨2, by rw [h]; norm_num⟩⟩) no3
  rcases (show s (Y 1 star) = 1 ∨ 2 ≤ s (Y 1 star) by omega) with hY | hY
  · rcases dY hY with h | h | h
    · exact Or.inr (Or.inl ⟨h, hY⟩)
    · exact absurd (Or.inr ⟨hY, ⟨1, by rw [h]; norm_num⟩⟩) no3
    · exact absurd (Or.inr ⟨hY, ⟨2, by rw [h]; norm_num⟩⟩) no3
  rcases odd_core_set N₀ s ε x X Y Λ W star hW hq hdet hs hε h7 hx hends hlam hprod hlink h1 hX
    hY with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

/-- At a pure name the even rows of the two odd halves are the exchange rows: the
X-child of each half is pure and the Y-child of each half carries the cofactor of the other half. -/
theorem pure_odd_exchange {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (star : ι)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, Mat.det (W n U) = ε U)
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
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U) (h1 : s star = 1) :
    s (X 0 (X 1 star)) = 1 ∧ s (Y 0 (X 1 star)) = s (Y 1 star) ∧
      s (X 0 (Y 1 star)) = 1 ∧ s (Y 0 (Y 1 star)) = s (X 1 star) := by
  have hq0 := hq N₀ le_rfl
  have hl0 := hlink N₀ le_rfl
  have hd0 := hdet N₀ le_rfl
  have hodd : Odd (s star) := by rw [h1]; exact odd_one
  rcases pure_odd_shapes N₀ s ε x X Y Λ W star hW hq hdet hs hε h7 hx hends hlam hprod hlink h0
    h1 with ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩
  · obtain ⟨e1, e2, e3, e4⟩ := twohalf_cascade N₀ s ε x X Y Λ W hs hε hx hq0 hd0 hlam hprod hl0
      h0 star 1 (by norm_num) hodd (X 1 star) (Y 1 star) (Or.inl ⟨rfl, rfl⟩) hX hY
    exact ⟨e1, by rw [e2, hY], e3, by rw [e4, hX]⟩
  · obtain ⟨e1, e2, e3, e4⟩ := twohalf_cascade N₀ s ε x X Y Λ W hs hε hx hq0 hd0 hlam hprod hl0
      h0 star 1 (by norm_num) hodd (Y 1 star) (X 1 star) (Or.inr ⟨rfl, rfl⟩) hY hX
    exact ⟨e3, by rw [e4, hY], e1, by rw [e2, hX]⟩
  · obtain ⟨-, e1, e2, e3, e4⟩ := pure_odd_exchange_23 N₀ s ε x X Y Λ W hs hε hx hq0 hlam hprod
      hl0 h0 star h1 (X 1 star) (Y 1 star) (Or.inl ⟨rfl, rfl⟩) hX hY
    exact ⟨e1, e2, e3, e4⟩
  · obtain ⟨-, e1, e2, e3, e4⟩ := pure_odd_exchange_23 N₀ s ε x X Y Λ W hs hε hx hq0 hlam hprod
      hl0 h0 star h1 (Y 1 star) (X 1 star) (Or.inr ⟨rfl, rfl⟩) hY hX
    exact ⟨e3, e4, e1, e2⟩
  · obtain ⟨-, e1, e2, e3, e4⟩ := pure_odd_exchange_34 N₀ s ε x X Y Λ W hs hε hx hq0 hlam hprod
      hl0 h0 star h1 (X 1 star) (Y 1 star) (Or.inl ⟨rfl, rfl⟩) hX hY
    exact ⟨e1, e2, e3, e4⟩
  · obtain ⟨-, e1, e2, e3, e4⟩ := pure_odd_exchange_34 N₀ s ε x X Y Λ W hs hε hx hq0 hlam hprod
      hl0 h0 star h1 (Y 1 star) (X 1 star) (Or.inr ⟨rfl, rfl⟩) hY hX
    exact ⟨e3, e4, e1, e2⟩

end ZarembaSeven

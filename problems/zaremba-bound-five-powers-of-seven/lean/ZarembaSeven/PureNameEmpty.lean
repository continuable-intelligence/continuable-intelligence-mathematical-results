import ZarembaSeven.LinkExchange

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! No pure name.

For every system with the hypotheses of odd_core_set at every level n ≥ N₀ (hW, hq, hdet, hends,
hlink), hkap, hclosed, cofactors prime to seven, connectors in 1..5, signs ± 1 and shaped words at
the level N₀, no name has cofactor 1:

* three_link_dead: a name V with 3 ∤ s V, s (X 0 V) = 1, s (Y 0 V) = 3 and s (Y 0 (Y 0 V)) = 1
  does not exist (its even production link has denominator three and joins a child of a pure
  name, of cofactor at most two, with a pure name);
* pure_odd_one_two: so the odd halves of a pure name are {1, 2} (the halves {2, 3} and {3, 4}
  fall by pure_odd_exchange, pure_second_level and three_link_dead);
* two_odd_core, pure_two_dead: the odd row of the 2-half Q is forced to s (X 1 Q) = 8,
  s (Y 1 Q) = 2, x 1 Q = 1 (hlam at (star, 1, 1), the link (Y 1 P, Y 1 Q) of denominator two, the
  odd window, and the odd halves of the pure half P);
* eight_core, eight_two_dead: such a row is impossible (hlam at (Q, 1, 0), the link of value
  -1/8 between the Y-children, read 2-adically, and the even windows);
* pure_name_empty: hence no name of cofactor 1.

Decide sites: none. -/

/-- Eight divides n when it divides an odd multiple of n. -/
theorem dvd_eight_of_odd_mul {k n : ℤ} (hk : Odd k) (h : (8 : ℤ) ∣ k * n) : (8 : ℤ) ∣ n := by
  obtain ⟨r, rfl⟩ := hk
  have hc : IsCoprime (2 : ℤ) (2 * r + 1) := ⟨-r, 1, by ring⟩
  have hc8 : IsCoprime ((2 : ℤ) ^ 3) (2 * r + 1) := IsCoprime.pow_left hc
  have e : ((2 : ℤ) ^ 3) = 8 := by norm_num
  rw [e] at hc8
  have h' : (8 : ℤ) ∣ n * (2 * r + 1) := by rwa [mul_comm] at h
  exact hc8.dvd_of_dvd_mul_right h'

/-- A name V with three prime to s V, a pure X-child, a Y-child of cofactor three and a pure
grandchild Y 0 (Y 0 V) does not exist. -/
theorem three_link_dead {ι : Type*} (N₀ : ℕ) (s : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (hs : ∀ U, 0 < s U)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hq : ∀ U, (W N₀ U).q = s U * 7 ^ N₀)
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hlink : ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W N₀ A).a - s A * (W N₀ B).a) = c₂ * s A * s B * 7 ^ N₀)
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U) (V : ι) (h3 : ¬ (3 : ℤ) ∣ s V)
    (hX : s (X 0 V) = 1) (hY : s (Y 0 V) = 3) (hYY : s (Y 0 (Y 0 V)) = 1) : False := by
  have hwin := prod_window N₀ s x X Y Λ W hs hq hprod hlink h0
  have small : s (Y 0 (X 0 V)) ≤ 2 := by
    have h := window_prod_lt _ _ _ _ (hx 0 (X 0 V)).1 (hs _) (hs _) (hwin 0 (by norm_num) (X 0 V))
    rw [hX, pow_zero, one_mul] at h
    have := hs (X 0 (X 0 V))
    nlinarith
  have hl := hlink _ _ _ _ (hprod 0 (by norm_num) 0 (by norm_num) V)
  rw [hX, hY, hYY] at hl
  have hd : (3 : ℤ) ∣ (7 ^ 0 * s V - x 0 V * 1 * 3) * s (Y 0 (X 0 V)) * 1 * 7 ^ N₀ :=
    ⟨1 * (W N₀ (Y 0 (X 0 V))).a - s (Y 0 (X 0 V)) * (W N₀ (Y 0 (Y 0 V))).a,
      by linear_combination (-1 : ℤ) * hl⟩
  rcases Int.prime_three.dvd_or_dvd hd with h | h
  · rcases Int.prime_three.dvd_or_dvd h with h | h
    · rcases Int.prime_three.dvd_or_dvd h with h | h
      · apply h3
        have := dvd_add h (Dvd.intro (x 0 V) (by ring) : (3 : ℤ) ∣ x 0 V * 1 * 3)
        simpa using this
      · have := Int.le_of_dvd (hs _) h
        omega
    · norm_num at h
  · exact three_not_dvd_pow_seven N₀ h

/-- (Halves of a pure name) The odd halves of a pure name have cofactors {1, 2}. -/
theorem pure_odd_one_two {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat)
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
    (hkap : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X γ B) * ε (X γ A) * s (Y γ A) - s A * s (X γ A) * ε (X γ B) * s (Y γ B)) = 0)
    (hclosed : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ → (X γ A, X γ B, n, m) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U) (star : ι) (h1 : s star = 1) :
    (s (X 1 star) = 1 ∧ s (Y 1 star) = 2) ∨ (s (X 1 star) = 2 ∧ s (Y 1 star) = 1) := by
  obtain ⟨e1, e2, e3, e4⟩ := pure_odd_exchange N₀ s ε x X Y Λ W star hW hq hdet hs hε h7 hx hends
    hlam hprod hlink h0 h1
  obtain ⟨-, f2, -, f4⟩ := pure_second_level N₀ s ε x X Y Λ W star hW hq hdet hs hε h7 hx hends
    hlam hprod hkap hclosed hlink h0 h1
  have dead := fun V => three_link_dead N₀ s x X Y Λ W hs hx (hq N₀ le_rfl) hprod
    (hlink N₀ le_rfl) h0 V
  rcases pure_odd_shapes N₀ s ε x X Y Λ W star hW hq hdet hs hε h7 hx hends hlam hprod hlink h0
    h1 with h | h | ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact (dead (X 1 star) (by rw [hX]; norm_num) e1 (by rw [e2, hY]) f2).elim
  · exact (dead (Y 1 star) (by rw [hY]; norm_num) e3 (by rw [e4, hX]) f4).elim
  · exact (dead (Y 1 star) (by rw [hY]; norm_num) e3 (by rw [e4, hX]) f4).elim
  · exact (dead (X 1 star) (by rw [hX]; norm_num) e1 (by rw [e2, hY]) f2).elim

/-- Arithmetic core of the odd row of the 2-half: with the pure half's odd row (xP, yP) in
{(1, 2), (2, 1)}, hlam 2 xP yQ = xQ yP, the odd link of denominator two and the odd window of
the 2-half, its odd row is (8, 2) with connector 1. -/
theorem two_odd_core (xP yP xQ yQ aP aQ c R ξ : ℤ) (hxQ : 0 < xQ) (hyQ : 0 < yQ)
    (hPP : (xP = 1 ∧ yP = 2) ∨ (xP = 2 ∧ yP = 1)) (hl : 2 * xP * yQ = xQ * yP) (hc : Odd c)
    (hR : Odd R) (hcopP : IsCoprime aP yP) (hcopQ : IsCoprime aQ yQ)
    (hlink : 2 * (yQ * aP - yP * aQ) = c * yP * yQ * R) (hξ : 1 ≤ ξ ∧ ξ ≤ 5)
    (hwin : 5 * |7 * 2 - ξ * xQ * yQ| < 3 * (xQ * yQ)) : xQ = 8 ∧ yQ = 2 ∧ ξ = 1 := by
  rcases hPP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exfalso
    have hxy : xQ = yQ := by linarith
    subst hxy
    have hd : xQ ∣ 2 * aQ := ⟨aP - c * R, by linarith⟩
    have hd2 : xQ ∣ 2 := hcopQ.symm.dvd_of_dvd_mul_right hd
    have hle := Int.le_of_dvd two_pos hd2
    rcases (show xQ = 1 ∨ xQ = 2 by omega) with rfl | rfl
    · have := le_abs_self (7 * 2 - ξ * 1 * 1)
      linarith
    · have hoP := odd_of_isCoprime_two hcopP
      have hoQ := odd_of_isCoprime_two hcopQ
      have h4 : 4 * (aP - aQ) = 4 * (c * R) := by linear_combination hlink
      have hd' : aP - aQ = c * R := mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) h4
      have hev : Even (aP - aQ) := hoP.sub_odd hoQ
      rw [hd'] at hev
      exact (Int.not_even_iff_odd.mpr (hc.mul hR)) hev
  · have hxQ4 : xQ = 4 * yQ := by linarith
    subst hxQ4
    have h2 : (2 : ℤ) ∣ (c * R) * yQ := ⟨yQ * aP - aQ, by linarith⟩
    have h2y := Int.le_of_dvd hyQ (dvd_two_of_odd_mul (hc.mul hR) h2)
    have hw := window_prod_lt _ _ _ _ hξ.1 hxQ hyQ hwin
    have hy2 : yQ = 2 := by nlinarith
    subst hy2
    have := neg_abs_le (7 * 2 - ξ * (4 * 2) * 2)
    refine ⟨by norm_num, rfl, by linarith⟩

/-- Arithmetic core of the 8-row: the even rows (x8, y8) of a name of cofactor 8 and (x2, y2)
of a name of cofactor 2, joined by hlam x8 y2 = 4 x2 y8 and by a link of value -1/8 between the
Y-children, are impossible. -/
theorem eight_core (x8 y8 x2 y2 aA aB R : ℤ) (hx8 : 0 < x8) (hy8 : 0 < y8) (hx2 : 0 < x2)
    (hy2 : 0 < y2) (h8 : 2 * (x8 * y8) < 5 * 8) (h2 : 2 * (x2 * y2) < 5 * 2)
    (hl : x8 * y2 = 4 * x2 * y8) (hR : Odd R)
    (hlink : 16 * (y2 * aA - y8 * aB) = -2 * y8 * y2 * R) : False := by
  have hy24 : y2 ≤ 4 := by nlinarith
  have hm8 : x8 * y8 ≤ 19 := by linarith
  have hy84 : y8 ≤ 4 := by
    have e1 : x8 * y8 * y2 = 4 * x2 * (y8 * y8) := by linear_combination y8 * hl
    have e2 : x8 * y8 * y2 ≤ 19 * 4 := mul_le_mul hm8 hy24 hy2.le (by norm_num)
    have e3 : y8 * y8 ≤ x2 * (y8 * y8) := le_mul_of_one_le_left (by positivity) (by omega)
    nlinarith
  have hl8 : 8 * (y2 * aA - y8 * aB) = -(y8 * y2 * R) := by
    have h : (2 : ℤ) * (8 * (y2 * aA - y8 * aB)) = 2 * (-(y8 * y2 * R)) := by
      linear_combination hlink
    exact mul_left_cancel₀ (by norm_num) h
  rcases Int.even_or_odd y8 with ⟨α, hα⟩ | hy8o
  · rcases Int.even_or_odd y2 with ⟨β, hβ⟩ | hy2o
    · have hα' : y8 = 2 * α := by omega
      have hβ' : y2 = 2 * β := by omega
      subst hα'
      subst hβ'
      have h4 : (4 : ℤ) ∣ R * (α * β) := ⟨-(β * aA - α * aB), by linarith⟩
      have h4' : (4 : ℤ) ∣ α * β := dvd_four_of_odd_mul hR h4
      have hα1 : 0 < α := by omega
      have hβ1 : 0 < β := by omega
      have hab : α * β = 4 := le_antisymm (by nlinarith) (Int.le_of_dvd (by positivity) h4')
      have hα2 : α = 2 := by nlinarith
      have hβ2 : β = 2 := by nlinarith
      subst hα2
      subst hβ2
      have hev : Even R := ⟨-(aA - aB), by linarith⟩
      exact (Int.not_even_iff_odd.mpr hR) hev
    · have h8d : (8 : ℤ) ∣ (y2 * R) * y8 := ⟨-(y2 * aA - y8 * aB), by linarith⟩
      have := Int.le_of_dvd hy8 (dvd_eight_of_odd_mul (hy2o.mul hR) h8d)
      omega
  · have h8d : (8 : ℤ) ∣ (y8 * R) * y2 := ⟨-(y2 * aA - y8 * aB), by linarith⟩
    have := Int.le_of_dvd hy2 (dvd_eight_of_odd_mul (hy8o.mul hR) h8d)
    omega

/-- A name of cofactor two whose odd row is (8, 2) with connector 1 does not exist. -/
theorem eight_two_dead {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U) (Q : ι) (hQ : s Q = 2)
    (h8 : s (X 1 Q) = 8) (h2 : s (Y 1 Q) = 2) (hξ : x 1 Q = 1) : False := by
  have hwin := prod_window N₀ s x X Y Λ W hs hq hprod hlink h0
  have wl : ∀ V, 2 * (s (X 0 V) * s (Y 0 V)) < 5 * s V := by
    intro V
    have h := window_prod_lt _ _ _ _ (hx 0 V).1 (hs _) (hs _) (hwin 0 (by norm_num) V)
    rw [pow_zero, one_mul] at h
    exact h
  have hl := hlink _ _ _ _ (hprod 1 (by norm_num) 0 (by norm_num) Q)
  rw [hQ, h8, h2, hξ] at hl
  have hlm := hlam 1 (by norm_num) 0 (by norm_num) Q
  rw [h8, h2] at hlm
  have hsig := eq_of_signed (2 * s (X 0 (X 1 Q)) * s (Y 0 (Y 1 Q)))
    (8 * s (X 0 (Y 1 Q)) * s (Y 0 (X 1 Q))) (ε (Y 0 (X 1 Q))) (ε (Y 0 (Y 1 Q)))
    (mul_pos (mul_pos two_pos (hs _)) (hs _)) (mul_pos (mul_pos (by norm_num) (hs _)) (hs _))
    (hε _) (hε _) (by linear_combination hlm)
  have w8 := wl (X 1 Q)
  have w2 := wl (Y 1 Q)
  rw [h8] at w8
  rw [h2] at w2
  exact eight_core (s (X 0 (X 1 Q))) (s (Y 0 (X 1 Q))) (s (X 0 (Y 1 Q))) (s (Y 0 (Y 1 Q)))
    (W N₀ (Y 0 (X 1 Q))).a (W N₀ (Y 0 (Y 1 Q))).a (7 ^ N₀) (hs _) (hs _) (hs _) (hs _) w8 w2
    (by linarith) (Odd.pow ⟨3, by norm_num⟩) (by linear_combination hl)

/-- The pure and the 2-half of the odd production of a pure name cannot coexist: the odd row of
the 2-half is forced to (8, 2), which eight_two_dead refutes. -/
theorem pure_two_dead {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat)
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
    (hkap : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X γ B) * ε (X γ A) * s (Y γ A) - s A * s (X γ A) * ε (X γ B) * s (Y γ B)) = 0)
    (hclosed : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ → (X γ A, X γ B, n, m) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U) (star : ι) (h1 : s star = 1) (P Q : ι)
    (hPQ : (P = X 1 star ∧ Q = Y 1 star) ∨ (P = Y 1 star ∧ Q = X 1 star)) (hP : s P = 1)
    (hQ : s Q = 2) : False := by
  have hq0 := hq N₀ le_rfl
  have hl0 := hlink N₀ le_rfl
  have hd0 := hdet N₀ le_rfl
  have hwin := prod_window N₀ s x X Y Λ W hs hq0 hprod hl0 h0
  have cop : ∀ V, IsCoprime (W N₀ V).a (s V) := fun V =>
    isCoprime_a_cofactor (W N₀ V) (s V) N₀ (by rw [hd0]; exact hε V) (hq0 V)
  have hR : Odd ((7 : ℤ) ^ N₀) := Odd.pow ⟨3, by norm_num⟩
  have hPP := pure_odd_one_two N₀ s ε x X Y Λ W hW hq hdet hs hε h7 hx hends hlam hprod hkap
    hclosed hlink h0 P hP
  have hc : Odd (7 ^ 1 * 1 - x 1 star * 1 * 2) := ⟨3 - x 1 star, by ring⟩
  have hl := hl0 _ _ _ _ (hprod 1 (by norm_num) 1 (by norm_num) star)
  have hlm := hlam 1 (by norm_num) 1 (by norm_num) star
  have wQ := hwin 1 (by norm_num) Q
  rw [hQ, pow_one] at wQ
  have dead := eight_two_dead N₀ s ε x X Y Λ W hs hε hx hq0 hlam hprod hl0 h0 Q hQ
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hP, hQ, h1] at hl
    rw [hP, hQ] at hlm
    have hsig := eq_of_signed (2 * s (X 1 (X 1 star)) * s (Y 1 (Y 1 star)))
      (s (X 1 (Y 1 star)) * s (Y 1 (X 1 star))) (ε (Y 1 (X 1 star))) (ε (Y 1 (Y 1 star)))
      (mul_pos (mul_pos two_pos (hs _)) (hs _)) (mul_pos (hs _) (hs _)) (hε _) (hε _)
      (by linear_combination hlm)
    obtain ⟨f1, f2, f3⟩ := two_odd_core (s (X 1 (X 1 star))) (s (Y 1 (X 1 star)))
      (s (X 1 (Y 1 star))) (s (Y 1 (Y 1 star))) (W N₀ (Y 1 (X 1 star))).a
      (W N₀ (Y 1 (Y 1 star))).a (7 ^ 1 * 1 - x 1 star * 1 * 2) (7 ^ N₀) (x 1 (Y 1 star))
      (hs _) (hs _) hPP (by linarith) hc hR (cop _) (cop _) (by linear_combination hl)
      (hx 1 _) wQ
    exact dead f1 f2 f3
  · rw [hP, hQ, h1] at hl
    rw [hP, hQ] at hlm
    have hsig := eq_of_signed (2 * s (X 1 (Y 1 star)) * s (Y 1 (X 1 star)))
      (s (X 1 (X 1 star)) * s (Y 1 (Y 1 star))) (ε (Y 1 (Y 1 star))) (ε (Y 1 (X 1 star)))
      (mul_pos (mul_pos two_pos (hs _)) (hs _)) (mul_pos (hs _) (hs _)) (hε _) (hε _)
      (by linear_combination (-1 : ℤ) * hlm)
    obtain ⟨f1, f2, f3⟩ := two_odd_core (s (X 1 (Y 1 star))) (s (Y 1 (Y 1 star)))
      (s (X 1 (X 1 star))) (s (Y 1 (X 1 star))) (W N₀ (Y 1 (Y 1 star))).a
      (W N₀ (Y 1 (X 1 star))).a (-(7 ^ 1 * 1 - x 1 star * 2 * 1)) (7 ^ N₀) (x 1 (X 1 star))
      (hs _) (hs _) hPP (by linarith) (by simpa using hc.neg) hR (cop _) (cop _)
      (by linear_combination (-1 : ℤ) * hl) (hx 1 _) wQ
    exact dead f1 f2 f3

/-- In every system with the hypotheses of odd_core_set at every level n ≥ N₀,
hkap, hclosed and shaped words at the level N₀, no name has cofactor 1. -/
theorem pure_name_empty {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat)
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
    (hkap : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X γ B) * ε (X γ A) * s (Y γ A) - s A * s (X γ A) * ε (X γ B) * s (Y γ B)) = 0)
    (hclosed : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ → (X γ A, X γ B, n, m) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U) (star : ι) (h1 : s star = 1) : False := by
  rcases pure_odd_one_two N₀ s ε x X Y Λ W hW hq hdet hs hε h7 hx hends hlam hprod hkap hclosed
    hlink h0 star h1 with ⟨hX, hY⟩ | ⟨hX, hY⟩
  · exact pure_two_dead N₀ s ε x X Y Λ W hW hq hdet hs hε h7 hx hends hlam hprod hkap hclosed
      hlink h0 star h1 (X 1 star) (Y 1 star) (Or.inl ⟨rfl, rfl⟩) hX hY
  · exact pure_two_dead N₀ s ε x X Y Λ W hW hq hdet hs hε h7 hx hends hlam hprod hkap hclosed
      hlink h0 star h1 (Y 1 star) (X 1 star) (Or.inr ⟨rfl, rfl⟩) hY hX

end ZarembaSeven

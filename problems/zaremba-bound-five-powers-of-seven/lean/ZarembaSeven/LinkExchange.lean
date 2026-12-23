import ZarembaSeven.PureExchange
import ZarembaSeven.CarriedBitsFrom

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The link exchange law: the next level of a pure name.

A link (A, B, c₂, c₁) of Λ between names of cofactors {1, 2}, {2, 3} or {3, 4} with c₁ = s A s B
and the numerator class of the pure name's production (odd, prime to three, odd) forces the even
rows of A and B through hclosed (the X-children are linked by the same value), hkap and the
shaped windows: the X-child of each name carries the cofactor of the other, the Y-children are
pure. The exchange cores of PureExchange.lean are reused with the roles of X and Y exchanged.
pure_second_level applies this to the Y-children of the two halves of a pure name.

Decide sites: none. -/

/-- (Link exchange, {3, 4}) A link of denominator twelve and odd numerator between names of
cofactors 3 (P) and 4 (Q) forces s (X 0 P) = 4, s (Y 0 P) = 1, s (X 0 Q) = 3, s (Y 0 Q) = 1. -/
theorem link_exchange_34 {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (hs : ∀ U, 0 < s U)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1) (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hq : ∀ U, (W N₀ U).q = s U * 7 ^ N₀)
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hkap : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X γ B) * ε (X γ A) * s (Y γ A) - s A * s (X γ A) * ε (X γ B) * s (Y γ B)) = 0)
    (hclosed : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ → (X γ A, X γ B, n, m) ∈ Λ)
    (hlink : ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W N₀ A).a - s A * (W N₀ B).a) = c₂ * s A * s B * 7 ^ N₀)
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U)
    (A B : ι) (c₂ c₁ : ℤ) (hAB : (A, B, c₂, c₁) ∈ Λ) (hc₁ : c₁ = 12) (hc : Odd c₂) (P Q : ι)
    (hPQ : (P = A ∧ Q = B) ∨ (P = B ∧ Q = A)) (hP : s P = 3) (hQ : s Q = 4) :
    s (X 0 P) = s Q ∧ s (Y 0 P) = 1 ∧ s (X 0 Q) = s P ∧ s (Y 0 Q) = 1 := by
  have hwin := prod_window N₀ s x X Y Λ W hs hq hprod hlink h0
  have wl : ∀ V, 2 * (s (X 0 V) * s (Y 0 V)) < 5 * s V := by
    intro V
    have h := window_prod_lt _ _ _ _ (hx 0 V).1 (hs _) (hs _) (hwin 0 (by norm_num) V)
    rw [pow_zero, one_mul] at h
    exact h
  subst hc₁
  have hk0 := (mul_eq_zero.mp (hkap 0 (by norm_num) A B c₂ 12 hAB)).resolve_left (by norm_num)
  have hsig := eq_of_signed (s B * s (X 0 B) * s (Y 0 A)) (s A * s (X 0 A) * s (Y 0 B))
    (ε (X 0 A)) (ε (X 0 B)) (mul_pos (mul_pos (hs _) (hs _)) (hs _))
    (mul_pos (mul_pos (hs _) (hs _)) (hs _)) (hε _) (hε _) (by linear_combination hk0)
  have hl := hlink _ _ _ _ (hclosed 0 (by norm_num) A B c₂ 12 hAB)
  have wA := wl A
  have wB := wl B
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hP] at wA hsig
    rw [hQ] at wB hsig
    obtain ⟨f1, f2, f3, f4⟩ := exch_core_34 (s (Y 0 P)) (s (X 0 P)) (s (Y 0 Q)) (s (X 0 Q))
      (W N₀ (X 0 P)).a (W N₀ (X 0 Q)).a (c₂ * 7 ^ N₀) (hs _) (hs _) (hs _) (hs _)
      (by linarith) (by linarith) (by linarith) (odd_five_pow_seven c₂ hc N₀)
      (by linear_combination hl)
    exact ⟨by rw [f2, hQ], f1, by rw [f4, hP], f3⟩
  · rw [hP] at wB hsig
    rw [hQ] at wA hsig
    obtain ⟨f1, f2, f3, f4⟩ := exch_core_34 (s (Y 0 P)) (s (X 0 P)) (s (Y 0 Q)) (s (X 0 Q))
      (W N₀ (X 0 P)).a (W N₀ (X 0 Q)).a (-c₂ * 7 ^ N₀) (hs _) (hs _) (hs _) (hs _)
      (by linarith) (by linarith) (by linarith) (odd_five_pow_seven (-c₂) hc.neg N₀)
      (by linear_combination (-1 : ℤ) * hl)
    exact ⟨by rw [f2, hQ], f1, by rw [f4, hP], f3⟩

/-- (Link exchange, {2, 3}) A link of denominator six and numerator prime to three between names
of cofactors 2 (P) and 3 (Q) forces s (X 0 P) = 3, s (Y 0 P) = 1, s (X 0 Q) = 2, s (Y 0 Q) = 1. -/
theorem link_exchange_23 {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (hs : ∀ U, 0 < s U)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1) (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hq : ∀ U, (W N₀ U).q = s U * 7 ^ N₀)
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hkap : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X γ B) * ε (X γ A) * s (Y γ A) - s A * s (X γ A) * ε (X γ B) * s (Y γ B)) = 0)
    (hclosed : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ → (X γ A, X γ B, n, m) ∈ Λ)
    (hlink : ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W N₀ A).a - s A * (W N₀ B).a) = c₂ * s A * s B * 7 ^ N₀)
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U)
    (A B : ι) (c₂ c₁ : ℤ) (hAB : (A, B, c₂, c₁) ∈ Λ) (hc₁ : c₁ = 6) (hc : ¬ (3 : ℤ) ∣ c₂)
    (P Q : ι) (hPQ : (P = A ∧ Q = B) ∨ (P = B ∧ Q = A)) (hP : s P = 2) (hQ : s Q = 3) :
    s (X 0 P) = s Q ∧ s (Y 0 P) = 1 ∧ s (X 0 Q) = s P ∧ s (Y 0 Q) = 1 := by
  have hwin := prod_window N₀ s x X Y Λ W hs hq hprod hlink h0
  have wl : ∀ V, 2 * (s (X 0 V) * s (Y 0 V)) < 5 * s V := by
    intro V
    have h := window_prod_lt _ _ _ _ (hx 0 V).1 (hs _) (hs _) (hwin 0 (by norm_num) V)
    rw [pow_zero, one_mul] at h
    exact h
  subst hc₁
  have hk0 := (mul_eq_zero.mp (hkap 0 (by norm_num) A B c₂ 6 hAB)).resolve_left (by norm_num)
  have hsig := eq_of_signed (s B * s (X 0 B) * s (Y 0 A)) (s A * s (X 0 A) * s (Y 0 B))
    (ε (X 0 A)) (ε (X 0 B)) (mul_pos (mul_pos (hs _) (hs _)) (hs _))
    (mul_pos (mul_pos (hs _) (hs _)) (hs _)) (hε _) (hε _) (by linear_combination hk0)
  have hl := hlink _ _ _ _ (hclosed 0 (by norm_num) A B c₂ 6 hAB)
  have wA := wl A
  have wB := wl B
  have hk : ∀ e : ℤ, (e = c₂ ∨ e = -c₂) → ¬ (3 : ℤ) ∣ e * 7 ^ N₀ := by
    intro e he h
    rcases Int.prime_three.dvd_or_dvd h with h | h
    · rcases he with rfl | rfl
      · exact hc h
      · exact hc (dvd_neg.mp h)
    · exact three_not_dvd_pow_seven N₀ h
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hP] at wA hsig
    rw [hQ] at wB hsig
    obtain ⟨f1, f2, f3, f4⟩ := exch_core_23 (s (Y 0 P)) (s (X 0 P)) (s (Y 0 Q)) (s (X 0 Q))
      (W N₀ (X 0 P)).a (W N₀ (X 0 Q)).a (c₂ * 7 ^ N₀) (hs _) (hs _) (hs _) (hs _)
      (by linarith) (by linarith) (by linarith) (hk _ (Or.inl rfl))
      (by linear_combination hl)
    exact ⟨by rw [f2, hQ], f1, by rw [f4, hP], f3⟩
  · rw [hP] at wB hsig
    rw [hQ] at wA hsig
    obtain ⟨f1, f2, f3, f4⟩ := exch_core_23 (s (Y 0 P)) (s (X 0 P)) (s (Y 0 Q)) (s (X 0 Q))
      (W N₀ (X 0 P)).a (W N₀ (X 0 Q)).a (-c₂ * 7 ^ N₀) (hs _) (hs _) (hs _) (hs _)
      (by linarith) (by linarith) (by linarith) (hk _ (Or.inr rfl))
      (by linear_combination (-1 : ℤ) * hl)
    exact ⟨by rw [f2, hQ], f1, by rw [f4, hP], f3⟩

/-- (Link exchange, {1, 2}) A link of denominator two and odd numerator between names of
cofactors 1 (P) and 2 (Q) forces s (X 0 P) = 2, s (Y 0 P) = 1, s (X 0 Q) = 1, s (Y 0 Q) = 1. -/
theorem link_exchange_12 {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (hs : ∀ U, 0 < s U)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1) (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hq : ∀ U, (W N₀ U).q = s U * 7 ^ N₀) (hdet : ∀ U, det (W N₀ U) = ε U)
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hkap : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X γ B) * ε (X γ A) * s (Y γ A) - s A * s (X γ A) * ε (X γ B) * s (Y γ B)) = 0)
    (hclosed : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ → (X γ A, X γ B, n, m) ∈ Λ)
    (hlink : ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W N₀ A).a - s A * (W N₀ B).a) = c₂ * s A * s B * 7 ^ N₀)
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U)
    (A B : ι) (c₂ c₁ : ℤ) (hAB : (A, B, c₂, c₁) ∈ Λ) (hc₁ : c₁ = 2) (hc : Odd c₂) (P Q : ι)
    (hPQ : (P = A ∧ Q = B) ∨ (P = B ∧ Q = A)) (hP : s P = 1) (hQ : s Q = 2) :
    s (X 0 P) = s Q ∧ s (Y 0 P) = 1 ∧ s (X 0 Q) = s P ∧ s (Y 0 Q) = 1 := by
  have hwin := prod_window N₀ s x X Y Λ W hs hq hprod hlink h0
  have wl : ∀ V, 2 * (s (X 0 V) * s (Y 0 V)) < 5 * s V := by
    intro V
    have h := window_prod_lt _ _ _ _ (hx 0 V).1 (hs _) (hs _) (hwin 0 (by norm_num) V)
    rw [pow_zero, one_mul] at h
    exact h
  subst hc₁
  have hk0 := (mul_eq_zero.mp (hkap 0 (by norm_num) A B c₂ 2 hAB)).resolve_left (by norm_num)
  have hsig := eq_of_signed (s B * s (X 0 B) * s (Y 0 A)) (s A * s (X 0 A) * s (Y 0 B))
    (ε (X 0 A)) (ε (X 0 B)) (mul_pos (mul_pos (hs _) (hs _)) (hs _))
    (mul_pos (mul_pos (hs _) (hs _)) (hs _)) (hε _) (hε _) (by linear_combination hk0)
  have hl := hlink _ _ _ _ (hclosed 0 (by norm_num) A B c₂ 2 hAB)
  have wA := wl A
  have wB := wl B
  have cop : ∀ V, IsCoprime (W N₀ V).a (s V) := fun V =>
    isCoprime_a_cofactor (W N₀ V) (s V) N₀ (by rw [hdet]; exact hε V) (hq V)
  have hR : Odd ((7 : ℤ) ^ N₀) := Odd.pow ⟨3, by norm_num⟩
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hP] at wA hsig
    rw [hQ] at wB hsig
    obtain ⟨f1, f2, f3, f4⟩ := two_core (s (Y 0 P)) (s (X 0 P)) (s (Y 0 Q)) (s (X 0 Q))
      (W N₀ (X 0 P)).a (W N₀ (X 0 Q)).a c₂ (7 ^ N₀) (hs _) (hs _) (hs _) (hs _)
      (by linarith) (by linarith) (by linarith) hc hR (cop _) (cop _)
      (by linear_combination hl)
    exact ⟨by rw [f2, hQ], f1, by rw [f4, hP], f3⟩
  · rw [hP] at wB hsig
    rw [hQ] at wA hsig
    obtain ⟨f1, f2, f3, f4⟩ := two_core (s (Y 0 P)) (s (X 0 P)) (s (Y 0 Q)) (s (X 0 Q))
      (W N₀ (X 0 P)).a (W N₀ (X 0 Q)).a (-c₂) (7 ^ N₀) (hs _) (hs _) (hs _) (hs _)
      (by linarith) (by linarith) (by linarith) hc.neg hR (cop _) (cop _)
      (by linear_combination (-1 : ℤ) * hl)
    exact ⟨by rw [f2, hQ], f1, by rw [f4, hP], f3⟩

/-- At a pure name the Y-children A = Y 0 (X 1 star), B = Y 0 (Y 1 star) of the
two halves, linked by the production link of star, have the exchange rows on the X side: the
X-child of A carries the cofactor of X 1 star, the X-child of B that of Y 1 star, and their
Y-children are pure. -/
theorem pure_second_level {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
    (hkap : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X γ B) * ε (X γ A) * s (Y γ A) - s A * s (X γ A) * ε (X γ B) * s (Y γ B)) = 0)
    (hclosed : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ → (X γ A, X γ B, n, m) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U) (h1 : s star = 1) :
    s (X 0 (Y 0 (X 1 star))) = s (X 1 star) ∧ s (Y 0 (Y 0 (X 1 star))) = 1 ∧
      s (X 0 (Y 0 (Y 1 star))) = s (Y 1 star) ∧ s (Y 0 (Y 0 (Y 1 star))) = 1 := by
  have hq0 := hq N₀ le_rfl
  have hl0 := hlink N₀ le_rfl
  have hd0 := hdet N₀ le_rfl
  obtain ⟨-, e2, -, e4⟩ := pure_odd_exchange N₀ s ε x X Y Λ W star hW hq hdet hs hε h7 hx hends
    hlam hprod hlink h0 h1
  have hm := hprod 1 (by norm_num) 0 (by norm_num) star
  rw [h1] at hm
  rcases pure_odd_shapes N₀ s ε x X Y Λ W star hW hq hdet hs hε h7 hx hends hlam hprod hlink h0
    h1 with ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩
  · rw [hX, hY] at hm
    obtain ⟨f1, f2, f3, f4⟩ := link_exchange_12 N₀ s ε x X Y Λ W hs hε hx hq0 hd0 hprod
      hkap hclosed hl0 h0 _ _ _ _ hm (by norm_num)
      (⟨3 - x 1 star, by ring⟩)
      (Y 0 (Y 1 star)) (Y 0 (X 1 star)) (Or.inr ⟨rfl, rfl⟩)
      (by omega) (by omega)
    omega
  · rw [hX, hY] at hm
    obtain ⟨f1, f2, f3, f4⟩ := link_exchange_12 N₀ s ε x X Y Λ W hs hε hx hq0 hd0 hprod
      hkap hclosed hl0 h0 _ _ _ _ hm (by norm_num)
      (⟨3 - x 1 star, by ring⟩)
      (Y 0 (X 1 star)) (Y 0 (Y 1 star)) (Or.inl ⟨rfl, rfl⟩)
      (by omega) (by omega)
    omega
  · rw [hX, hY] at hm
    obtain ⟨f1, f2, f3, f4⟩ := link_exchange_23 N₀ s ε x X Y Λ W hs hε hx hq0 hprod
      hkap hclosed hl0 h0 _ _ _ _ hm (by norm_num)
      (fun ⟨t, ht⟩ => by rw [pow_one] at ht; omega)
      (Y 0 (Y 1 star)) (Y 0 (X 1 star)) (Or.inr ⟨rfl, rfl⟩)
      (by omega) (by omega)
    omega
  · rw [hX, hY] at hm
    obtain ⟨f1, f2, f3, f4⟩ := link_exchange_23 N₀ s ε x X Y Λ W hs hε hx hq0 hprod
      hkap hclosed hl0 h0 _ _ _ _ hm (by norm_num)
      (fun ⟨t, ht⟩ => by rw [pow_one] at ht; omega)
      (Y 0 (X 1 star)) (Y 0 (Y 1 star)) (Or.inl ⟨rfl, rfl⟩)
      (by omega) (by omega)
    omega
  · rw [hX, hY] at hm
    obtain ⟨f1, f2, f3, f4⟩ := link_exchange_34 N₀ s ε x X Y Λ W hs hε hx hq0 hprod
      hkap hclosed hl0 h0 _ _ _ _ hm (by norm_num)
      (⟨3 - 6 * x 1 star, by ring⟩)
      (Y 0 (Y 1 star)) (Y 0 (X 1 star)) (Or.inr ⟨rfl, rfl⟩)
      (by omega) (by omega)
    omega
  · rw [hX, hY] at hm
    obtain ⟨f1, f2, f3, f4⟩ := link_exchange_34 N₀ s ε x X Y Λ W hs hε hx hq0 hprod
      hkap hclosed hl0 h0 _ _ _ _ hm (by norm_num)
      (⟨3 - 6 * x 1 star, by ring⟩)
      (Y 0 (X 1 star)) (Y 0 (Y 1 star)) (Or.inl ⟨rfl, rfl⟩)
      (by omega) (by omega)
    omega

end ZarembaSeven

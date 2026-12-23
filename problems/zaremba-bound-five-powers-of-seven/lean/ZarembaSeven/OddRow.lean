import ZarembaSeven.OddCoreSet

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The odd rows of the odd production of a pure name.

* `odd_row_data`: the odd production `U = F(X 1 U, x, Y 1 U)` at the base level: the odd height
  window `13 s_X s_Y ≤ 294 s_U ≤ 239 s_X s_Y` (`fold_height_lower`, `fold_height_upper` with
  `g = 7`) and the gcd-closed triple `(s_U, s_(X 1 U), s_(Y 1 U))`.
* `OddRow`: the data of a `Row` with the odd height window (`294 = 42 · 7` in place of `42`).
* `odd_demand`: in the odd production `* = F(P, x, Q)` of a pure name the odd productions of `P`
  and `Q` form an `OddRow` with `m = s_P s_Q`: the demand link `(Y 1 P, Y 1 Q)` of `hprod` at
  `(β, γ) = (1, 1)` and the `λ` of `hlam` at `(1, 1)`.
* `odd_row_square_law`: an `OddRow (p q) p q f₁ L₁ f₂ L₂` has `L₁ L₂ = t p q`,
  `t f₁ f₂ = k ^ 2`, `L₁ f₂ = k q`, `L₂ f₁ = k p` with `2 ≤ k ≤ 22`: the product of the two windows
  gives `294 ^ 2 ≤ 239 ^ 2 k ^ 2` and `169 k ^ 2 ≤ 294 ^ 2`; in particular no odd row is the
  swap row.
* `odd_demand_square`: the two together at the odd production of a pure name.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). -/

/-- The odd production of a name at the base level: the odd height window and the gcd-closed
cofactor triple `(s_U, s_(X 1 U), s_(Y 1 U))`. -/
theorem odd_row_data {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q) (U : ι) :
    13 * (s (X 1 U) * s (Y 1 U)) ≤ 294 * s U ∧ 294 * s U ≤ 239 * (s (X 1 U) * s (Y 1 U)) ∧
      GcdClosed (s U) (s (X 1 U)) (s (Y 1 U)) := by
  have hUq := hq (2 * N₀ + 1) (by omega) U
  rw [hW N₀ le_rfl 1 (by norm_num) U, pow_seven_bits, pow_one] at hUq
  have hR : (0 : ℤ) < 7 ^ N₀ := by positivity
  have hX := hq N₀ le_rfl (X 1 U)
  have hY := hq N₀ le_rfl (Y 1 U)
  have lo := fold_height_lower _ _ (x 1 U) (7 ^ N₀) 7 (s U) (s (X 1 U)) (s (Y 1 U)) hR (hs _)
    (hs _) hX hY hUq (hx 1 U).1 (hends N₀ le_rfl _).1 (hends N₀ le_rfl _).2
  have up := fold_height_upper _ _ (x 1 U) (7 ^ N₀) 7 (s U) (s (X 1 U)) (s (Y 1 U)) hR (hs _)
    (hs _) hX hY hUq (hends N₀ le_rfl _).2 (hends N₀ le_rfl _).1
  have hpos := mul_pos (hs (X 1 U)) (hs (Y 1 U))
  have hx5 := (hx 1 U).2
  refine ⟨by linarith, by nlinarith, fun d => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩⟩
  · refine fold_cofactor_dvd_right _ _ (x 1 U) (7 ^ N₀) 7 (s U) (s (X 1 U)) (s (Y 1 U)) d
      hR.ne' hX hY hUq ?_ h1 h2
    rw [hdet N₀ le_rfl]
    exact hε _
  · refine fold_cofactor_dvd_left _ _ (x 1 U) (7 ^ N₀) 7 (s U) (s (X 1 U)) (s (Y 1 U)) d
      hR.ne' hX hY hUq ?_ h1 h2
    rw [hdet N₀ le_rfl]
    exact hε _
  · refine fold_cofactor_dvd_parent _ _ (x 1 U) (7 ^ N₀) 7 (s U) (s (X 1 U)) (s (Y 1 U)) d
      hR.ne' hX hY hUq ?_ h1 h2
    have hd7 := (h7 (X 1 U)).of_isCoprime_of_dvd_left h1
    exact hd7.mul_right hd7.pow_right

/-- The arithmetic data of two odd productions (cofactors `p`, `q`) whose halves `L₁`, `L₂` carry
a link of the denominator `m` and whose other halves `f₁`, `f₂` carry the equal `κ`: a `Row` with
the odd height window. -/
structure OddRow (m p q f₁ L₁ f₂ L₂ : ℤ) : Prop where
  /-- positivity of the link denominator and of the cofactors -/
  pos : 0 < m ∧ 0 < p ∧ 0 < q ∧ 0 < f₁ ∧ 0 < L₁ ∧ 0 < f₂ ∧ 0 < L₂
  /-- the equal `κ` (or `λ`) of the two productions -/
  kappa : q * f₁ * L₂ = p * f₂ * L₁
  /-- the link denominator divides the product of the linked cofactors -/
  link_den : m ∣ L₁ * L₂
  /-- the cofactor law of the link, left side -/
  link_left : L₁ ∣ m * L₂
  /-- the cofactor law of the link, right side -/
  link_right : L₂ ∣ m * L₁
  /-- the lower odd height of the left production -/
  height_left : 13 * (f₁ * L₁) ≤ 294 * p
  /-- the lower odd height of the right production -/
  height_right : 13 * (f₂ * L₂) ≤ 294 * q
  /-- the upper odd height of the left production (connector at most five) -/
  upper_left : 294 * p ≤ 239 * (f₁ * L₁)
  /-- the upper odd height of the right production (connector at most five) -/
  upper_right : 294 * q ≤ 239 * (f₂ * L₂)
  /-- the cofactor triple of the left production is gcd-closed -/
  gcd_left : GcdClosed p f₁ L₁
  /-- the cofactor triple of the right production is gcd-closed -/
  gcd_right : GcdClosed q f₂ L₂

/-- The odd production `* = F(P, x, Q)` of a pure name: the odd productions of `P` and `Q` form an
`OddRow` with `m = s_P s_Q` (the demand link `(Y 1 P, Y 1 Q)` and the `λ` at `(β, γ) = (1, 1)`). -/
theorem odd_demand {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
    OddRow (s (X 1 star) * s (Y 1 star)) (s (X 1 star)) (s (Y 1 star)) (s (X 1 (X 1 star)))
      (s (Y 1 (X 1 star))) (s (X 1 (Y 1 star))) (s (Y 1 (Y 1 star))) := by
  set P := X 1 star with hP
  set Q := Y 1 star with hQ
  have hPQ := mul_pos (hs P) (hs Q)
  have hl : (Y 1 P, Y 1 Q, 7 + s P * s Q * (-x 1 star), s P * s Q) ∈ Λ := by
    have := hprod 1 (by norm_num) 1 (by norm_num) star
    have e : (7 : ℤ) ^ 1 * s star - x 1 star * s (X 1 star) * s (Y 1 star) =
        7 + s P * s Q * (-x 1 star) := by rw [hP, hQ, h1]; ring
    rw [e] at this
    exact this
  have hL := hlink N₀ le_rfl _ _ _ _ hl
  have hmn : IsCoprime (s P * s Q) ((7 + s P * s Q * (-x 1 star)) * 7 ^ N₀) := by
    have h7PQ : IsCoprime (s P * s Q) 7 := (h7 P).mul_left (h7 Q)
    exact (h7PQ.add_mul_left_right _).mul_right h7PQ.pow_right
  have hden := link_den_dvd _ _ _ _ _ _ _ hL hmn
  have hcA := isCoprime_a_cofactor (W N₀ (Y 1 P)) (s (Y 1 P)) N₀
    (by rw [hdet N₀ le_rfl]; exact hε _) (hq N₀ le_rfl _)
  have hcB := isCoprime_a_cofactor (W N₀ (Y 1 Q)) (s (Y 1 Q)) N₀
    (by rw [hdet N₀ le_rfl]; exact hε _) (hq N₀ le_rfl _)
  obtain ⟨hlA, hlB⟩ := link_cofactor_law _ _ _ _ _ _ _ hL hcA hcB
  have hk := hlam 1 (by norm_num) 1 (by norm_num) star
  have hkap : s Q * s (X 1 P) * s (Y 1 Q) = s P * s (X 1 Q) * s (Y 1 P) := by
    refine eq_of_signed _ _ (ε (Y 1 P)) (ε (Y 1 Q)) ?_ ?_ (hε _) (hε _) ?_
    · exact mul_pos (mul_pos (hs _) (hs _)) (hs _)
    · exact mul_pos (mul_pos (hs _) (hs _)) (hs _)
    · linear_combination hk
  obtain ⟨loP, upP, gP⟩ := odd_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends P
  obtain ⟨loQ, upQ, gQ⟩ := odd_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends Q
  exact ⟨⟨hPQ, hs _, hs _, hs _, hs _, hs _, hs _⟩, hkap, hden, hlA, hlB, loP, loQ, upP, upQ, gP,
    gQ⟩

/-- The square law of an odd row: `L₁ L₂ = t p q`, `t f₁ f₂ = k ^ 2`, `L₁ f₂ = k q`,
`L₂ f₁ = k p` with `2 ≤ k ≤ 22`. -/
theorem odd_row_square_law {p q f₁ L₁ f₂ L₂ : ℤ} (h : OddRow (p * q) p q f₁ L₁ f₂ L₂) :
    ∃ k t : ℤ, L₁ * L₂ = t * (p * q) ∧ 1 ≤ t ∧ t * f₁ * f₂ = k ^ 2 ∧ L₁ * f₂ = k * q ∧
      L₂ * f₁ = k * p ∧ 2 ≤ k ∧ k ≤ 22 := by
  obtain ⟨⟨hm, hp, hq, hf₁, hL₁, hf₂, hL₂⟩, hk, ⟨t, ht⟩, -, -, lo1, lo2, up1, up2, -, -⟩ := h
  have ht' : L₁ * L₂ = t * (p * q) := by rw [ht]; ring
  have htpos : 0 < t := by
    by_contra hneg
    have : t * (p * q) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hm.le
    nlinarith [mul_pos hL₁ hL₂]
  have c1 : L₁ ^ 2 * f₂ = t * f₁ * q ^ 2 := by
    have e : (p * L₂) * (L₁ ^ 2 * f₂ - t * f₁ * q ^ 2) = 0 := by
      linear_combination (-(L₁ * L₂)) * hk + q * f₁ * L₂ * ht'
    rcases mul_eq_zero.1 e with h0 | h0
    · exact absurd h0 (mul_pos hp hL₂).ne'
    · linear_combination h0
  have c2 : L₂ ^ 2 * f₁ = t * f₂ * p ^ 2 := by
    have e : (q * L₁) * (L₂ ^ 2 * f₁ - t * f₂ * p ^ 2) = 0 := by
      linear_combination (L₁ * L₂) * hk + p * f₂ * L₁ * ht'
    rcases mul_eq_zero.1 e with h0 | h0
    · exact absurd h0 (mul_pos hq hL₁).ne'
    · linear_combination h0
  have e1 : (L₁ * f₂) ^ 2 = (t * f₁ * f₂) * q ^ 2 := by linear_combination f₂ * c1
  have hq2 : q ^ 2 ∣ (L₁ * f₂) ^ 2 := ⟨t * f₁ * f₂, by rw [e1]; ring⟩
  obtain ⟨k, hkq⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 hq2
  have hkk : t * f₁ * f₂ = k ^ 2 := by
    have e : (t * f₁ * f₂) * q ^ 2 = k ^ 2 * q ^ 2 := by rw [← e1, hkq]; ring
    exact mul_right_cancel₀ (pow_ne_zero 2 hq.ne') e
  have hk0 : 0 < k := by
    by_contra hneg
    have h0 : q * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq.le (not_lt.mp hneg)
    have h1 : 0 < L₁ * f₂ := mul_pos hL₁ hf₂
    linarith
  have e2 : (L₂ * f₁ - k * p) * (L₂ * f₁ + k * p) = 0 := by
    linear_combination f₁ * c2 + p ^ 2 * hkk
  have hpos : 0 < L₂ * f₁ + k * p := by
    have := mul_pos hL₂ hf₁
    have := mul_pos hk0 hp
    linarith
  have h2 : L₂ * f₁ = k * p := by
    rcases mul_eq_zero.1 e2 with h0 | h0
    · linear_combination h0
    · exact absurd h0 hpos.ne'
  have h1 : L₁ * f₂ = k * q := by rw [hkq]; ring
  -- the product of the two windows: `(f₁ L₁) (f₂ L₂) = k ^ 2 p q`
  have hprod : (f₁ * L₁) * (f₂ * L₂) = k ^ 2 * (p * q) := by
    linear_combination (L₂ * f₁) * h1 + k * q * h2
  have hpq : 0 < p * q := mul_pos hp hq
  have hlo : (13 * (f₁ * L₁)) * (13 * (f₂ * L₂)) ≤ (294 * p) * (294 * q) :=
    mul_le_mul lo1 lo2 (by positivity) (by positivity)
  have hup : (294 * p) * (294 * q) ≤ (239 * (f₁ * L₁)) * (239 * (f₂ * L₂)) :=
    mul_le_mul up1 up2 (by positivity) (by positivity)
  have hlo' : 169 * k ^ 2 * (p * q) ≤ 86436 * (p * q) := by nlinarith
  have hup' : 86436 * (p * q) ≤ 57121 * k ^ 2 * (p * q) := by nlinarith
  have hk22 : 169 * k ^ 2 ≤ 86436 := le_of_mul_le_mul_right hlo' hpq
  have hk2 : 86436 ≤ 57121 * k ^ 2 := le_of_mul_le_mul_right (by linarith) hpq
  refine ⟨k, t, ht', htpos, hkk, h1, h2, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- (at a pure name) The odd productions of the halves of the odd production of a pure name
satisfy the odd square law with `2 ≤ k ≤ 22`. -/
theorem odd_demand_square {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
    ∃ k t : ℤ, s (Y 1 (X 1 star)) * s (Y 1 (Y 1 star)) = t * (s (X 1 star) * s (Y 1 star)) ∧
      1 ≤ t ∧ t * s (X 1 (X 1 star)) * s (X 1 (Y 1 star)) = k ^ 2 ∧
      s (Y 1 (X 1 star)) * s (X 1 (Y 1 star)) = k * s (Y 1 star) ∧
      s (Y 1 (Y 1 star)) * s (X 1 (X 1 star)) = k * s (X 1 star) ∧ 2 ≤ k ∧ k ≤ 22 :=
  odd_row_square_law
    (odd_demand N₀ s ε x X Y Λ W star hW hq hdet hs hε h7 hx hends hlam hprod hlink h1)

end ZarembaSeven

import ZarembaSeven.OddSide

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The two-adic law of a fold and the bound of a side name.

* `fold_two_adic`: a fold of determinant `± 1` halves whose cofactors have the same positive
  `2`-adic valuation `e + 1` has a cofactor divisible by `2 ^ (e + 2)` (the units modulo `2` are
  all `1`, so the two cross terms cancel modulo `2 ^ (e + 2)`).
* `two_adic_child`: the same at every production of a lettered binary carried system.
* `gap_row_unrealized` (obstruction closed against the gap row of `odd_row_side_gap`): no name of
  any lettered binary carried system has the cofactor triple
  `(s P, s (X 1 P), s (Y 1 P)) = (2, 2, 2)`.
* `odd_row_side_gap_two` (the next row-level gap, recorded for the obstruction): the fixed odd row
  `OddRow (2 * 3) 2 3 2 12 1 4` (cofactors `(2, 3)`, square law `k = 4`, `t = 8`) has the left
  child triple `(2, 2, 12)`, not coprime, with unequal `2`-adic valuations of `2` and `12`, so
  `fold_two_adic` does not exclude it.
* `even_demand_at`: at a name with the side condition the even productions of the odd halves form
  a `Row` with `m = s (X 1 U) * s (Y 1 U)` (the proof of `pure_odd_demand` with the side
  condition in place of `s U = 1`).
* `side_child_dvd` (the cofactor bound from the side condition): at a name with the side condition both odd halves have
  cofactors dividing `48 k` for the `k ≤ 3` of the even square law; so every prime of them is
  `2` or `3` and every cofactor is at most `144`.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`); the fixed row of
`odd_row_side_gap_two` is checked by `norm_num` on its numerals. -/

/-- The cofactor law of a fold at `2`: if both halves have determinant `± 1` and cofactors
`2 ^ (e + 1) u`, `2 ^ (e + 1) w` with `u`, `w` odd, and `g R` is odd, then `2 ^ (e + 2)` divides the
cofactor of the fold. -/
theorem fold_two_adic (X Y : Mat) (x R g s u w : ℤ) (e : ℕ) (hR : R ≠ 0)
    (hX : X.q = 2 ^ (e + 1) * u * R) (hY : Y.q = 2 ^ (e + 1) * w * R)
    (hF : (junctionMat X x (-1) Y).q = s * (g * R ^ 2))
    (hdX : det X = 1 ∨ det X = -1) (hdY : det Y = 1 ∨ det Y = -1)
    (hu : Odd u) (hw : Odd w) (hcop : IsCoprime 2 (g * R)) : 2 ^ (e + 2) ∣ s := by
  have hq := junctionMat_q X Y x (-1)
  rw [hF, hX, hY] at hq
  have key : R * (s * (g * R)) = R * (x * (2 ^ (e + 1) * u) * (2 ^ (e + 1) * w) * R +
      X.b * (2 ^ (e + 1) * w) - (2 ^ (e + 1) * u) * Y.b) := by
    linear_combination hq
  have key2 := mul_left_cancel₀ hR key
  have hbX : Odd X.b := by
    by_contra h
    rw [Int.not_odd_iff_even] at h
    obtain ⟨c, hc⟩ := h
    have e1 : det X = 2 * (2 ^ e * u * R * X.s - X.a * c) := by
      rw [det, hX, hc, pow_succ]
      ring
    rcases hdX with h1 | h1 <;> rw [h1] at e1 <;> omega
  have hbY : Odd Y.b := by
    by_contra h
    rw [Int.not_odd_iff_even] at h
    obtain ⟨c, hc⟩ := h
    have e1 : det Y = 2 * (2 ^ e * w * R * Y.s - Y.a * c) := by
      rw [det, hY, hc, pow_succ]
      ring
    rcases hdY with h1 | h1 <;> rw [h1] at e1 <;> omega
  obtain ⟨j, hj⟩ := Odd.sub_odd (hbX.mul hw) (hu.mul hbY)
  have h2 : 2 ^ (e + 2) ∣ s * (g * R) := by
    refine ⟨2 ^ e * x * u * w * R + j, ?_⟩
    rw [key2]
    linear_combination (2 ^ (e + 1) : ℤ) * hj
  exact (hcop.pow_left).dvd_of_dvd_mul_right h2

/-- `2` is prime to every power of seven. -/
theorem isCoprime_two_pow_seven (a b : ℕ) : IsCoprime (2 : ℤ) (7 ^ a * 7 ^ b) := by
  have h : IsCoprime (2 : ℤ) 7 := ⟨-3, 1, by norm_num⟩
  exact h.pow_right.mul_right h.pow_right

/-- (Two-adic law of a production) In a binary carried system, if the halves of the production
`β` of `P` have cofactors `2 ^ (e + 1) u`, `2 ^ (e + 1) w` with `u`, `w` odd, then
`2 ^ (e + 2) ∣ s P`. -/
theorem two_adic_child {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U) (hε : ∀ U, ε U = 1 ∨ ε U = -1)
    (P : ι) (β : ℕ) (hβ : β < 2) (u w : ℤ) (e : ℕ) (hu : Odd u) (hw : Odd w)
    (hXP : s (X β P) = 2 ^ (e + 1) * u) (hYP : s (Y β P) = 2 ^ (e + 1) * w) :
    2 ^ (e + 2) ∣ s P := by
  have hF := hq (2 * N₀ + β) (by omega) P
  rw [hW N₀ le_rfl β hβ P, pow_seven_bits] at hF
  have hX := hq N₀ le_rfl (X β P)
  have hY := hq N₀ le_rfl (Y β P)
  rw [hXP] at hX
  rw [hYP] at hY
  refine fold_two_adic _ _ (x β P) (7 ^ N₀) (7 ^ β) (s P) u w e (pow_ne_zero _ (by norm_num))
    hX hY hF ?_ ?_ hu hw (isCoprime_two_pow_seven β N₀)
  · rw [hdet N₀ le_rfl]
    exact hε _
  · rw [hdet N₀ le_rfl]
    exact hε _

/-- (Obstruction closed against the gap row) No name of a binary carried system has the cofactor
triple `(2, 2, 2)` at its odd production: the left child triple of `odd_row_side_gap` is not
realized. -/
theorem gap_row_unrealized {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (P : ι) :
    ¬ (s P = 2 ∧ s (X 1 P) = 2 ∧ s (Y 1 P) = 2) := by
  rintro ⟨h1, h2, h3⟩
  have h := two_adic_child N₀ s ε x X Y W hW hq hdet hε P 1 (by norm_num) 1 1 0 odd_one odd_one
    (by rw [h2]; norm_num) (by rw [h3]; norm_num)
  rw [h1] at h
  norm_num at h

/-- (Obstruction, next row-level gap) The fixed odd row `OddRow (2 * 3) 2 3 2 12 1 4` with coprime
cofactors `(2, 3)` (square law `k = 4`, `t = 8`: `12 · 1 = 4 · 3`, `4 · 2 = 4 · 2`,
`8 · 2 · 1 = 4 ^ 2`, `12 · 4 = 8 · 6`) has the left child triple `(2, 2, 12)`: not coprime, and
`2 = 2 ^ 1 · 1`, `12 = 2 ^ 2 · 3` have unequal `2`-adic valuations, outside `fold_two_adic`.
Fixed certificate, checked by `norm_num`. -/
theorem odd_row_side_gap_two :
    OddRow (2 * 3) 2 3 2 12 1 4 ∧ IsCoprime (2 : ℤ) 3 ∧
      (12 : ℤ) * 1 = 4 * 3 ∧ (4 : ℤ) * 2 = 4 * 2 ∧ (8 : ℤ) * 2 * 1 = 4 ^ 2 ∧
      (12 : ℤ) * 4 = 8 * (2 * 3) ∧ ¬ IsCoprime (2 : ℤ) 12 ∧
      (2 : ℤ) = 2 ^ 1 * 1 ∧ (12 : ℤ) = 2 ^ 2 * 3 := by
  refine ⟨⟨by norm_num, by norm_num, ⟨8, by norm_num⟩, ⟨2, by norm_num⟩, ⟨18, by norm_num⟩,
    by norm_num, by norm_num, by norm_num, by norm_num,
    fun d => ⟨fun h _ => h.trans ⟨6, by norm_num⟩, fun h _ => h, fun h _ => h⟩,
    fun d => ⟨fun _ h => h.trans ⟨4, by norm_num⟩, fun h3 h4 => ?_,
      fun h _ => h.trans ⟨3, by norm_num⟩⟩⟩, ⟨-1, 1, by norm_num⟩, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
  · have := dvd_sub h4 h3
    norm_num at this
    exact this
  · intro h
    have hu := h.isUnit_of_dvd' (dvd_refl 2) ⟨6, by norm_num⟩
    rw [Int.isUnit_iff] at hu
    omega

/-- At a name with the side condition the even productions of the odd halves `P = X 1 U`,
`Q = Y 1 U` form a `Row` with `m = s P * s Q`: the demand link `(Y 0 P, Y 0 Q)` of `hprod` at
`(β, γ) = (1, 0)` and the `λ` of `hlam` at `(1, 0)`. -/
theorem even_demand_at {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (U : ι)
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
    (hU : IsCoprime (s (X 1 U) * s (Y 1 U)) (s U)) :
    Row (s (X 1 U) * s (Y 1 U)) (s (X 1 U)) (s (Y 1 U)) (s (X 0 (X 1 U)))
      (s (Y 0 (X 1 U))) (s (X 0 (Y 1 U))) (s (Y 0 (Y 1 U))) := by
  set P := X 1 U with hP
  set Q := Y 1 U with hQ
  have hPQ := mul_pos (hs P) (hs Q)
  have hl : (Y 0 P, Y 0 Q, 7 * s U + s P * s Q * (-x 1 U), s P * s Q) ∈ Λ := by
    have := hprod 1 (by norm_num) 0 (by norm_num) U
    have e : (7 : ℤ) ^ 1 * s U - x 1 U * s (X 1 U) * s (Y 1 U) =
        7 * s U + s P * s Q * (-x 1 U) := by rw [hP, hQ]; ring
    rw [e] at this
    exact this
  have hL := hlink N₀ le_rfl _ _ _ _ hl
  have hmn : IsCoprime (s P * s Q) ((7 * s U + s P * s Q * (-x 1 U)) * 7 ^ N₀) := by
    have h7PQ : IsCoprime (s P * s Q) 7 := (h7 P).mul_left (h7 Q)
    exact ((h7PQ.mul_right hU).add_mul_left_right _).mul_right h7PQ.pow_right
  have hden := link_den_dvd _ _ _ _ _ _ _ hL hmn
  have hcA := isCoprime_a_cofactor (W N₀ (Y 0 P)) (s (Y 0 P)) N₀
    (by rw [hdet N₀ le_rfl]; exact hε _) (hq N₀ le_rfl _)
  have hcB := isCoprime_a_cofactor (W N₀ (Y 0 Q)) (s (Y 0 Q)) N₀
    (by rw [hdet N₀ le_rfl]; exact hε _) (hq N₀ le_rfl _)
  obtain ⟨hlA, hlB⟩ := link_cofactor_law _ _ _ _ _ _ _ hL hcA hcB
  have hk := hlam 1 (by norm_num) 0 (by norm_num) U
  have hkap : s Q * s (X 0 P) * s (Y 0 Q) = s P * s (X 0 Q) * s (Y 0 P) := by
    refine eq_of_signed _ _ (ε (Y 0 P)) (ε (Y 0 Q)) ?_ ?_ (hε _) (hε _) ?_
    · exact mul_pos (mul_pos (hs _) (hs _)) (hs _)
    · exact mul_pos (mul_pos (hs _) (hs _)) (hs _)
    · linear_combination hk
  obtain ⟨loP, upP, gP⟩ := even_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends P
  obtain ⟨loQ, upQ, gQ⟩ := even_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends Q
  exact ⟨⟨hPQ, hs _, hs _, hs _, hs _, hs _, hs _⟩, hkap, hden, hlA, hlB, loP, loQ, upP, upQ, gP,
    gQ⟩

/-- A divisor of `48 ε k` with `ε = ± 1` divides `48 k`. -/
theorem dvd_of_dvd_signed {p e k : ℤ} (he : e = 1 ∨ e = -1) (h : p ∣ 48 * e * k) : p ∣ 48 * k := by
  rcases he with rfl | rfl
  · simpa using h
  · have e1 : (48 : ℤ) * -1 * k = -(48 * k) := by ring
    rw [e1] at h
    exact (dvd_neg).1 h

/-- (the cofactor bound from the side condition) At a name `U` with the side condition both odd halves have cofactors
dividing `48 k`, where `1 ≤ k ≤ 3` is the `k` of the even square law (`row_square_law` of
`even_demand_at`): the period law gives `s P ∣ 48 s_U ε s (Y 0 P)`, the square law gives
`s (Y 0 P) s (X 0 Q) = k s Q`, and `s P` is prime to `s U` and to `s Q`; mirror at `Q`. -/
theorem side_child_dvd {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (U : ι)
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
    (hU : IsCoprime (s (X 1 U) * s (Y 1 U)) (s U))
    (hPQ : IsCoprime (s (X 1 U)) (s (Y 1 U))) :
    ∃ k : ℤ, 1 ≤ k ∧ k ≤ 3 ∧ s (X 1 U) ∣ 48 * k ∧ s (Y 1 U) ∣ 48 * k := by
  have hrow := even_demand_at N₀ s ε x X Y Λ W U hW hq hdet hs hε h7 hx hends hlam hprod hlink hU
  obtain ⟨k, t, -, -, -, h1, h2, hk1, hk3⟩ := row_square_law hrow
  refine ⟨k, hk1, hk3, ?_, ?_⟩
  · have hp := cofactor_period_law N₀ s ε x X Y W hW hq hdet U 1 0 (by norm_num) (by norm_num)
      (h7 _)
    have hpU : IsCoprime (s (X 1 U)) (s U) := hU.of_mul_left_left
    have hp1 : s (X 1 U) ∣ s U * (48 * ε (X 0 (X 1 U)) * s (Y 0 (X 1 U))) := by
      have e1 : 48 * s U * ε (X 0 (X 1 U)) * s (Y 0 (X 1 U)) =
          s U * (48 * ε (X 0 (X 1 U)) * s (Y 0 (X 1 U))) := by ring
      rwa [e1] at hp
    have hp2 := (hpU.dvd_of_dvd_mul_left hp1).mul_right (s (X 0 (Y 1 U)))
    have e2 : 48 * ε (X 0 (X 1 U)) * s (Y 0 (X 1 U)) * s (X 0 (Y 1 U)) =
        (48 * ε (X 0 (X 1 U)) * k) * s (Y 1 U) := by
      linear_combination (48 * ε (X 0 (X 1 U))) * h1
    rw [e2] at hp2
    exact dvd_of_dvd_signed (hε _) (hPQ.dvd_of_dvd_mul_right hp2)
  · have hp := cofactor_period_law_right N₀ s ε x X Y W hW hq hdet U 1 0 (by norm_num)
      (by norm_num) (h7 _)
    have hqU : IsCoprime (s (Y 1 U)) (s U) := hU.of_mul_left_right
    have hp1 : s (Y 1 U) ∣ s U * (48 * ε (X 0 (Y 1 U)) * s (Y 0 (Y 1 U))) := by
      have e1 : 48 * s U * ε (X 0 (Y 1 U)) * s (Y 0 (Y 1 U)) =
          s U * (48 * ε (X 0 (Y 1 U)) * s (Y 0 (Y 1 U))) := by ring
      rwa [e1] at hp
    have hp2 := (hqU.dvd_of_dvd_mul_left hp1).mul_right (s (X 0 (X 1 U)))
    have e2 : 48 * ε (X 0 (Y 1 U)) * s (Y 0 (Y 1 U)) * s (X 0 (X 1 U)) =
        (48 * ε (X 0 (Y 1 U)) * k) * s (X 1 U) := by
      linear_combination (48 * ε (X 0 (Y 1 U))) * h2
    rw [e2] at hp2
    exact dvd_of_dvd_signed (hε _) (hPQ.symm.dvd_of_dvd_mul_right hp2)

end ZarembaSeven

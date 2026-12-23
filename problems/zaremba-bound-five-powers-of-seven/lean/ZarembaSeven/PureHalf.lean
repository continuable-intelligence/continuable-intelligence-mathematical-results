import ZarembaSeven.OddCore

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The pure half of the odd production of a pure name.

* `pure_left_row`: a demand row `Row (1 * q) 1 q f₁ L₁ f₂ L₂` with `q ≥ 2` has `q ∈ {2, 3, 6}`: by
  `demand_table_zero` the row is the swap row or one of the six shapes at `k ∈ {2, 3}`, and the
  left height `13 f₁ L₁ ≤ 42` leaves only the swap row and two of the shapes.
* `pure_right_row`: the mirror (`Row (p * 1) p 1 f₁ L₁ f₂ L₂`, `p ≥ 2`, right height).
* `pure_half_odd_demand`: in the odd production `* = F(P, x, Q)` of a pure name, `s_P = 1` forces
  `s_Q ∈ {2, 3, 6}` and `s_Q = 1` forces `s_P ∈ {2, 3, 6}`.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`); the case split is the
fixed disjunction `RowShape` (thirteen branches, independent of the level), each closed by
`omega` on the height bound. -/

/-- A demand row with a pure left cofactor: `q ∈ {2, 3, 6}`. -/
theorem pure_left_row {q f₁ L₁ f₂ L₂ : ℤ} (hq : 2 ≤ q) (h : Row (1 * q) 1 q f₁ L₁ f₂ L₂) :
    q = 2 ∨ q = 3 ∨ q = 6 := by
  have hs := demand_table_zero isCoprime_one_left h
  have hh := h.height_left
  rcases hs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨k, hk, hs⟩
  · omega
  · rcases hk with rfl | rfl <;>
    rcases hs with ⟨rfl, rfl, rfl, rfl, -, -⟩ | ⟨rfl, rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, rfl, -⟩ |
      ⟨rfl, rfl, rfl, hp, -⟩ | ⟨rfl, rfl, rfl, rfl, hd⟩ | ⟨rfl, rfl, rfl, rfl, -, -⟩ <;>
    (try norm_num at hh) <;> omega

/-- A demand row with a pure right cofactor: `p ∈ {2, 3, 6}`. -/
theorem pure_right_row {p f₁ L₁ f₂ L₂ : ℤ} (hp : 2 ≤ p) (h : Row (p * 1) p 1 f₁ L₁ f₂ L₂) :
    p = 2 ∨ p = 3 ∨ p = 6 := by
  have hs := demand_table_zero isCoprime_one_right h
  have hh := h.height_right
  rcases hs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨k, hk, hs⟩
  · omega
  · rcases hk with rfl | rfl <;>
    rcases hs with ⟨rfl, rfl, rfl, rfl, -, -⟩ | ⟨rfl, rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, rfl, -⟩ |
      ⟨rfl, rfl, rfl, hp, hd⟩ | ⟨rfl, hq, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, rfl, -, -⟩ <;>
    (try norm_num at hh) <;> omega

/-- (pure half) The odd production `* = F(P, x, Q)` of a pure name: a pure half forces the
other cofactor into `{2, 3, 6}`. -/
theorem pure_half_odd_demand {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
    (s (X 1 star) = 1 →
        s (Y 1 star) = 2 ∨ s (Y 1 star) = 3 ∨ s (Y 1 star) = 6) ∧
      (s (Y 1 star) = 1 →
        s (X 1 star) = 2 ∨ s (X 1 star) = 3 ∨ s (X 1 star) = 6) := by
  obtain ⟨h2, -, -, hrow⟩ :=
    pure_odd_demand N₀ s ε x X Y Λ W star hW hq hdet hs hε h7 hx hends hlam
    hprod hlink h1
  constructor
  · intro hP
    rw [hP] at hrow h2
    exact pure_left_row (by linarith) hrow
  · intro hQ
    rw [hQ] at hrow h2
    exact pure_right_row (by linarith) hrow

end ZarembaSeven

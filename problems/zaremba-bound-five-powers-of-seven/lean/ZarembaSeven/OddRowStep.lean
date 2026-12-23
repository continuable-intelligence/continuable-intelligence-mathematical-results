import ZarembaSeven.OddRowShape

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The odd-row step at an arbitrary name.

`odd_demand` reads the odd row of the two halves of the odd production of a pure name. The same
proof runs at any name `U` whose cofactor is prime to the product of the cofactors of its odd
halves (the side condition `IsCoprime (s (X 1 U) * s (Y 1 U)) (s U)`, met at a pure name, where
`s U = 1`): the odd productions of `X 1 U` and `Y 1 U` form an `OddRow` with
`m = s (X 1 U) * s (Y 1 U)`. With `odd_row_shape` this gives at every such name the square law
(`2 ≤ k ≤ 22`), the local law at every prime and the child law of `odd_row_child_dvd`: one odd
layer of the skeleton multiplies a cofactor by at most `22` times the partner cofactor.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). -/

theorem odd_demand_at {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
    OddRow (s (X 1 U) * s (Y 1 U)) (s (X 1 U)) (s (Y 1 U)) (s (X 1 (X 1 U)))
      (s (Y 1 (X 1 U))) (s (X 1 (Y 1 U))) (s (Y 1 (Y 1 U))) := by
  set P := X 1 U with hP
  set Q := Y 1 U with hQ
  have hPQ := mul_pos (hs P) (hs Q)
  have hl : (Y 1 P, Y 1 Q, 7 * s U + s P * s Q * (-x 1 U), s P * s Q) ∈ Λ := by
    have := hprod 1 (by norm_num) 1 (by norm_num) U
    have e : (7 : ℤ) ^ 1 * s U - x 1 U * s (X 1 U) * s (Y 1 U) =
        7 * s U + s P * s Q * (-x 1 U) := by rw [hP, hQ]; ring
    rw [e] at this
    exact this
  have hL := hlink N₀ le_rfl _ _ _ _ hl
  have hmn : IsCoprime (s P * s Q) ((7 * s U + s P * s Q * (-x 1 U)) * 7 ^ N₀) := by
    have h7PQ : IsCoprime (s P * s Q) 7 := (h7 P).mul_left (h7 Q)
    exact ((h7PQ.mul_right hU).add_mul_left_right _).mul_right h7PQ.pow_right
  have hden := link_den_dvd _ _ _ _ _ _ _ hL hmn
  have hcA := isCoprime_a_cofactor (W N₀ (Y 1 P)) (s (Y 1 P)) N₀
    (by rw [hdet N₀ le_rfl]; exact hε _) (hq N₀ le_rfl _)
  have hcB := isCoprime_a_cofactor (W N₀ (Y 1 Q)) (s (Y 1 Q)) N₀
    (by rw [hdet N₀ le_rfl]; exact hε _) (hq N₀ le_rfl _)
  obtain ⟨hlA, hlB⟩ := link_cofactor_law _ _ _ _ _ _ _ hL hcA hcB
  have hk := hlam 1 (by norm_num) 1 (by norm_num) U
  have hkap : s Q * s (X 1 P) * s (Y 1 Q) = s P * s (X 1 Q) * s (Y 1 P) := by
    refine eq_of_signed _ _ (ε (Y 1 P)) (ε (Y 1 Q)) ?_ ?_ (hε _) (hε _) ?_
    · exact mul_pos (mul_pos (hs _) (hs _)) (hs _)
    · exact mul_pos (mul_pos (hs _) (hs _)) (hs _)
    · linear_combination hk
  obtain ⟨loP, upP, gP⟩ := odd_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends P
  obtain ⟨loQ, upQ, gQ⟩ := odd_row_data N₀ s ε x X Y W hW hq hdet hs hε h7 hx hends Q
  exact ⟨⟨hPQ, hs _, hs _, hs _, hs _, hs _, hs _⟩, hkap, hden, hlA, hlB, loP, loQ, upP, upQ, gP,
    gQ⟩

/-- The side condition of `odd_demand_at` holds at a pure name (`s U = 1`): `odd_demand` is its
instance. -/
theorem odd_demand_at_side_of_pure {p q u : ℤ} (h : u = 1) : IsCoprime (p * q) u := by
  rw [h]
  exact isCoprime_one_right

/-- At a name whose cofactor is prime to the product of the cofactors of its odd
halves, and whose odd halves have coprime cofactors, the odd row of the halves carries the square
law with `2 ≤ k ≤ 22`, the local law at every prime, and the child law. -/
theorem odd_demand_at_shape {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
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
    ∃ k : ℤ, 2 ≤ k ∧ k ≤ 22 ∧
      s (X 1 (X 1 U)) ∣ k * s (X 1 U) ∧ s (Y 1 (Y 1 U)) ∣ k * s (X 1 U) ∧
      s (X 1 (Y 1 U)) ∣ k * s (Y 1 U) ∧ s (Y 1 (X 1 U)) ∣ k * s (Y 1 U) ∧
      ∀ (r : ℕ) [Fact r.Prime],
        min (padicValInt r (s (X 1 U))) (padicValInt r (s (Y 1 U))) = 0 ∧
        padicValInt r (s (Y 1 (X 1 U))) + padicValInt r (s (X 1 (Y 1 U))) =
          padicValInt r k + padicValInt r (s (Y 1 U)) ∧
        padicValInt r (s (Y 1 (Y 1 U))) + padicValInt r (s (X 1 (X 1 U))) =
          padicValInt r k + padicValInt r (s (X 1 U)) := by
  have hrow := odd_demand_at N₀ s ε x X Y Λ W U hW hq hdet hs hε h7 hx hends hlam hprod hlink hU
  obtain ⟨k, t, -, ht, hkk, h1, h2, hk2, hk22, hloc⟩ := odd_row_shape hrow hPQ
  refine ⟨k, hk2, hk22, ⟨s (Y 1 (Y 1 U)), by rw [← h2]; ring⟩, ⟨s (X 1 (X 1 U)), by rw [← h2]⟩,
    ⟨s (Y 1 (X 1 U)), by rw [← h1]; ring⟩, ⟨s (X 1 (Y 1 U)), by rw [← h1]⟩, fun r _ => ?_⟩
  obtain ⟨-, e1, e2, e3, -⟩ := hloc r
  exact ⟨e3, e1, e2⟩

end ZarembaSeven

import ZarembaSeven.OddSideDepthLinks
import ZarembaSeven.OddSideDepthTwo

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The cross rows of the gap row.

* `gap_row_cross_unrealized`: no name `U` of a lettered binary carried system has the gap row
  `(s U; s P, s Q; s A', s A, s B) = (1; 2, 3; 2, 12, 4)` with `P = X 1 U`, `Q = Y 1 U`,
  `A' = X 1 P`, `A = Y 1 P`, `B = Y 1 Q` (the row of `odd_row_side_gap_two`, whose remaining
  entry `s (X 1 Q) = 1` is not used). One 2-adic contradiction at the bit path `[0]` below the
  linked pair `(A, B)`: `s (X 0 A) = 8` (`depth_two_even_forced` at `P`), so `8 ∣ 6 s (X 0 B)`
  (`gap_link_depth`, `γ = 1`, `π = [0]`) and `4 ∣ s (X 0 B)`; the gcd-closed triple at `B` gives
  `4 ∣ s (Y 0 B)`; the even height window at `B` (`13 s (X 0 B) s (Y 0 B) ≤ 42 · 4`) fails.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). -/

/-- (construction) In a lettered binary carried system no name `U` carries the gap row
`(s U, s (X 1 U), s (Y 1 U)) = (1, 2, 3)`, `(s (X 1 (X 1 U)), s (Y 1 (X 1 U))) = (2, 12)`,
`s (Y 1 (Y 1 U)) = 4`: the link of the pair `(Y 1 (X 1 U), Y 1 (Y 1 U))` along the path `[0]`,
the gcd-closed triple and the even height window at `Y 1 (Y 1 U)` are incompatible 2-adically. -/
theorem gap_row_cross_unrealized {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat)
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
    (U : ι) (hU : s U = 1) (hP : s (X 1 U) = 2) (hQ : s (Y 1 U) = 3)
    (hA' : s (X 1 (X 1 U)) = 2) (hA : s (Y 1 (X 1 U)) = 12) (hB : s (Y 1 (Y 1 U)) = 4) :
    False := by
  obtain ⟨-, -, h8, -, -, -, -⟩ := depth_two_even_forced N₀ s ε x X Y Λ W (X 1 U) hW hq hdet hs
    hε h7 hx hends hlam hprod hlink hP hA' hA
  obtain ⟨d1, -, -⟩ := gap_link_depth N₀ s ε x X Y Λ W hW hq hdet hs hε hprod hlink U hU hP hQ 1
    (by norm_num) [0] (by simp)
  simp only [xDesc] at d1
  rw [h8] at d1
  obtain ⟨-, -, -, -, -, hlo, -, -, -, gB⟩ :=
    even_demand_defect N₀ s ε x X Y Λ W (Y 1 U) hW hq hdet hs hε h7 hx hends hlam hprod hlink
  rw [hB] at hlo gB
  have h4X : (4 : ℤ) ∣ s (X 0 (Y 1 (Y 1 U))) := by omega
  have h4Y : (4 : ℤ) ∣ s (Y 0 (Y 1 (Y 1 U))) := (gB 4).1 dvd_rfl h4X
  have pX := hs (X 0 (Y 1 (Y 1 U)))
  have pY := hs (Y 0 (Y 1 (Y 1 U)))
  obtain ⟨a, ha⟩ := h4X
  obtain ⟨b, hb⟩ := h4Y
  rw [ha, hb] at hlo
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  nlinarith

end ZarembaSeven

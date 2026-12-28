import ZarembaSeven.PureNameMinimal
import ZarembaSeven.CarriedBitsFrom
import ZarembaSeven.ThreeFactorValuation

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Words at every level end inside the window of the empty pure name.

The upper right entry of `mat w` is the continuant of `w` without its last letter, so `b / q` is
the reversed value of `w`. A shaped list ends with a letter from two to four, or with a letter
from one to three followed by a one, and its reversed value lies in `[1/5, 4/5]`
(`shaped_reverse_window`). A word with letters from one to five and denominator `s 7 ^ n`,
`7 ∤ s`, `n ≥ 1`, has `q ≤ 6 b` and `7 b ≤ 6 q` (`letters_ends`). So a binary fold system
whose words are such lists at every level `n ≥ N₀` meets the end conditions of
`pure_name_empty_prod` at every level and has no name of cofactor one
(`shaped_levels_empty`, `letters_levels_empty`); a family with the hypotheses of
`carried_levels_bits_from` likewise (`family_shaped_empty`, `family_letters_empty`). -/

/-- The reversed value of a shaped list lies in `[1/5, 4/5]`: `q ≤ 5 b` and `5 b ≤ 4 q`. -/
theorem shaped_reverse_window {w : List ℕ} (h : oddOrb_shapedList w) :
    (mat w).q ≤ 5 * (mat w).b ∧ 5 * (mat w).b ≤ 4 * (mat w).q := by
  obtain ⟨t, -, he, lw⟩ := h
  have ht : ∀ e : List ℕ, Letters (t ++ e) → Pos t := fun e l y hy =>
    (l y (List.mem_append_left _ hy)).1
  rcases he with ⟨k, hk1, hk3, rfl⟩ | ⟨c, hc1, hc3, rfl⟩
  · obtain ⟨hB0, hBQ⟩ := b_le_q t (ht _ lw)
    have hk1' : (1 : ℤ) ≤ k := by exact_mod_cast hk1
    have hk3' : (k : ℤ) ≤ 3 := by exact_mod_cast hk3
    have hQ : 0 ≤ (mat t).q := le_trans hB0 hBQ
    rw [mat_append]
    simp only [mat, mul]
    push_cast
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 hk3') hQ]
    · nlinarith [mul_nonneg (sub_nonneg.2 hk1') hQ]
  · obtain ⟨hB0, hBQ⟩ := b_le_q t (ht _ lw)
    have hc1' : (1 : ℤ) ≤ c := by exact_mod_cast hc1
    have hc3' : (c : ℤ) ≤ 3 := by exact_mod_cast hc3
    have hQ : 0 ≤ (mat t).q := le_trans hB0 hBQ
    rw [mat_append]
    simp only [mat, mul]
    push_cast
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 hc1') hQ]
    · nlinarith [mul_nonneg (sub_nonneg.2 hc3') hQ]

/-- A shaped list meets the end conditions `q ≤ 6 b` and `7 b ≤ 6 q`. -/
theorem shaped_ends {w : List ℕ} (h : oddOrb_shapedList w) :
    (mat w).q ≤ 6 * (mat w).b ∧ 7 * (mat w).b ≤ 6 * (mat w).q := by
  obtain ⟨h1, h2⟩ := shaped_reverse_window h
  obtain ⟨_, -, -, lw⟩ := h
  obtain ⟨hb0, hbq⟩ := b_le_q w (fun y hy => (lw y hy).1)
  constructor <;> linarith

/-- A word with letters from one to five and denominator `s 7 ^ n`, `s > 0` prime to seven,
`n ≥ 1`, meets the end conditions `q ≤ 6 b` and `7 b ≤ 6 q`. -/
theorem letters_ends {w : List ℕ} (hw : Letters w) (s : ℤ) (n : ℕ) (hs : 0 < s)
    (h7 : IsCoprime s 7) (hn : 1 ≤ n) (hq : (mat w).q = s * 7 ^ n) :
    (mat w).q ≤ 6 * (mat w).b ∧ 7 * (mat w).b ≤ 6 * (mat w).q := by
  have hsn : ((s.natAbs : ℕ) : ℤ) = s := Int.natAbs_of_nonneg hs.le
  have hns : ¬ 7 ∣ s.natAbs := by
    intro hd
    apply seven_not_dvd_of_coprime h7
    rw [← hsn]
    exact_mod_cast hd
  have hden : den w = s.natAbs * 7 ^ n := by
    have e := (mat_den w).1
    rw [hq, ← hsn] at e
    exact_mod_cast e.symm
  obtain ⟨-, -, h1, h2, -⟩ := half_facts w hw s.natAbs n hns hn hden
  exact ⟨h1, h2⟩

/-- A binary fold system with denominators `s U 7 ^ n`, determinants `± 1`, cofactors prime to
seven and connectors from one to five whose words at every level `n ≥ N₀` are matrices of
shaped lists has no name of cofactor one. -/
theorem shaped_levels_empty {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, Mat.det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hsh : ∀ n, N₀ ≤ n → ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W n U)
    (star : ι) (h1 : s star = 1) : False := by
  refine pure_name_empty_prod N₀ s ε x X Y W hW hq hdet hs hε h7 hx (fun n hn U => ?_)
    (hsh N₀ le_rfl) star h1
  obtain ⟨w, hw, e⟩ := hsh n hn U
  rw [← e]
  exact shaped_ends hw

/-- The same with words of letters from one to five at every level `n ≥ N₀ ≥ 1` and shaped
lists at the level `N₀` only. -/
theorem letters_levels_empty {ι : Type*} (N₀ : ℕ) (hN₀ : 1 ≤ N₀) (s ε : ι → ℤ)
    (x : ℕ → ι → ℤ) (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, Mat.det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U)
    (hlet : ∀ n, N₀ ≤ n → ∀ U, ∃ w, Letters w ∧ mat w = W n U)
    (star : ι) (h1 : s star = 1) : False := by
  refine pure_name_empty_prod N₀ s ε x X Y W hW hq hdet hs hε h7 hx (fun n hn U => ?_)
    h0 star h1
  obtain ⟨w, hw, e⟩ := hlet n hn U
  have hqw : (mat w).q = s U * 7 ^ n := by rw [e]; exact hq n hn U
  rw [← e]
  exact letters_ends hw (s U) n (hs U) (h7 U) (le_trans hN₀ hn) hqw

/-- A family with the hypotheses of `carried_levels_bits_from`, signs `± 1`, cofactors prime
to seven and connectors from one to five whose words at every level `n ≥ N₀` are matrices of
shaped lists has no name of cofactor one. -/
theorem family_shaped_empty {ι : Type*} (N₀ : ℕ) (hN₀ : 1 ≤ N₀) (s ε : ι → ℤ)
    (x : ℕ → ι → ℤ) (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hs : ∀ U, 0 < s U) (hε : ∀ β, β < 2 → ∀ U, ε U = ε (X β U) * ε (Y β U))
    (hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hkap : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X γ B) * ε (X γ A) * s (Y γ A) - s A * s (X γ A) * ε (X γ B) * s (Y γ B)) = 0)
    (hclosed : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ → (X γ A, X γ B, n, m) ∈ Λ)
    (hbq : ∀ n, N₀ ≤ n → n < 4 * N₀ → ∀ U, (W n U).q = s U * 7 ^ n)
    (hbdet : ∀ n, N₀ ≤ n → n < 2 * N₀ → ∀ U, det (W n U) = ε U)
    (hblink : ∀ n, N₀ ≤ n → n < 2 * N₀ → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (hsign : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hsh : ∀ n, N₀ ≤ n → ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W n U)
    (star : ι) (h1 : s star = 1) : False := by
  have L := carried_levels_bits_from N₀ hN₀ s ε x X Y Λ W hW hs hε hlam hprod hkap hclosed
    hbq hbdet hblink
  exact shaped_levels_empty N₀ s ε x X Y W hW (fun n hn => (L n hn).1)
    (fun n hn => (L n hn).2.1) hs hsign h7 hx hsh star h1

/-- A family with the hypotheses of `carried_levels_bits_from`, signs `± 1`, cofactors prime
to seven, connectors from one to five and shaped base words at `N₀` whose words at every level
`n ≥ N₀` have letters from one to five has no name of cofactor one. -/
theorem family_letters_empty {ι : Type*} (N₀ : ℕ) (hN₀ : 1 ≤ N₀) (s ε : ι → ℤ)
    (x : ℕ → ι → ℤ) (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hs : ∀ U, 0 < s U) (hε : ∀ β, β < 2 → ∀ U, ε U = ε (X β U) * ε (Y β U))
    (hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hkap : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X γ B) * ε (X γ A) * s (Y γ A) - s A * s (X γ A) * ε (X γ B) * s (Y γ B)) = 0)
    (hclosed : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ → (X γ A, X γ B, n, m) ∈ Λ)
    (hbq : ∀ n, N₀ ≤ n → n < 4 * N₀ → ∀ U, (W n U).q = s U * 7 ^ n)
    (hbdet : ∀ n, N₀ ≤ n → n < 2 * N₀ → ∀ U, det (W n U) = ε U)
    (hblink : ∀ n, N₀ ≤ n → n < 2 * N₀ → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (hsign : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U)
    (hlet : ∀ n, N₀ ≤ n → ∀ U, ∃ w, Letters w ∧ mat w = W n U)
    (star : ι) (h1 : s star = 1) : False := by
  have L := carried_levels_bits_from N₀ hN₀ s ε x X Y Λ W hW hs hε hlam hprod hkap hclosed
    hbq hbdet hblink
  exact letters_levels_empty N₀ hN₀ s ε x X Y W hW (fun n hn => (L n hn).1)
    (fun n hn => (L n hn).2.1) hs hsign h7 hx h0 hlet star h1

end ZarembaSeven

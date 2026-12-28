import ZarembaSeven.BandFourNear

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The seven-adic content of a near cut, and Thue's lemma at `7 ^ 4`.

* `tail_of_head`: for coprime `h₁`, `h₂`, from `N ∣ h₁ t₁ + h₂ t₂` and `N ∣ α h₁ + β h₂`
  follows `N ∣ β t₁ - α t₂`.
* `cut_head_coprime`: the continuants `q_{W₁ ++ [k]}` and `q_{W₁}` are coprime.
* `cut_tail_of_head`: for `W = W₁ ++ k :: W₂` with `N ∣ q_W`, the head congruence
  `N ∣ α q_{W₁ ++ [k]} + β q_{W₁}` gives the tail congruence `N ∣ β q_{W₂} - α a_{W₂}`, so the
  tail equation of `band_four_near` carries no condition modulo `7 ^ 4` beyond the head.
* `thue_seven_four`: for all integers `X`, `Y` there are `(α, β) ≠ (0, 0)` with
  `|α|, |β| ≤ 49` and `7 ^ 4 ∣ α X + β Y` (pigeonhole of `50 ^ 2` pairs into `ZMod 2401`).
* `cut_congruence_small`: at every cut of every word of `7 ^ 9` both congruences of the near
  cut modulo `7 ^ 4` hold for one `(α, β) ≠ (0, 0)` with `|α|, |β| ≤ 49`.

Decide sites: none. -/

/-- The tail congruence of a head: for coprime `h₁`, `h₂`, `N ∣ h₁ t₁ + h₂ t₂` and
`N ∣ α h₁ + β h₂` give `N ∣ β t₁ - α t₂`. -/
theorem tail_of_head (N h₁ h₂ t₁ t₂ α β : ℤ) (hcop : IsCoprime h₁ h₂)
    (hht : N ∣ h₁ * t₁ + h₂ * t₂) (hhv : N ∣ α * h₁ + β * h₂) : N ∣ β * t₁ - α * t₂ := by
  obtain ⟨x, y, hxy⟩ := hcop
  obtain ⟨m₁, hm₁⟩ := hht
  obtain ⟨m₂, hm₂⟩ := hhv
  exact ⟨x * (m₁ * β - m₂ * t₂) + y * (m₂ * t₁ - m₁ * α), by
    linear_combination (-(β * t₁ - α * t₂)) * hxy + (x * β - y * α) * hm₁ +
      (y * t₁ - x * t₂) * hm₂⟩

/-- The two continuants of a cut are coprime: `q_{W₁ ++ [k]}` and `q_{W₁}`. -/
theorem cut_head_coprime (w₁ : List ℕ) (k : ℕ) :
    IsCoprime (mat (w₁ ++ [k])).q (mat w₁).q := by
  obtain ⟨hb, -⟩ := mat_snoc_right w₁ k
  rw [← hb]
  rcases det_mat_unit (w₁ ++ [k]) with h | h <;> simp only [det] at h
  · exact ⟨(mat (w₁ ++ [k])).s, -(mat (w₁ ++ [k])).a, by linarith⟩
  · exact ⟨-(mat (w₁ ++ [k])).s, (mat (w₁ ++ [k])).a, by linarith⟩

/-- The tail congruence of a cut: for `W = W₁ ++ k :: W₂` with `N ∣ q_W`, the head congruence
`N ∣ α q_{W₁ ++ [k]} + β q_{W₁}` gives `N ∣ β q_{W₂} - α a_{W₂}`. -/
theorem cut_tail_of_head (w₁ : List ℕ) (k : ℕ) (w₂ : List ℕ) (N α β : ℤ)
    (hN : N ∣ (mat (w₁ ++ k :: w₂)).q)
    (hhv : N ∣ α * (mat (w₁ ++ [k])).q + β * (mat w₁).q) :
    N ∣ β * (mat w₂).q - α * (mat w₂).a := by
  have he : w₁ ++ k :: w₂ = (w₁ ++ [k]) ++ w₂ := by simp
  have hq : (mat (w₁ ++ k :: w₂)).q =
      (mat (w₁ ++ [k])).q * (mat w₂).q + (mat (w₁ ++ [k])).b * (mat w₂).a := by
    rw [he, mat_append]
    rfl
  obtain ⟨hb, -⟩ := mat_snoc_right w₁ k
  rw [hq, hb] at hN
  exact tail_of_head N _ _ _ _ α β (cut_head_coprime w₁ k) hN hhv

/-- Thue's lemma at `7 ^ 4`: for all integers `X`, `Y` there are `(α, β) ≠ (0, 0)` with
`|α| ≤ 49`, `|β| ≤ 49` and `7 ^ 4 ∣ α X + β Y`. -/
theorem thue_seven_four (X Y : ℤ) :
    ∃ α β : ℤ, (α ≠ 0 ∨ β ≠ 0) ∧ |α| ≤ 49 ∧ |β| ≤ 49 ∧ (7 : ℤ) ^ 4 ∣ α * X + β * Y := by
  have hcard : Fintype.card (ZMod 2401) < Fintype.card (Fin 50 × Fin 50) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    norm_num
  obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun ij : Fin 50 × Fin 50 =>
      ((((ij.1 : ℕ) : ℤ) * X + ((ij.2 : ℕ) : ℤ) * Y : ℤ) : ZMod 2401)) hcard
  have hi1 := i.1.isLt
  have hi2 := i.2.isLt
  have hj1 := j.1.isLt
  have hj2 := j.2.isLt
  refine ⟨((i.1 : ℕ) : ℤ) - ((j.1 : ℕ) : ℤ), ((i.2 : ℕ) : ℤ) - ((j.2 : ℕ) : ℤ), ?_, ?_, ?_, ?_⟩
  · by_cases h1 : (i.1 : ℕ) = (j.1 : ℕ)
    · right
      intro h2
      apply hne
      exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
    · left
      omega
  · rw [abs_le]
    constructor <;> omega
  · rw [abs_le]
    constructor <;> omega
  · have h := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2401).1 hij
    have e : (((i.1 : ℕ) : ℤ) - ((j.1 : ℕ) : ℤ)) * X + (((i.2 : ℕ) : ℤ) - ((j.2 : ℕ) : ℤ)) * Y =
        -((((j.1 : ℕ) : ℤ) * X + ((j.2 : ℕ) : ℤ) * Y) -
          (((i.1 : ℕ) : ℤ) * X + ((i.2 : ℕ) : ℤ) * Y)) := by ring
    have h7 : (7 : ℤ) ^ 4 = ((2401 : ℕ) : ℤ) := by norm_num
    rw [e, dvd_neg, h7]
    exact h

/-- At every cut of every word of `7 ^ 9` the two congruences of the near cut modulo `7 ^ 4`
hold for one `(α, β) ≠ (0, 0)` with `|α|, |β| ≤ 49`: `7 ^ 4 ∣ α q_{W₁ ++ [k]} + β q_{W₁}` and
`7 ^ 4 ∣ β q_{W₂} - α a_{W₂}`. -/
theorem cut_congruence_small (w₁ : List ℕ) (k : ℕ) (w₂ : List ℕ)
    (hqw : (mat (w₁ ++ k :: w₂)).q = 7 ^ 9) :
    ∃ α β : ℤ, (α ≠ 0 ∨ β ≠ 0) ∧ |α| ≤ 49 ∧ |β| ≤ 49 ∧
      (7 : ℤ) ^ 4 ∣ α * (mat (w₁ ++ [k])).q + β * (mat w₁).q ∧
      (7 : ℤ) ^ 4 ∣ β * (mat w₂).q - α * (mat w₂).a := by
  obtain ⟨α, β, h0, hα, hβ, hd⟩ := thue_seven_four (mat (w₁ ++ [k])).q (mat w₁).q
  have hN : (7 : ℤ) ^ 4 ∣ (mat (w₁ ++ k :: w₂)).q := by
    rw [hqw]
    exact ⟨7 ^ 5, by norm_num⟩
  exact ⟨α, β, h0, hα, hβ, hd, cut_tail_of_head w₁ k w₂ (7 ^ 4) α β hN hd⟩

end ZarembaSeven

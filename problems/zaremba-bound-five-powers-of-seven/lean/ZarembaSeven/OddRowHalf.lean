import ZarembaSeven.PureDemand

set_option autoImplicit false

namespace ZarembaSeven

/-! The odd row of a half link.

If the odd production of a name `V` has the link value `± 1/2`, i.e.
`2 |7 s_V - x s_X s_Y| = s_X s_Y` with `X = X 1 V`, `Y = Y 1 V`, then
`14 s_V = (2 x ± 1) s_X s_Y`; seven is prime to `s_X s_Y`, so it divides `2 x ± 1`, which for
`1 ≤ x ≤ 5` forces `x = 3` or `x = 4` and then `s_X s_Y = 2 s_V`. -/

/-- (`odd_row_half`) A link of value `± 1/2` at the odd production of `V` forces the connector
`3` or `4` and the cofactor product `2 s_V`. -/
theorem odd_row_half {ι : Type*} (s : ι → ℤ) (x : ℕ → ι → ℤ) (X Y : ℕ → ι → ι) (V : ι)
    (_hpX : 0 < s (X 1 V)) (_hpY : 0 < s (Y 1 V)) (h7X : IsCoprime (s (X 1 V)) 7)
    (h7Y : IsCoprime (s (Y 1 V)) 7) (hx1 : 1 ≤ x 1 V) (hx5 : x 1 V ≤ 5)
    (hP : 2 * |7 * s V - x 1 V * s (X 1 V) * s (Y 1 V)| = s (X 1 V) * s (Y 1 V)) :
    s (X 1 V) * s (Y 1 V) = 2 * s V ∧ (x 1 V = 3 ∨ x 1 V = 4) := by
  have h7 : IsCoprime (7 : ℤ) (s (X 1 V) * s (Y 1 V)) := (h7X.mul_left h7Y).symm
  rw [mul_assoc (x 1 V)] at hP
  generalize s (X 1 V) * s (Y 1 V) = m at hP h7 ⊢
  generalize x 1 V = c at hP hx1 hx5 ⊢
  generalize s V = t at hP ⊢
  rcases abs_choice (7 * t - c * m) with h | h <;> rw [h] at hP
  · have hd : (7 : ℤ) ∣ (2 * c + 1) * m := ⟨2 * t, by linear_combination -1 * hP⟩
    obtain ⟨k, hk⟩ := h7.dvd_of_dvd_mul_right hd
    have hc : c = 3 := by omega
    subst hc
    exact ⟨by omega, Or.inl rfl⟩
  · have hd : (7 : ℤ) ∣ (2 * c - 1) * m := ⟨2 * t, by linear_combination hP⟩
    obtain ⟨k, hk⟩ := h7.dvd_of_dvd_mul_right hd
    have hc : c = 4 := by omega
    subst hc
    exact ⟨by omega, Or.inr rfl⟩

end ZarembaSeven

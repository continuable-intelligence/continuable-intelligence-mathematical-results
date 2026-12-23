import ZarembaSeven.CarryVanish

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The valuation law of a production with three factors.

A production with three factors joins three matrices by two connectors,
M₁ [[x, e], [1, 0]] M₂ [[y, f], [1, 0]] M₃ (each Mᵢ may stand for a transpose, which keeps the
upper left entry and the determinant). Modulo seven a matrix of determinant ± 1 whose upper left
entry is divisible by seven has units off the diagonal, so the upper left entry of the product
with upper left entries sᵢ 7^(kᵢ) is congruent, modulo 7^(min k + 1), to the sum of
T₁ = e f q₁ a₂ a₃, T₂ = f b₁ q₂ a₃ and T₃ = b₁ b₂ q₃, of 7-adic valuations exactly k₁, k₂, k₃.

* `triple_q_entry`: the upper left entry of the product as a polynomial in the entries;
* `triple_least_left`, `triple_least_mid`, `triple_least_right`: a strictly least exponent kᵢ
  is the 7-adic valuation of that entry;
* `triple_least_twice` (first law of the class): if 7^(k + 1) divides the upper left entry, k
  being the least exponent, then the least exponent is attained by at least two factors.

With two factors the same reading is the fold valuation law (`fold_valuation_left`): the two
exponents agree. Decide sites: none. -/

/-- The upper left entry of a product of three matrices joined by two connectors. -/
theorem triple_q_entry (M₁ M₂ M₃ : Mat) (x e y f : ℤ) :
    (mul (mul (mul (mul M₁ (junction x e)) M₂) (junction y f)) M₃).q =
      ((M₁.q * x + M₁.b) * M₂.q + M₁.q * e * M₂.a) * y * M₃.q +
        ((M₁.q * x + M₁.b) * M₂.b + M₁.q * e * M₂.s) * M₃.q +
        ((M₁.q * x + M₁.b) * M₂.q + M₁.q * e * M₂.a) * f * M₃.a := by
  simp only [Mat.mul, junction]
  ring

/-- Seven is a prime of the integers. -/
theorem int_prime_seven : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

/-- An integer prime to seven is not divisible by seven. -/
theorem seven_not_dvd_of_coprime {s : ℤ} (h : IsCoprime s 7) : ¬ (7 : ℤ) ∣ s := by
  intro hd
  have hu : IsUnit (7 : ℤ) := h.isUnit_of_dvd' hd (dvd_refl 7)
  rcases Int.isUnit_iff.mp hu with h | h <;> norm_num at h

/-- A sign ± 1 is not divisible by seven. -/
theorem seven_not_dvd_sign {e : ℤ} (he : e = 1 ∨ e = -1) : ¬ (7 : ℤ) ∣ e := by
  rcases he with rfl | rfl <;> omega

/-- The leading term: if `z = 7^k T + R` with `7^(k + 1) ∣ R` and `7^(k + 1) ∣ z`, then
`7 ∣ T`. -/
theorem seven_dvd_of_lead (k : ℕ) (T R z : ℤ) (hz : z = 7 ^ k * T + R)
    (hR : (7 : ℤ) ^ (k + 1) ∣ R) (hd : (7 : ℤ) ^ (k + 1) ∣ z) : (7 : ℤ) ∣ T := by
  have h1 : (7 : ℤ) ^ (k + 1) ∣ 7 ^ k * T := by
    have h := dvd_sub hd hR
    rwa [hz, add_sub_cancel_right] at h
  rw [pow_succ] at h1
  exact (mul_dvd_mul_iff_left (pow_ne_zero k (by norm_num))).mp h1

/-- (Least exponent on the left) If `k₁ < k₂` and `k₁ < k₃`, the 7-adic valuation of the upper
left entry of `M₁ [[x, e], [1, 0]] M₂ [[y, f], [1, 0]] M₃` is `k₁`. -/
theorem triple_least_left (M₁ M₂ M₃ : Mat) (x e y f s₁ s₂ s₃ e₂ e₃ : ℤ) (k₁ k₂ k₃ : ℕ)
    (h₁ : M₁.q = s₁ * 7 ^ k₁) (h₂ : M₂.q = s₂ * 7 ^ k₂) (h₃ : M₃.q = s₃ * 7 ^ k₃)
    (d₂ : Mat.det M₂ = e₂) (he₂ : e₂ = 1 ∨ e₂ = -1) (d₃ : Mat.det M₃ = e₃)
    (he₃ : e₃ = 1 ∨ e₃ = -1) (c₁ : IsCoprime s₁ 7) (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1)
    (hlt₂ : k₁ < k₂) (hlt₃ : k₁ < k₃) :
    ¬ (7 : ℤ) ^ (k₁ + 1) ∣
      (mul (mul (mul (mul M₁ (junction x e)) M₂) (junction y f)) M₃).q := by
  intro hd
  have hq₂ : (7 : ℤ) ^ (k₁ + 1) ∣ M₂.q := by rw [h₂]; exact (pow_dvd_pow 7 hlt₂).mul_left _
  have hq₃ : (7 : ℤ) ^ (k₁ + 1) ∣ M₃.q := by rw [h₃]; exact (pow_dvd_pow 7 hlt₃).mul_left _
  have ha₂ : ¬ (7 : ℤ) ∣ M₂.a :=
    a_prime_seven_of_det d₂ he₂ ((dvd_pow_self (7 : ℤ) (Nat.succ_ne_zero k₁)).trans hq₂)
  have ha₃ : ¬ (7 : ℤ) ∣ M₃.a :=
    a_prime_seven_of_det d₃ he₃ ((dvd_pow_self (7 : ℤ) (Nat.succ_ne_zero k₁)).trans hq₃)
  have hz := triple_q_entry M₁ M₂ M₃ x e y f
  have hz' : (mul (mul (mul (mul M₁ (junction x e)) M₂) (junction y f)) M₃).q =
      7 ^ k₁ * (e * f * s₁ * M₂.a * M₃.a) +
        (((M₁.q * x + M₁.b) * M₂.q + M₁.q * e * M₂.a) * y * M₃.q +
          ((M₁.q * x + M₁.b) * M₂.b + M₁.q * e * M₂.s) * M₃.q +
          (M₁.q * x + M₁.b) * M₂.q * f * M₃.a) := by
    rw [hz]
    linear_combination (e * f * M₂.a * M₃.a) * h₁
  have hR : (7 : ℤ) ^ (k₁ + 1) ∣
      ((M₁.q * x + M₁.b) * M₂.q + M₁.q * e * M₂.a) * y * M₃.q +
        ((M₁.q * x + M₁.b) * M₂.b + M₁.q * e * M₂.s) * M₃.q +
        (M₁.q * x + M₁.b) * M₂.q * f * M₃.a :=
    dvd_add (dvd_add (dvd_mul_of_dvd_right hq₃ _) (dvd_mul_of_dvd_right hq₃ _))
      (((dvd_mul_of_dvd_right hq₂ _).mul_right f).mul_right _)
  have h7 := seven_dvd_of_lead k₁ _ _ _ hz' hR hd
  rcases int_prime_seven.dvd_or_dvd h7 with h | h
  · rcases int_prime_seven.dvd_or_dvd h with h | h
    · rcases int_prime_seven.dvd_or_dvd h with h | h
      · rcases int_prime_seven.dvd_or_dvd h with h | h
        · exact seven_not_dvd_sign he h
        · exact seven_not_dvd_sign hf h
      · exact seven_not_dvd_of_coprime c₁ h
    · exact ha₂ h
  · exact ha₃ h

/-- (Least exponent in the middle) If `k₂ < k₁` and `k₂ < k₃`, the 7-adic valuation of the upper
left entry of `M₁ [[x, e], [1, 0]] M₂ [[y, f], [1, 0]] M₃` is `k₂`. -/
theorem triple_least_mid (M₁ M₂ M₃ : Mat) (x e y f s₁ s₂ s₃ e₁ e₃ : ℤ) (k₁ k₂ k₃ : ℕ)
    (h₁ : M₁.q = s₁ * 7 ^ k₁) (h₂ : M₂.q = s₂ * 7 ^ k₂) (h₃ : M₃.q = s₃ * 7 ^ k₃)
    (d₁ : Mat.det M₁ = e₁) (he₁ : e₁ = 1 ∨ e₁ = -1) (d₃ : Mat.det M₃ = e₃)
    (he₃ : e₃ = 1 ∨ e₃ = -1) (c₂ : IsCoprime s₂ 7) (hf : f = 1 ∨ f = -1)
    (hlt₁ : k₂ < k₁) (hlt₃ : k₂ < k₃) :
    ¬ (7 : ℤ) ^ (k₂ + 1) ∣
      (mul (mul (mul (mul M₁ (junction x e)) M₂) (junction y f)) M₃).q := by
  intro hd
  have hq₁ : (7 : ℤ) ^ (k₂ + 1) ∣ M₁.q := by rw [h₁]; exact (pow_dvd_pow 7 hlt₁).mul_left _
  have hq₃ : (7 : ℤ) ^ (k₂ + 1) ∣ M₃.q := by rw [h₃]; exact (pow_dvd_pow 7 hlt₃).mul_left _
  have hb₁ : ¬ (7 : ℤ) ∣ M₁.b :=
    b_prime_seven_of_det d₁ he₁ ((dvd_pow_self (7 : ℤ) (Nat.succ_ne_zero k₂)).trans hq₁)
  have ha₃ : ¬ (7 : ℤ) ∣ M₃.a :=
    a_prime_seven_of_det d₃ he₃ ((dvd_pow_self (7 : ℤ) (Nat.succ_ne_zero k₂)).trans hq₃)
  have hz := triple_q_entry M₁ M₂ M₃ x e y f
  have hz' : (mul (mul (mul (mul M₁ (junction x e)) M₂) (junction y f)) M₃).q =
      7 ^ k₂ * (f * M₁.b * s₂ * M₃.a) +
        (((M₁.q * x + M₁.b) * M₂.q + M₁.q * e * M₂.a) * y * M₃.q +
          ((M₁.q * x + M₁.b) * M₂.b + M₁.q * e * M₂.s) * M₃.q +
          M₁.q * (x * M₂.q + e * M₂.a) * f * M₃.a) := by
    rw [hz]
    linear_combination (f * M₁.b * M₃.a) * h₂
  have hR : (7 : ℤ) ^ (k₂ + 1) ∣
      ((M₁.q * x + M₁.b) * M₂.q + M₁.q * e * M₂.a) * y * M₃.q +
        ((M₁.q * x + M₁.b) * M₂.b + M₁.q * e * M₂.s) * M₃.q +
        M₁.q * (x * M₂.q + e * M₂.a) * f * M₃.a :=
    dvd_add (dvd_add (dvd_mul_of_dvd_right hq₃ _) (dvd_mul_of_dvd_right hq₃ _))
      (((dvd_mul_of_dvd_left hq₁ _).mul_right f).mul_right _)
  have h7 := seven_dvd_of_lead k₂ _ _ _ hz' hR hd
  rcases int_prime_seven.dvd_or_dvd h7 with h | h
  · rcases int_prime_seven.dvd_or_dvd h with h | h
    · rcases int_prime_seven.dvd_or_dvd h with h | h
      · exact seven_not_dvd_sign hf h
      · exact hb₁ h
    · exact seven_not_dvd_of_coprime c₂ h
  · exact ha₃ h

/-- (Least exponent on the right) If `k₃ < k₁` and `k₃ < k₂`, the 7-adic valuation of the
upper left entry of `M₁ [[x, e], [1, 0]] M₂ [[y, f], [1, 0]] M₃` is `k₃`. -/
theorem triple_least_right (M₁ M₂ M₃ : Mat) (x e y f s₁ s₂ s₃ e₁ e₂ : ℤ) (k₁ k₂ k₃ : ℕ)
    (h₁ : M₁.q = s₁ * 7 ^ k₁) (h₂ : M₂.q = s₂ * 7 ^ k₂) (h₃ : M₃.q = s₃ * 7 ^ k₃)
    (d₁ : Mat.det M₁ = e₁) (he₁ : e₁ = 1 ∨ e₁ = -1) (d₂ : Mat.det M₂ = e₂)
    (he₂ : e₂ = 1 ∨ e₂ = -1) (c₃ : IsCoprime s₃ 7) (hlt₁ : k₃ < k₁) (hlt₂ : k₃ < k₂) :
    ¬ (7 : ℤ) ^ (k₃ + 1) ∣
      (mul (mul (mul (mul M₁ (junction x e)) M₂) (junction y f)) M₃).q := by
  intro hd
  have hq₁ : (7 : ℤ) ^ (k₃ + 1) ∣ M₁.q := by rw [h₁]; exact (pow_dvd_pow 7 hlt₁).mul_left _
  have hq₂ : (7 : ℤ) ^ (k₃ + 1) ∣ M₂.q := by rw [h₂]; exact (pow_dvd_pow 7 hlt₂).mul_left _
  have hb₁ : ¬ (7 : ℤ) ∣ M₁.b :=
    b_prime_seven_of_det d₁ he₁ ((dvd_pow_self (7 : ℤ) (Nat.succ_ne_zero k₃)).trans hq₁)
  have hb₂ : ¬ (7 : ℤ) ∣ M₂.b :=
    b_prime_seven_of_det d₂ he₂ ((dvd_pow_self (7 : ℤ) (Nat.succ_ne_zero k₃)).trans hq₂)
  have hz := triple_q_entry M₁ M₂ M₃ x e y f
  have hN : (7 : ℤ) ^ (k₃ + 1) ∣ (M₁.q * x + M₁.b) * M₂.q + M₁.q * e * M₂.a :=
    dvd_add (dvd_mul_of_dvd_right hq₂ _) ((dvd_mul_of_dvd_left hq₁ _).mul_right _)
  have hz' : (mul (mul (mul (mul M₁ (junction x e)) M₂) (junction y f)) M₃).q =
      7 ^ k₃ * (M₁.b * M₂.b * s₃) +
        (((M₁.q * x + M₁.b) * M₂.q + M₁.q * e * M₂.a) * y * M₃.q +
          M₁.q * (x * M₂.b + e * M₂.s) * M₃.q +
          ((M₁.q * x + M₁.b) * M₂.q + M₁.q * e * M₂.a) * f * M₃.a) := by
    rw [hz]
    linear_combination (M₁.b * M₂.b) * h₃
  have hR : (7 : ℤ) ^ (k₃ + 1) ∣
      ((M₁.q * x + M₁.b) * M₂.q + M₁.q * e * M₂.a) * y * M₃.q +
        M₁.q * (x * M₂.b + e * M₂.s) * M₃.q +
        ((M₁.q * x + M₁.b) * M₂.q + M₁.q * e * M₂.a) * f * M₃.a :=
    dvd_add (dvd_add ((hN.mul_right y).mul_right _) ((dvd_mul_of_dvd_left hq₁ _).mul_right _))
      ((hN.mul_right f).mul_right _)
  have h7 := seven_dvd_of_lead k₃ _ _ _ hz' hR hd
  rcases int_prime_seven.dvd_or_dvd h7 with h | h
  · rcases int_prime_seven.dvd_or_dvd h with h | h
    · exact hb₁ h
    · exact hb₂ h
  · exact seven_not_dvd_of_coprime c₃ h

/-- (First law of the productions with three factors) Let `Mᵢ.q = sᵢ 7^(kᵢ)` with `sᵢ` prime to
seven and `det Mᵢ = ± 1`, the connectors `[[x, e], [1, 0]]`, `[[y, f], [1, 0]]` with
`e, f = ± 1`, and `k` the least exponent. If `7^(k + 1)` divides the upper left entry of
`M₁ [[x, e], [1, 0]] M₂ [[y, f], [1, 0]] M₃`, the least exponent is attained by at least two of
the three factors. -/
theorem triple_least_twice (M₁ M₂ M₃ : Mat) (x e y f s₁ s₂ s₃ e₁ e₂ e₃ : ℤ) (k₁ k₂ k₃ k : ℕ)
    (h₁ : M₁.q = s₁ * 7 ^ k₁) (h₂ : M₂.q = s₂ * 7 ^ k₂) (h₃ : M₃.q = s₃ * 7 ^ k₃)
    (d₁ : Mat.det M₁ = e₁) (d₂ : Mat.det M₂ = e₂) (d₃ : Mat.det M₃ = e₃)
    (he₁ : e₁ = 1 ∨ e₁ = -1) (he₂ : e₂ = 1 ∨ e₂ = -1) (he₃ : e₃ = 1 ∨ e₃ = -1)
    (c₁ : IsCoprime s₁ 7) (c₂ : IsCoprime s₂ 7) (c₃ : IsCoprime s₃ 7)
    (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1)
    (hk : k = k₁ ∨ k = k₂ ∨ k = k₃) (hle₁ : k ≤ k₁) (hle₂ : k ≤ k₂) (hle₃ : k ≤ k₃)
    (hd : (7 : ℤ) ^ (k + 1) ∣
      (mul (mul (mul (mul M₁ (junction x e)) M₂) (junction y f)) M₃).q) :
    (k = k₁ ∧ k = k₂) ∨ (k = k₁ ∧ k = k₃) ∨ (k = k₂ ∧ k = k₃) := by
  by_contra hne
  rcases hk with rfl | rfl | rfl
  · exact triple_least_left M₁ M₂ M₃ x e y f s₁ s₂ s₃ e₂ e₃ _ _ _ h₁ h₂ h₃ d₂ he₂ d₃ he₃ c₁
      he hf (by omega) (by omega) hd
  · exact triple_least_mid M₁ M₂ M₃ x e y f s₁ s₂ s₃ e₁ e₃ _ _ _ h₁ h₂ h₃ d₁ he₁ d₃ he₃ c₂
      hf (by omega) (by omega) hd
  · exact triple_least_right M₁ M₂ M₃ x e y f s₁ s₂ s₃ e₁ e₂ _ _ _ h₁ h₂ h₃ d₁ he₁ d₂ he₂ c₃
      (by omega) (by omega) hd

end ZarembaSeven

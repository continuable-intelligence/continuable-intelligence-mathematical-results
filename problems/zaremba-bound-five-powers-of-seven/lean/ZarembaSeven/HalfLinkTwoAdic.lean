import ZarembaSeven.PureDemand

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The two-adic law of a half link.

Two matrices of determinant `± 1` with denominators `s_A 7 ^ n`, `s_B 7 ^ n` that carry a link of
value `± 1/2` (`c₁ = ± 2 c₂` in the link identity) cannot have cofactors of a common `2`-adic
valuation `0` or `1`: at valuation `0` the two sides of the link identity differ in parity, and
at valuation `1` the numerators are odd (determinant `± 1`, even denominator) and the identity
divided by `4` again equates an even and an odd number. -/

/-- (`half_link_two_adic`) A link of value `± 1/2` between two words of determinant `± 1` and
denominators `s_A 7 ^ n`, `s_B 7 ^ n`: the cofactors have different `2`-adic valuations, or
both are divisible by `4`. -/
theorem half_link_two_adic (n : ℕ) (MA MB : Mat) (sA sB c₁ c₂ : ℤ) (hA : 0 < sA) (hB : 0 < sB)
    (hqA : MA.q = sA * 7 ^ n) (hqB : MB.q = sB * 7 ^ n)
    (hdA : det MA = 1 ∨ det MA = -1) (hdB : det MB = 1 ∨ det MB = -1)
    (hl : c₁ * (sB * MA.a - sA * MB.a) = c₂ * sA * sB * 7 ^ n)
    (hc : c₁ = 2 * c₂ ∨ c₁ = -2 * c₂) (hc₁ : c₁ ≠ 0) :
    padicValInt 2 sA ≠ padicValInt 2 sB ∨ (4 ∣ sA ∧ 4 ∣ sB) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc₂ : c₂ ≠ 0 := by
    rintro rfl
    rcases hc with h | h <;> simp [h] at hc₁
  have key : 2 * (sB * MA.a - sA * MB.a) = sA * sB * 7 ^ n ∨
      2 * (sB * MA.a - sA * MB.a) = -(sA * sB * 7 ^ n) := by
    rcases hc with rfl | rfl
    · left
      apply mul_left_cancel₀ hc₂
      linear_combination hl
    · right
      apply mul_left_cancel₀ hc₂
      linear_combination -1 * hl
  have dv : ∀ (z : ℤ) (k : ℕ), z ≠ 0 → ((2 : ℤ) ^ k ∣ z ↔ k ≤ padicValInt 2 z) := by
    intro z k hz
    have h := padicValInt_dvd_iff (p := 2) k z
    simp only [Nat.cast_ofNat] at h
    rw [h]
    simp [hz]
  have h7 : Odd ((7 : ℤ) ^ n) := Odd.pow ⟨3, by norm_num⟩
  have parity : ∀ u w : ℤ, Odd w → (u = w ∨ u = -w) → ¬ Even u := by
    intro u w hw h he
    rcases h with rfl | rfl
    · exact (Int.not_even_iff_odd.2 hw) he
    · exact (Int.not_even_iff_odd.2 hw) (even_neg.1 he)
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hv, h4⟩ := hcon
  rw [not_not] at hv
  rcases Nat.lt_or_ge (padicValInt 2 sA) 2 with hlt | hge
  · rcases Nat.lt_or_ge (padicValInt 2 sA) 1 with h0 | h1
    · -- common valuation 0: both cofactors odd
      have oA : Odd sA := by
        rw [← Int.not_even_iff_odd, even_iff_two_dvd]
        intro h
        have := (dv sA 1 hA.ne').1 (by simpa using h)
        omega
      have oB : Odd sB := by
        rw [← Int.not_even_iff_odd, even_iff_two_dvd]
        intro h
        have := (dv sB 1 hB.ne').1 (by simpa using h)
        omega
      exact parity _ _ ((oA.mul oB).mul h7) key (even_two_mul _)
    · -- common valuation 1: cofactors twice odd numbers, numerators odd
      obtain ⟨A', rfl⟩ : (2 : ℤ) ∣ sA := by simpa using (dv sA 1 hA.ne').2 (by omega)
      obtain ⟨B', rfl⟩ : (2 : ℤ) ∣ sB := by simpa using (dv sB 1 hB.ne').2 (by omega)
      have odd_half : ∀ z : ℤ, 0 < 2 * z → padicValInt 2 (2 * z) < 2 → Odd z := by
        intro z hz hv2
        rw [← Int.not_even_iff_odd]
        rintro ⟨k, hk⟩
        have : (2 : ℤ) ^ 2 ∣ 2 * z := ⟨k, by rw [hk]; ring⟩
        have := (dv _ 2 hz.ne').1 this
        omega
      have oA' : Odd A' := odd_half A' hA hlt
      have oB' : Odd B' := odd_half B' hB (hv ▸ hlt)
      have odd_num : ∀ (M : Mat) (z : ℤ), (det M = 1 ∨ det M = -1) → M.q = 2 * z * 7 ^ n →
          Odd M.a := by
        intro M z hd hq
        obtain ⟨u, w, h⟩ := isCoprime_a_cofactor M (2 * z) n hd hq
        rw [← Int.not_even_iff_odd]
        rintro ⟨k, hk⟩
        have h2 : (2 : ℤ) ∣ 1 := by
          rw [← h, hk]
          exact ⟨u * k + w * z, by ring⟩
        norm_num at h2
      have oa := odd_num MA A' hdA hqA
      have ob := odd_num MB B' hdB hqB
      have key' : B' * MA.a - A' * MB.a = A' * B' * 7 ^ n ∨
          B' * MA.a - A' * MB.a = -(A' * B' * 7 ^ n) := by
        rcases key with k | k
        · left
          apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
          linear_combination k
        · right
          apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
          linear_combination k
      exact parity _ _ ((oA'.mul oB').mul h7) key' ((oB'.mul oa).sub_odd (oA'.mul ob))
  · -- common valuation at least 2: both cofactors divisible by 4
    have a4 : (4 : ℤ) ∣ sA := by simpa using (dv sA 2 hA.ne').2 hge
    have b4 : (4 : ℤ) ∣ sB := by simpa using (dv sB 2 hB.ne').2 (hv ▸ hge)
    exact h4 ⟨a4, b4⟩

end ZarembaSeven

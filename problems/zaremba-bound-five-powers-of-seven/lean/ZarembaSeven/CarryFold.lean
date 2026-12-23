import ZarembaSeven.PureNameMinimal

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The first law of the carry class.

The carry class replaces the binary production of the carried form by a production with a
carry ρ β U: W (2 n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W (n - ρ β U) (Y β U)), so
that its q-law reads 7^(β + ρ) s U = s X s Y (x + ψ_X - ψ_Y); the binary class is ρ = 0.

* carry_fold_core: the fold equations of one production and of the productions of its two halves
  give the defect H' := s Q s B2 s A1 ε B1 7^ρ1 - s P s B1 s A2 ε B2 7^(ρ + ρ2) as 7^(k + γ)
  times an integer, k the level of the X-child of P;
* carry_balance: in a system of the class with denominators s U 7^n and determinants ε U at
  every level n ≥ N₀, H' = 0 at every production (U, β) and digits γ, γ' with
  γ + 2 e = ρ β U + γ';
* pow_seven_split, carry_balance_split: with cofactors prime to seven and signs ± 1 this is the
  carry balance ρ γ (X β U) = ρ β U + ρ γ' (Y β U) and the mixed hlam.

Decide sites: none. -/

/-- (Carried fold identity) The defect of the mixed hlam of a carried production is 7^(k + γ)
times an integer. -/
theorem carry_fold_core (MP MQ MA1 MB1 MA2 MB2 : Mat)
    (x xP xQ sU sP sQ sA1 sB1 sA2 sB2 eB1 eB2 : ℤ) (n n2 k k1 k' k2 ρ ρ1 ρ2 β γ e : ℕ)
    (e0 : x * MP.q * MQ.q + MP.b * MQ.q + (-1) * MP.q * MQ.b = sU * 7 ^ (2 * n + β))
    (hP : MP = junctionMat MA1 xP (-1) MB1) (hQ : MQ = junctionMat MA2 xQ (-1) MB2)
    (qP : MP.q = sP * 7 ^ n) (qQ : MQ.q = sQ * 7 ^ n2) (qA1 : MA1.q = sA1 * 7 ^ k)
    (qB1 : MB1.q = sB1 * 7 ^ k1) (qA2 : MA2.q = sA2 * 7 ^ k') (qB2 : MB2.q = sB2 * 7 ^ k2)
    (dB1 : Mat.det MB1 = eB1) (dB2 : Mat.det MB2 = eB2)
    (hn : n = n2 + ρ) (hk : k = k1 + ρ1) (hk' : k' = k2 + ρ2) (hnk : n = 2 * k + γ)
    (hke : k = k' + e) :
    sQ * sB2 * sA1 * eB1 * 7 ^ ρ1 - sP * sB1 * sA2 * eB2 * 7 ^ (ρ + ρ2) =
      7 ^ k * 7 ^ γ * (sP * sQ * (7 ^ ρ1 * sB2 * MB1.a - 7 ^ e * 7 ^ ρ2 * sB1 * MB2.a) -
        7 ^ k * (7 ^ β * 7 ^ ρ * sU - x * sP * sQ) * sB1 * sB2) := by
  simp only [Mat.det] at dB1 dB2
  have I1 : MB1.q * MP.b = MB1.a * MP.q - MA1.q * eB1 := by
    rw [hP, junctionMat_q, junctionMat_b]
    linear_combination (-MA1.q) * dB1
  have I2 : MB2.q * MQ.b = MB2.a * MQ.q - MA2.q * eB2 := by
    rw [hQ, junctionMat_q, junctionMat_b]
    linear_combination (-MA2.q) * dB2
  rw [qB1, qP, qA1] at I1
  rw [qB2, qQ, qA2] at I2
  rw [qP, qQ] at e0
  have hN : (7 : ℤ) ^ n = 7 ^ n2 * 7 ^ ρ := by rw [hn, pow_add]
  have h2n : (7 : ℤ) ^ (2 * n + β) = 7 ^ n2 * 7 ^ n * 7 ^ β * 7 ^ ρ := by
    rw [show 2 * n + β = n2 + n + β + ρ by omega, pow_add, pow_add, pow_add]
  have hK : (7 : ℤ) ^ k = 7 ^ k1 * 7 ^ ρ1 := by rw [hk, pow_add]
  have hK2 : (7 : ℤ) ^ k = 7 ^ k2 * (7 ^ ρ2 * 7 ^ e) := by
    rw [hke, hk', pow_add, pow_add]
    ring
  have hKe : (7 : ℤ) ^ k = 7 ^ k' * 7 ^ e := by rw [hke, pow_add]
  have hNK : (7 : ℤ) ^ n = 7 ^ k * 7 ^ k * 7 ^ γ := by
    rw [hnk, two_mul, pow_add, pow_add]
  rw [pow_add (7 : ℤ) ρ ρ2]
  have hN2 : (7 : ℤ) ^ n2 ≠ 0 := pow_ne_zero _ (by norm_num)
  have hK0 : (7 : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have B : sQ * MP.b - 7 ^ ρ * sP * MQ.b = 7 ^ n * (7 ^ β * 7 ^ ρ * sU - x * sP * sQ) := by
    apply mul_left_cancel₀ hN2
    linear_combination e0 + (sP * MQ.b) * hN + sU * h2n
  have C1 : sB1 * MP.b * 7 ^ k = 7 ^ ρ1 * (MB1.a * (sP * 7 ^ n) - sA1 * 7 ^ k * eB1) := by
    linear_combination (sB1 * MP.b) * hK + 7 ^ ρ1 * I1
  have C2 : sB2 * MQ.b * 7 ^ k =
      7 ^ ρ2 * 7 ^ e * (MB2.a * (sQ * 7 ^ n2) - sA2 * 7 ^ k' * eB2) := by
    linear_combination (sB2 * MQ.b) * hK2 + (7 ^ ρ2 * 7 ^ e) * I2
  apply mul_left_cancel₀ hK0
  linear_combination (-(sB1 * sB2 * 7 ^ k)) * B + (sQ * sB2) * C1 - (7 ^ ρ * sP * sB1) * C2 +
    (sP * sQ * sB1 * 7 ^ ρ2 * 7 ^ e * MB2.a) * hN -
    (7 ^ ρ * sP * sB1 * 7 ^ ρ2 * sA2 * eB2) * hKe +
    (sP * sQ * (7 ^ ρ1 * sB2 * MB1.a - 7 ^ e * 7 ^ ρ2 * sB1 * MB2.a) -
      7 ^ k * (7 ^ β * 7 ^ ρ * sU - x * sP * sQ) * sB1 * sB2) * hNK

/-- (Carry balance, raw form) In a system of the carry class whose words have the denominators
s U 7^n and the determinants ε U at every level n ≥ N₀, the defect of the mixed hlam vanishes at
every production (U, β) and digits γ, γ' with γ + 2 e = ρ β U + γ'. -/
theorem carry_balance {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ) (ρ : ℕ → ι → ℕ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n β U, β < 2 → N₀ + ρ β U ≤ n →
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W (n - ρ β U) (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, Mat.det (W n U) = ε U)
    (β γ γ' e : ℕ) (hβ : β < 2) (hγ : γ < 2) (hγ' : γ' < 2) (U : ι)
    (he : γ + 2 * e = ρ β U + γ') :
    s (Y β U) * s (Y γ' (Y β U)) * s (X γ (X β U)) * ε (Y γ (X β U)) * 7 ^ ρ γ (X β U) =
      s (X β U) * s (Y γ (X β U)) * s (X γ' (Y β U)) * ε (Y γ' (Y β U)) *
        7 ^ (ρ β U + ρ γ' (Y β U)) := by
  obtain ⟨H, hH⟩ : ∃ H : ℤ, H =
      s (Y β U) * s (Y γ' (Y β U)) * s (X γ (X β U)) * ε (Y γ (X β U)) * 7 ^ ρ γ (X β U) -
        s (X β U) * s (Y γ (X β U)) * s (X γ' (Y β U)) * ε (Y γ' (Y β U)) *
          7 ^ (ρ β U + ρ γ' (Y β U)) := ⟨_, rfl⟩
  have key : ∀ m, N₀ + ρ β U + ρ γ (X β U) + ρ γ' (Y β U) ≤ m →
      ∃ E : ℤ, H = 7 ^ (m + e) * 7 ^ γ * E := by
    intro m hm
    have hn2 : 2 * (m + e) + γ - ρ β U = 2 * m + γ' := by omega
    have e0 := hq (2 * (2 * (m + e) + γ) + β) (by omega) U
    rw [hW (2 * (m + e) + γ) β U hβ (by omega), junctionMat_q, hn2] at e0
    rw [hH]
    exact ⟨_, carry_fold_core _ _ _ _ _ _ (x β U) (x γ (X β U)) (x γ' (Y β U)) (s U)
      (s (X β U)) (s (Y β U)) (s (X γ (X β U))) (s (Y γ (X β U))) (s (X γ' (Y β U)))
      (s (Y γ' (Y β U))) (ε (Y γ (X β U))) (ε (Y γ' (Y β U))) (2 * (m + e) + γ) (2 * m + γ')
      (m + e) (m + e - ρ γ (X β U)) m (m - ρ γ' (Y β U)) (ρ β U) (ρ γ (X β U))
      (ρ γ' (Y β U)) β γ e e0 (hW (m + e) γ (X β U) hγ (by omega))
      (hW m γ' (Y β U) hγ' (by omega)) (hq _ (by omega) _) (hq _ (by omega) _)
      (hq _ (by omega) _) (hq _ (by omega) _) (hq _ (by omega) _) (hq _ (by omega) _)
      (hdet _ (by omega) _) (hdet _ (by omega) _) (by omega) (by omega) (by omega) rfl rfl⟩
  have H0 : H = 0 := by
    obtain ⟨m, hmdef⟩ : ∃ m, m = N₀ + ρ β U + ρ γ (X β U) + ρ γ' (Y β U) + H.natAbs :=
      ⟨_, rfl⟩
    obtain ⟨E, hE⟩ := key m (by omega)
    have hdv : (7 : ℤ) ^ (m + e) ∣ H := by
      rw [hE]
      exact (dvd_mul_right _ _).mul_right _
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdv
    rw [Int.natAbs_pow]
    have h1 : H.natAbs < 7 ^ H.natAbs := Nat.lt_pow_self (by norm_num)
    have h2 : 7 ^ H.natAbs ≤ 7 ^ (m + e) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using lt_of_lt_of_le h1 h2
  rw [H0] at hH
  linarith

/-- Two integers prime to seven with a * 7^i = b * 7^j have i = j and a = b. -/
theorem pow_seven_split (a b : ℤ) (i j : ℕ) (ha : IsCoprime a 7) (hb : IsCoprime b 7)
    (h : a * 7 ^ i = b * 7 ^ j) : i = j ∧ a = b := by
  have side : ∀ (a b : ℤ) (i j : ℕ), IsCoprime a 7 → a * 7 ^ i = b * 7 ^ j → i < j → False := by
    intro a b i j ha h hij
    obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
    have h7 : (7 : ℤ) ^ i ≠ 0 := pow_ne_zero _ (by norm_num)
    have h' : a = b * 7 ^ (d + 1) := by
      apply mul_right_cancel₀ h7
      rw [h, pow_add]
      ring
    have h7a : (7 : ℤ) ∣ a := ⟨b * 7 ^ d, by rw [h', pow_succ]; ring⟩
    have hu : IsUnit (7 : ℤ) := ha.isUnit_of_dvd' h7a (dvd_refl 7)
    rcases Int.isUnit_iff.mp hu with h | h <;> norm_num at h
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact (side a b i j ha h hij).elim
  · exact ⟨rfl, mul_right_cancel₀ (pow_ne_zero _ (by norm_num)) h⟩
  · exact (side b a j i hb h.symm hij).elim

/-- A sign ± 1 is prime to seven. -/
theorem isCoprime_sign_seven {e : ℤ} (he : e = 1 ∨ e = -1) : IsCoprime e 7 := by
  rcases he with rfl | rfl
  · exact isCoprime_one_left
  · exact isCoprime_one_left.neg_left

/-- (Carry balance) In a system of the carry class with cofactors prime to seven and signs ± 1,
every production (U, β) and digits γ, γ' with γ + 2 e = ρ β U + γ' satisfy the carry balance
ρ γ (X β U) = ρ β U + ρ γ' (Y β U) and the mixed hlam. -/
theorem carry_balance_split {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (ρ : ℕ → ι → ℕ) (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n β U, β < 2 → N₀ + ρ β U ≤ n →
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W (n - ρ β U) (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, Mat.det (W n U) = ε U)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (β γ γ' e : ℕ) (hβ : β < 2) (hγ : γ < 2) (hγ' : γ' < 2) (U : ι)
    (he : γ + 2 * e = ρ β U + γ') :
    ρ γ (X β U) = ρ β U + ρ γ' (Y β U) ∧
      s (Y β U) * s (Y γ' (Y β U)) * s (X γ (X β U)) * ε (Y γ (X β U)) =
        s (X β U) * s (Y γ (X β U)) * s (X γ' (Y β U)) * ε (Y γ' (Y β U)) := by
  have h := carry_balance N₀ s ε x ρ X Y W hW hq hdet β γ γ' e hβ hγ hγ' U he
  exact pow_seven_split _ _ _ _
    ((((h7 _).mul_left (h7 _)).mul_left (h7 _)).mul_left (isCoprime_sign_seven (hε _)))
    ((((h7 _).mul_left (h7 _)).mul_left (h7 _)).mul_left (isCoprime_sign_seven (hε _))) h

end ZarembaSeven

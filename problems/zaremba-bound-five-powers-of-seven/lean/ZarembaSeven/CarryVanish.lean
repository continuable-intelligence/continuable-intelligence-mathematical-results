import ZarembaSeven.CarryFold

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Every carry of a carried system vanishes.

The carry class replaces the binary production by
W (2 n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W (n - ρ β U) (Y β U)).
One reading of its first fold at the prime seven decides every carry.

* `fold_valuation_left`, `fold_valuation_right` (fold valuation law): if the upper left entries of
  two matrices carry the powers 7^(k + d) and 7^k with d ≥ 1, the deeper matrix has determinant
  ± 1 and the shallower cofactor is prime to seven, then 7^(k + 1) does not divide the upper left
  entry of their fold: its 7-adic valuation is the smaller level k;
* `carry_zero`: in a system of the carry class with cofactors prime to seven and signs ± 1 every
  carry is zero;
* `carry_binary`: such a system is a binary system;
* `carry_pure_empty`: no such system with connectors 1..5, the end conditions at every level and
  shaped words at the level N₀ has a name of cofactor one (with `pure_name_empty_prod`).

Decide sites: none. -/

/-- A matrix of determinant ± 1 whose upper left entry is divisible by seven has its upper right
entry prime to seven. -/
theorem b_prime_seven_of_det {M : Mat} {e : ℤ} (hdet : Mat.det M = e) (he : e = 1 ∨ e = -1)
    (h7 : (7 : ℤ) ∣ M.q) : ¬ (7 : ℤ) ∣ M.b := by
  intro hb
  have h : (7 : ℤ) ∣ e := by
    rw [← hdet]
    simp only [Mat.det]
    exact dvd_sub (dvd_mul_of_dvd_left h7 _) (dvd_mul_of_dvd_right hb _)
  rcases he with rfl | rfl <;> omega

/-- A matrix of determinant ± 1 whose upper left entry is divisible by seven has its lower left
entry prime to seven. -/
theorem a_prime_seven_of_det {M : Mat} {e : ℤ} (hdet : Mat.det M = e) (he : e = 1 ∨ e = -1)
    (h7 : (7 : ℤ) ∣ M.q) : ¬ (7 : ℤ) ∣ M.a := by
  intro ha
  have h : (7 : ℤ) ∣ e := by
    rw [← hdet]
    simp only [Mat.det]
    exact dvd_sub (dvd_mul_of_dvd_left h7 _) (dvd_mul_of_dvd_left ha _)
  rcases he with rfl | rfl <;> omega

/-- (Fold valuation law, deeper left factor) If `MP.q = sP 7^(k + d)` with `d ≥ 1` and
`det MP = ± 1`, and `MQ.q = sQ 7^k` with `sQ` prime to seven, then `7^(k + 1)` does not divide
the upper left entry of the fold `junctionMat MP x (-1) MQ`. -/
theorem fold_valuation_left (MP MQ : Mat) (x sP sQ eP : ℤ) (k d : ℕ) (hd : 1 ≤ d)
    (hP : MP.q = sP * 7 ^ (k + d)) (hQ : MQ.q = sQ * 7 ^ k) (hdet : Mat.det MP = eP)
    (heP : eP = 1 ∨ eP = -1) (h7 : IsCoprime sQ 7) :
    ¬ (7 : ℤ) ^ (k + 1) ∣ (junctionMat MP x (-1) MQ).q := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hb : ¬ (7 : ℤ) ∣ MP.b :=
    b_prime_seven_of_det hdet heP ⟨sP * 7 ^ (k + d'), by rw [hP]; ring⟩
  rintro ⟨c, hc⟩
  rw [junctionMat_q, hP, hQ] at hc
  have hk : (7 : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have key : sQ * MP.b = 7 * (c - x * sP * sQ * 7 ^ (k + d') + sP * 7 ^ d' * MQ.b) := by
    apply mul_left_cancel₀ hk
    linear_combination hc
  exact hb (h7.symm.dvd_of_dvd_mul_left ⟨_, key⟩)

/-- (Fold valuation law, deeper right factor) If `MP.q = sP 7^k` with `sP` prime to seven, and
`MQ.q = sQ 7^(k + d)` with `d ≥ 1` and `det MQ = ± 1`, then `7^(k + 1)` does not divide the
upper left entry of the fold `junctionMat MP x (-1) MQ`. -/
theorem fold_valuation_right (MP MQ : Mat) (x sP sQ eQ : ℤ) (k d : ℕ) (hd : 1 ≤ d)
    (hP : MP.q = sP * 7 ^ k) (hQ : MQ.q = sQ * 7 ^ (k + d)) (hdet : Mat.det MQ = eQ)
    (heQ : eQ = 1 ∨ eQ = -1) (h7 : IsCoprime sP 7) :
    ¬ (7 : ℤ) ^ (k + 1) ∣ (junctionMat MP x (-1) MQ).q := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hb : ¬ (7 : ℤ) ∣ MQ.b :=
    b_prime_seven_of_det hdet heQ ⟨sQ * 7 ^ (k + d'), by rw [hQ]; ring⟩
  rintro ⟨c, hc⟩
  rw [junctionMat_q, hP, hQ] at hc
  have hk : (7 : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have key : sP * MQ.b = 7 * (x * sP * sQ * 7 ^ (k + d') + MP.b * sQ * 7 ^ d' - c) := by
    apply mul_left_cancel₀ hk
    linear_combination (-1 : ℤ) * hc
  exact hb (h7.symm.dvd_of_dvd_mul_left ⟨_, key⟩)

/-- (Carry vanishing) In a system of the carry class whose words have the denominators `s U 7^n`
and the determinants `ε U = ± 1` at every level `n ≥ N₀`, with cofactors prime to seven, every
carry is zero: the fold at the level `2 (N₀ + ρ β U) + β` contradicts the fold valuation law. -/
theorem carry_zero {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ) (ρ : ℕ → ι → ℕ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n β U, β < 2 → N₀ + ρ β U ≤ n →
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W (n - ρ β U) (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, Mat.det (W n U) = ε U)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (β : ℕ) (hβ : β < 2) (U : ι) : ρ β U = 0 := by
  by_contra hr
  have hr1 : 1 ≤ ρ β U := Nat.one_le_iff_ne_zero.mpr hr
  have e0 := hq (2 * (N₀ + ρ β U) + β) (by omega) U
  rw [hW (N₀ + ρ β U) β U hβ le_rfl, Nat.add_sub_cancel] at e0
  apply fold_valuation_left (W (N₀ + ρ β U) (X β U)) (W N₀ (Y β U)) (x β U) (s (X β U))
    (s (Y β U)) (ε (X β U)) N₀ (ρ β U) hr1 (hq _ (by omega) _) (hq _ le_rfl _)
    (hdet _ (by omega) _) (hε _) (h7 _)
  rw [e0]
  exact (pow_dvd_pow (7 : ℤ) (by omega)).mul_left (s U)

/-- A system of the carry class with cofactors prime to seven and signs ± 1 is a binary system. -/
theorem carry_binary {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ) (ρ : ℕ → ι → ℕ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n β U, β < 2 → N₀ + ρ β U ≤ n →
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W (n - ρ β U) (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, Mat.det (W n U) = ε U)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7) :
    ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)) := by
  intro n hn β hβ U
  have h0 := carry_zero N₀ s ε x ρ X Y W hW hq hdet hε h7 β hβ U
  have h := hW n β U hβ (by omega)
  rwa [h0, Nat.sub_zero] at h

/-- (Carried pure name) No system of the carry class whose words have the denominators `s U 7^n`,
determinants ± 1, cofactors prime to seven, connectors in 1..5 and the end conditions at every
level `n ≥ N₀` and are shaped lists at the level `N₀` has a name of cofactor 1. -/
theorem carry_pure_empty {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ) (ρ : ℕ → ι → ℕ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n β U, β < 2 → N₀ + ρ β U ≤ n →
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W (n - ρ β U) (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, Mat.det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U) (star : ι) (h1 : s star = 1) :
    False :=
  pure_name_empty_prod N₀ s ε x X Y W (carry_binary N₀ s ε x ρ X Y W hW hq hdet hε h7) hq hdet
    hs hε h7 hx hends h0 star h1

end ZarembaSeven

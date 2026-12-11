import Mathlib

/-!
# The Euler products of the moments
-/

set_option autoImplicit false

namespace QuadraticLine

open Finset

/-- The odd primes below `n`. -/
def oddPrimes (n : ℕ) : Finset ℕ := (range n).filter fun p => p.Prime ∧ p ≠ 2

/-- The odd primes in `[z, L)`. -/
def bigPrimes (z L : ℕ) : Finset ℕ := (oddPrimes L).filter fun p => z ≤ p

/-- The weight `(p / (p - 1)) ^ k - 1`. -/
noncomputable def gain (k p : ℕ) : ℝ := ((p : ℝ) / (p - 1)) ^ k - 1

/-- The factor of the Euler product of the moment of order `k`. -/
noncomputable def fac (k p : ℕ) : ℝ := 1 + 2 * gain k p / p

theorem mem_oddPrimes {n p : ℕ} : p ∈ oddPrimes n ↔ p < n ∧ p.Prime ∧ p ≠ 2 := by
  simp [oddPrimes]

theorem mem_bigPrimes {z L p : ℕ} :
    p ∈ bigPrimes z L ↔ (p < L ∧ p.Prime ∧ p ≠ 2) ∧ z ≤ p := by
  simp [bigPrimes, mem_oddPrimes]

theorem three_le {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : 3 ≤ p := by
  have := hp.two_le
  omega

theorem three_le_big {z L p : ℕ} (hp : p ∈ bigPrimes z L) : 3 ≤ p :=
  three_le (mem_bigPrimes.1 hp).1.2.1 (mem_bigPrimes.1 hp).1.2.2

theorem gain_nonneg (k : ℕ) {p : ℕ} (hp : 3 ≤ p) : 0 ≤ gain k p := by
  have h : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 1 ≤ (p : ℝ) / (p - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have := one_le_pow₀ h1 (n := k)
  unfold gain
  linarith

theorem one_le_fac (k : ℕ) {p : ℕ} (hp : 3 ≤ p) : 1 ≤ fac k p := by
  have := gain_nonneg k hp
  have h : 0 ≤ 2 * gain k p / p := by positivity
  unfold fac
  linarith

/-- A product of factors over the odd primes from `lo`, from its value up to `37`. -/
theorem prod_from {lo k κ : ℕ} {C : ℝ}
    (hbase : ∏ p ∈ bigPrimes lo 39, fac k p ≤ C)
    (hfac : ∀ J : ℕ, 19 ≤ J → fac k (2 * J + 1) ≤ ((J : ℝ) ^ 2 / ((J : ℝ) ^ 2 - 1)) ^ κ) (n : ℕ) :
    ∏ p ∈ bigPrimes lo n, fac k p ≤ C * (19 / 18) ^ κ := by
  have hC : 0 ≤ C := le_trans (prod_nonneg fun p hp => by
    linarith [one_le_fac k (three_le_big hp)]) hbase
  have aux : ∀ J : ℕ, 19 ≤ J → ∏ p ∈ bigPrimes lo (2 * J + 1), fac k p
      ≤ C * (19 / 18 * (((J : ℝ) - 1) / J)) ^ κ := by
    intro J hJ
    induction J, hJ using Nat.le_induction with
    | base =>
      have e : (19 / 18 * ((((19 : ℕ) : ℝ) - 1) / ((19 : ℕ) : ℝ))) = 1 := by norm_num
      rw [e, one_pow, mul_one]
      exact hbase
    | succ J hJ ih =>
      have hJR : (19 : ℝ) ≤ J := by exact_mod_cast hJ
      have hsub : bigPrimes lo (2 * (J + 1) + 1)
          ⊆ insert (2 * J + 1) (bigPrimes lo (2 * J + 1)) := by
        intro p hp
        obtain ⟨⟨h1, h2, h3⟩, h4⟩ := mem_bigPrimes.1 hp
        rw [mem_insert, mem_bigPrimes]
        by_cases h : p < 2 * J + 1
        · exact Or.inr ⟨⟨h, h2, h3⟩, h4⟩
        · rcases h2.eq_two_or_odd with h5 | h5 <;> omega
      have hnot : 2 * J + 1 ∉ bigPrimes lo (2 * J + 1) := by simp [mem_bigPrimes]
      have hD : (0 : ℝ) < (J : ℝ) ^ 2 - 1 := by nlinarith
      calc _ ≤ ∏ p ∈ insert (2 * J + 1) (bigPrimes lo (2 * J + 1)), fac k p := by
            refine prod_le_prod_of_subset_of_one_le hsub (fun p hp => ?_) (fun p hp _ => ?_)
            · linarith [one_le_fac k (three_le_big hp)]
            · rcases mem_insert.1 hp with rfl | hp
              · exact one_le_fac k (by omega)
              · exact one_le_fac k (three_le_big hp)
        _ ≤ ((J : ℝ) ^ 2 / ((J : ℝ) ^ 2 - 1)) ^ κ
              * (C * (19 / 18 * (((J : ℝ) - 1) / J)) ^ κ) := by
            rw [prod_insert hnot]
            refine mul_le_mul (hfac J hJ) ih ?_ (by positivity)
            exact prod_nonneg fun p hp => by linarith [one_le_fac k (three_le_big hp)]
        _ = C * (19 / 18 * ((((J : ℝ) - 1) / J) * ((J : ℝ) ^ 2 / ((J : ℝ) ^ 2 - 1)))) ^ κ := by
            rw [← mul_assoc (19 / 18 : ℝ), mul_pow _ ((J : ℝ) ^ 2 / ((J : ℝ) ^ 2 - 1))]
            ring
        _ = _ := by
            have e : (((J : ℝ) - 1) / J) * ((J : ℝ) ^ 2 / ((J : ℝ) ^ 2 - 1))
                = (((J + 1 : ℕ) : ℝ) - 1) / ((J + 1 : ℕ) : ℝ) := by
              have e1 : (J : ℝ) ^ 2 - 1 = (J - 1) * (J + 1) := by ring
              have e2 : (J : ℝ) - 1 ≠ 0 := by linarith
              rw [e1]
              push_cast
              field_simp
              ring
            rw [e]
  have h := aux (n + 19) (by omega)
  have hsub : bigPrimes lo n ⊆ bigPrimes lo (2 * (n + 19) + 1) := by
    intro p hp
    rw [mem_bigPrimes] at hp ⊢
    exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  have h2 : ∏ p ∈ bigPrimes lo n, fac k p ≤ ∏ p ∈ bigPrimes lo (2 * (n + 19) + 1), fac k p := by
    refine prod_le_prod_of_subset_of_one_le hsub (fun p hp => ?_) (fun p hp _ => ?_)
    · linarith [one_le_fac k (three_le_big hp)]
    · exact one_le_fac k (three_le_big hp)
  have hn0 : (0 : ℝ) < ((n + 19 : ℕ) : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ ((n + 19 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 19)
  have h3 : (((n + 19 : ℕ) : ℝ) - 1) / ((n + 19 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hn0]
    linarith
  have h4 : 0 ≤ (((n + 19 : ℕ) : ℝ) - 1) / ((n + 19 : ℕ) : ℝ) :=
    div_nonneg (by linarith) hn0.le
  calc _ ≤ _ := h2.trans h
    _ ≤ C * (19 / 18) ^ κ := by
        gcongr
        linarith

theorem bigPrimes_three : bigPrimes 3 39 = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} := by decide

theorem bigPrimes_seven : bigPrimes 7 39 = {7, 11, 13, 17, 19, 23, 29, 31, 37} := by decide

theorem fac_two_le (J : ℕ) (hJ : 19 ≤ J) :
    fac 2 (2 * J + 1) ≤ ((J : ℝ) ^ 2 / ((J : ℝ) ^ 2 - 1)) ^ 1 := by
  have hJR : (19 : ℝ) ≤ J := by exact_mod_cast hJ
  have hD : (0 : ℝ) < (J : ℝ) ^ 2 - 1 := by nlinarith
  have e : fac 2 (2 * J + 1) = 1 + (4 * J + 1) / ((2 * J + 1) * (2 * (J : ℝ) ^ 2)) := by
    unfold fac gain
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring
  have e2 : (J : ℝ) ^ 2 / ((J : ℝ) ^ 2 - 1) = 1 + 1 / ((J : ℝ) ^ 2 - 1) := by
    field_simp
    ring
  rw [e, pow_one, e2]
  gcongr 1 + ?_
  rw [div_le_div_iff₀ (by positivity) hD]
  nlinarith

theorem pow_twelve_le {t : ℝ} (h0 : 0 ≤ t) (h1 : 38 * t ≤ 1) : (1 + t) ^ 12 ≤ 1 + 14 * t := by
  have a1 : (1 + t) ^ 3 ≤ 1 + 308 / 100 * t := by nlinarith [mul_nonneg h0 h0]
  have a2 : (1 + 308 / 100 * t) ^ 2 ≤ 1 + 642 / 100 * t := by nlinarith
  have a3 : (1 + 642 / 100 * t) ^ 2 ≤ 1 + 14 * t := by nlinarith
  calc (1 + t) ^ 12 = (((1 + t) ^ 3) ^ 2) ^ 2 := by ring
    _ ≤ ((1 + 308 / 100 * t) ^ 2) ^ 2 := by gcongr
    _ ≤ (1 + 642 / 100 * t) ^ 2 := by gcongr
    _ ≤ _ := a3

theorem fac_twelve_le (J : ℕ) (hJ : 19 ≤ J) :
    fac 12 (2 * J + 1) ≤ ((J : ℝ) ^ 2 / ((J : ℝ) ^ 2 - 1)) ^ 7 := by
  have hJR : (19 : ℝ) ≤ J := by exact_mod_cast hJ
  have hD : (0 : ℝ) < (J : ℝ) ^ 2 - 1 := by nlinarith
  have e2 : (J : ℝ) ^ 2 / ((J : ℝ) ^ 2 - 1) = 1 + 1 / ((J : ℝ) ^ 2 - 1) := by
    field_simp
    ring
  have hb : 1 + (7 : ℕ) * (1 / ((J : ℝ) ^ 2 - 1)) ≤ (1 + 1 / ((J : ℝ) ^ 2 - 1)) ^ 7 :=
    one_add_mul_le_pow (by
      have : 0 ≤ 1 / ((J : ℝ) ^ 2 - 1) := by positivity
      linarith) 7
  rw [e2]
  refine le_trans ?_ hb
  have ht : gain 12 (2 * J + 1) ≤ 14 * (1 / (2 * J)) := by
    have e3 : ((2 * J + 1 : ℕ) : ℝ) / (((2 * J + 1 : ℕ) : ℝ) - 1) = 1 + 1 / (2 * J) := by
      push_cast
      rw [add_sub_cancel_right]
      field_simp
    unfold gain
    rw [e3]
    have := pow_twelve_le (t := 1 / (2 * (J : ℝ))) (by positivity) (by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith)
    linarith
  unfold fac
  push_cast
  gcongr 1 + ?_
  calc 2 * gain 12 (2 * J + 1) / (2 * (J : ℝ) + 1)
      ≤ 2 * (14 * (1 / (2 * (J : ℝ)))) / (2 * (J : ℝ) + 1) := by gcongr
    _ = 14 / (J * (2 * J + 1)) := by field_simp
    _ ≤ 7 * (1 / ((J : ℝ) ^ 2 - 1)) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) hD]
        nlinarith

/-- The Euler product of the second moment. -/
theorem prod_two (n : ℕ) : ∏ p ∈ bigPrimes 3 n, fac 2 p ≤ 293 / 100 := by
  have h := prod_from (lo := 3) (k := 2) (κ := 1) (C := 277 / 100) (by
    rw [bigPrimes_three]
    norm_num [fac, gain]) fac_two_le n
  linarith

/-- The Euler product of the twelfth moment over the primes from `7`. -/
theorem prod_twelve (n : ℕ) : ∏ p ∈ bigPrimes 7 n, fac 12 p ≤ 92 / 10 := by
  have h := prod_from (lo := 7) (k := 12) (κ := 7) (C := 627 / 100) (by
    rw [bigPrimes_seven]
    norm_num [fac, gain]) fac_twelve_le n
  refine h.trans ?_
  norm_num

theorem gain_two_le {p : ℕ} (hp : 3 ≤ p) : 1 + 2 * gain 2 p ≤ 16 := by
  have h : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (p : ℝ) / (p - 1) ≤ 3 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h0 : 0 ≤ (p : ℝ) / (p - 1) := div_nonneg (by linarith) (by linarith)
  have := pow_le_pow_left₀ h0 h1 2
  unfold gain
  norm_num at this ⊢
  linarith

theorem gain_twelve_le {p : ℕ} (hp : 7 ≤ p) : 1 + 2 * gain 12 p ≤ 16 := by
  have h : (7 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (p : ℝ) / (p - 1) ≤ 7 / 6 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h0 : 0 ≤ (p : ℝ) / (p - 1) := div_nonneg (by linarith) (by linarith)
  have := pow_le_pow_left₀ h0 h1 12
  unfold gain
  norm_num at this ⊢
  linarith

theorem prod_gain_le {lo k : ℕ} (hk : ∀ p, 3 ≤ p → lo ≤ p → 1 + 2 * gain k p ≤ 16) (n : ℕ) :
    ∏ p ∈ bigPrimes lo n, (1 + 2 * gain k p) ≤ 16 ^ n := by
  calc ∏ p ∈ bigPrimes lo n, (1 + 2 * gain k p) ≤ ∏ _p ∈ bigPrimes lo n, (16 : ℝ) := by
        refine prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
        · have := gain_nonneg k (three_le_big hp)
          positivity
        · exact hk p (three_le_big hp) (mem_bigPrimes.1 hp).2
    _ = 16 ^ #(bigPrimes lo n) := by rw [prod_const]
    _ ≤ 16 ^ n := by
        refine pow_le_pow_right₀ (by norm_num) ?_
        calc #(bigPrimes lo n) ≤ #(range n) :=
              card_le_card ((filter_subset _ _).trans (filter_subset _ _))
          _ = n := card_range n

end QuadraticLine

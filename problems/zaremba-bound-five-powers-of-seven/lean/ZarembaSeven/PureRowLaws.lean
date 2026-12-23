import ZarembaSeven.OddOrbitTower
import ZarembaSeven.PureDemand

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Laws of every binary carried system with shaped base words at a pure name.

* shaped_window, link_window, prod_window: the value of a shaped list lies strictly between
  1/5 and 4/5, so every production link at the base level has 5 |7^b s U - x m| < 3 m.
* window_two_lt: the window gives 2 m < 5 7^b s U.
* pure_three_half: a production with 3 prime to s U, one pure half and the other half
  divisible by 3 is impossible.
* twohalf_cascade: a production with s U odd and halves of cofactors 1 and 2 forces the
  even rows of the halves.
* digit_blind_empty: the digit-blind class (X 0 U = X 1 U and Y 0 U = Y 1 U at every name) is empty.

Decide sites: none. -/

/-- The first column of the matrix of s ++ [c, 1] equals that of s ++ [c + 1]. -/
theorem den_num_end_one (s : List ℕ) (c : ℕ) :
    den (s ++ [c, 1]) = den (s ++ [c + 1]) ∧ num (s ++ [c, 1]) = num (s ++ [c + 1]) := by
  have e1 := mat_den (s ++ [c, 1])
  have e2 := mat_den (s ++ [c + 1])
  rw [mat_append] at e1 e2
  simp only [mat, mul] at e1 e2
  push_cast at e1 e2
  constructor
  · have h : ((den (s ++ [c, 1]) : ℕ) : ℤ) = ((den (s ++ [c + 1]) : ℕ) : ℤ) := by
      rw [← e1.1, ← e2.1]; ring
    exact_mod_cast h
  · have h : ((num (s ++ [c, 1]) : ℕ) : ℤ) = ((num (s ++ [c + 1]) : ℕ) : ℤ) := by
      rw [← e1.2, ← e2.2]; ring
    exact_mod_cast h

/-- The tail of a shaped list (the body after its first letters, followed by the end) has its
numerator below its denominator. -/
theorem tail_num_lt (r e : List ℕ) (hr : ∀ y ∈ r, 1 ≤ y)
    (he : (∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ e = [k + 1]) ∨ (∃ c : ℕ, 1 ≤ c ∧ c ≤ 3 ∧ e = [c, 1])) :
    num (r ++ e) < den (r ++ e) := by
  rcases he with ⟨k, hk, -, rfl⟩ | ⟨c, hc, -, rfl⟩
  · exact (quotients_word r (k + 1) (by omega) hr).2.1
  · rw [(den_num_end_one r c).1, (den_num_end_one r c).2]
    exact (quotients_word r (c + 1) (by omega) hr).2.1

/-- (lists) The value of a shaped list lies strictly between 1/5 and 4/5. -/
theorem shaped_window {w : List ℕ} (h : oddOrb_shapedList w) :
    den w < 5 * num w ∧ 5 * num w < 4 * den w := by
  obtain ⟨t, hs, he, lw⟩ := h
  have hpos : ∀ y ∈ w, 1 ≤ y := fun y hy => (lw y hy).1
  obtain ⟨e, rfl, he'⟩ : ∃ e, w = t ++ e ∧ ((∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ e = [k + 1]) ∨
      (∃ c : ℕ, 1 ≤ c ∧ c ≤ 3 ∧ e = [c, 1])) := by
    rcases he with ⟨k, hk1, hk3, hw⟩ | ⟨c, hc1, hc3, hw⟩
    · exact ⟨[k + 1], hw, Or.inl ⟨k, hk1, hk3, rfl⟩⟩
    · exact ⟨[c, 1], hw, Or.inr ⟨c, hc1, hc3, rfl⟩⟩
  rcases hs with ⟨k, r, hk2, hk4, rfl⟩ | ⟨c, r, hc1, hc3, rfl⟩
  · have hr : ∀ y ∈ r, 1 ≤ y := fun y hy => hpos y (by simp [hy])
    have hlt := tail_num_lt r e hr he'
    have hw : (k :: r) ++ e = k :: (r ++ e) := rfl
    have hn : num (k :: (r ++ e)) = den (r ++ e) := rfl
    rw [hw, den_cons, hn]
    have h1 : k * den (r ++ e) ≤ 4 * den (r ++ e) := Nat.mul_le_mul_right _ hk4
    have h2 : 2 * den (r ++ e) ≤ k * den (r ++ e) := Nat.mul_le_mul_right _ hk2
    constructor <;> omega
  · have hr : ∀ y ∈ r, 1 ≤ y := fun y hy => hpos y (by simp [hy])
    have hlt := tail_num_lt r e hr he'
    have hw : (1 :: c :: r) ++ e = 1 :: c :: (r ++ e) := rfl
    have hn1 : num (1 :: c :: (r ++ e)) = den (c :: (r ++ e)) := rfl
    have hn2 : num (c :: (r ++ e)) = den (r ++ e) := rfl
    rw [hw, den_cons, hn1, den_cons, hn2]
    have h1 : c * den (r ++ e) ≤ 3 * den (r ++ e) := Nat.mul_le_mul_right _ hc3
    have h2 : 1 * den (r ++ e) ≤ c * den (r ++ e) := Nat.mul_le_mul_right _ hc1
    constructor <;> omega

/-- (a link of two shaped words) A link of two words with values in (1/5, 4/5) and
denominators sA R, sB R has 5 |c₂| < 3 c₁. -/
theorem link_window (MA MB : Mat) (sA sB c₁ c₂ R : ℤ) (hR : 0 < R) (hA0 : 0 < sA)
    (hB0 : 0 < sB) (hqA : MA.q = sA * R) (hqB : MB.q = sB * R)
    (hA : MA.q < 5 * MA.a ∧ 5 * MA.a < 4 * MA.q) (hB : MB.q < 5 * MB.a ∧ 5 * MB.a < 4 * MB.q)
    (hc : 0 < c₁) (hl : c₁ * (sB * MA.a - sA * MB.a) = c₂ * sA * sB * R) :
    5 * |c₂| < 3 * c₁ := by
  have k : 0 < sA * sB * R := by positivity
  rw [hqA] at hA
  rw [hqB] at hB
  have u1 : 5 * (sB * MA.a - sA * MB.a) < 3 * (sA * sB * R) := by nlinarith
  have u2 : -(3 * (sA * sB * R)) < 5 * (sB * MA.a - sA * MB.a) := by nlinarith
  have e : 5 * c₂ * (sA * sB * R) = c₁ * (5 * (sB * MA.a - sA * MB.a)) := by
    linear_combination (-5) * hl
  have v1 : 5 * c₂ * (sA * sB * R) < 3 * c₁ * (sA * sB * R) := by
    rw [e]; nlinarith
  have v2 : -(3 * c₁) * (sA * sB * R) < 5 * c₂ * (sA * sB * R) := by
    rw [e]; nlinarith
  have w1 := lt_of_mul_lt_mul_right v1 k.le
  have w2 := lt_of_mul_lt_mul_right v2 k.le
  have := abs_lt.mpr ⟨w2, w1⟩
  rw [abs_mul] at this
  simpa using this

/-- (systems) In a system whose words at the level N₀ are shaped lists, every production
satisfies the shaped window 5 |7^b s U - x m| < 3 m. -/
theorem prod_window {ι : Type*} (N₀ : ℕ) (s : ι → ℤ) (x : ℕ → ι → ℤ) (X Y : ℕ → ι → ι)
    (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (hs : ∀ U, 0 < s U)
    (hq : ∀ U, (W N₀ U).q = s U * 7 ^ N₀)
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hlink : ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W N₀ A).a - s A * (W N₀ B).a) = c₂ * s A * s B * 7 ^ N₀)
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U) (β : ℕ) (hβ : β < 2) (U : ι) :
    5 * |7 ^ β * s U - x β U * s (X β U) * s (Y β U)| < 3 * (s (X β U) * s (Y β U)) := by
  have win : ∀ V, (W N₀ V).q < 5 * (W N₀ V).a ∧ 5 * (W N₀ V).a < 4 * (W N₀ V).q := by
    intro V
    obtain ⟨w, hw, hwm⟩ := h0 V
    obtain ⟨h1, h2⟩ := shaped_window hw
    rw [← hwm, (mat_den w).1, (mat_den w).2]
    constructor <;> exact_mod_cast (by omega)
  have hl := hlink _ _ _ _ (hprod β hβ 0 (by norm_num) U)
  exact link_window _ _ _ _ _ _ _ (by positivity) (hs _) (hs _) (hq _) (hq _) (win _) (win _)
    (mul_pos (hs _) (hs _)) hl

/-- The shaped window bounds the cofactor product of a production: 2 a b < 5 S. -/
theorem window_prod_lt (S x a b : ℤ) (hx : 1 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (h : 5 * |S - x * a * b| < 3 * (a * b)) : 2 * (a * b) < 5 * S := by
  have hm : 0 < a * b := mul_pos ha hb
  have hxm : a * b ≤ x * (a * b) := by nlinarith
  have e : x * a * b = x * (a * b) := by ring
  rw [e] at h
  rcases le_or_gt (x * (a * b)) S with h1 | h1
  · linarith
  · rw [abs_of_neg (by linarith)] at h
    linarith

/-- A number prime to two is odd. -/
theorem odd_of_isCoprime_two {a : ℤ} (h : IsCoprime a 2) : Odd a := by
  rcases Int.even_or_odd a with he | ho
  · obtain ⟨r, hr⟩ := he
    have hu : IsUnit (2 : ℤ) := h.isUnit_of_dvd' ⟨r, by rw [hr]; ring⟩ (dvd_refl 2)
    rcases Int.isUnit_iff.mp hu with h2 | h2 <;> norm_num at h2
  · exact ho

/-- Arithmetic core of pure_three_half: the halves' even rows of a production with a pure half and a half
q divisible by three, linked by hlam (x_Q u = q x_P w), with 3 | w, violate the window. -/
theorem three_core (q xP u xQ w : ℤ) (hq : 0 < q) (hxP : 0 < xP) (hu : 0 < u) (hxQ : 0 < xQ)
    (hw : 0 < w) (hP : 2 * (xP * u) < 5 * 1) (hQ : 2 * (xQ * w) < 5 * q) (h3 : (3 : ℤ) ∣ w)
    (hl : xQ * u = q * xP * w) : False := by
  have hw3 : 3 ≤ w := Int.le_of_dvd hw h3
  have hu2 : u ≤ 2 := by nlinarith
  have e1 : u * (xQ * w) ≤ 2 * (xQ * w) :=
    mul_le_mul_of_nonneg_right hu2 (le_of_lt (mul_pos hxQ hw))
  have e2 : u * (xQ * w) = q * xP * (w * w) := by
    calc u * (xQ * w) = (xQ * u) * w := by ring
      _ = q * xP * (w * w) := by rw [hl]; ring
  have e3 : 9 ≤ w * w := by nlinarith
  have e4a : q * 9 ≤ q * (w * w) := mul_le_mul_of_nonneg_left e3 hq.le
  have e4b : q * (w * w) * 1 ≤ q * (w * w) * xP :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have e4c : q * xP * (w * w) = q * (w * w) * xP := by ring
  linarith

/-- Arithmetic core of twohalf_cascade: the halves' even rows of a production with halves 1 (P) and 2 (Q),
linked by hlam (x_Q u = 2 x_P w) and by an odd link of denominator two. -/
theorem two_core (xP u xQ w aP aQ c R : ℤ) (hxP : 0 < xP) (hu : 0 < u) (hxQ : 0 < xQ)
    (hw : 0 < w) (hP : 2 * (xP * u) < 5 * 1) (hQ : 2 * (xQ * w) < 5 * 2)
    (hl : xQ * u = 2 * xP * w) (hc : Odd c) (hR : Odd R) (hcopP : IsCoprime aP u)
    (hcopQ : IsCoprime aQ w) (hlink : 2 * (w * aP - u * aQ) = c * u * w * R) :
    xP = 1 ∧ u = 2 ∧ xQ = 1 ∧ w = 1 := by
  have hu2 : u ≤ 2 := by nlinarith
  have hcR : Odd (c * R) := hc.mul hR
  rcases (show u = 1 ∨ u = 2 by omega) with rfl | rfl
  · -- u = 1: then x_Q = 2 x_P w and the window leaves w = 1, against the odd link
    have hxQ' : xQ = 2 * xP * w := by linarith
    have hw1 : w = 1 := by
      rw [hxQ'] at hQ
      have h1 : w * w ≤ xP * (w * w) := le_mul_of_one_le_left (by positivity) (by omega)
      have h2 : 4 * (xP * (w * w)) < 10 := by linarith
      nlinarith
    subst hw1
    have : Even (c * R) := ⟨aP - aQ, by linear_combination (-1 : ℤ) * hlink⟩
    exact absurd this (Int.not_even_iff_odd.mpr hcR)
  · have hxP1 : xP = 1 := by omega
    subst hxP1
    have hxQw : xQ = w := by linarith
    subst hxQw
    have hw2 : xQ ≤ 2 := by nlinarith
    rcases (show xQ = 1 ∨ xQ = 2 by omega) with rfl | rfl
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · have hoP := odd_of_isCoprime_two hcopP
      have hoQ := odd_of_isCoprime_two hcopQ
      have hd : aP - aQ = c * R := by
        have h4 : 4 * (aP - aQ) = 4 * (c * R) := by linear_combination hlink
        exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) h4
      have hev : Even (aP - aQ) := hoP.sub_odd hoQ
      rw [hd] at hev
      exact absurd hev (Int.not_even_iff_odd.mpr hcR)

/-- Three does not divide a power of seven. -/
theorem three_not_dvd_pow_seven (k : ℕ) : ¬ (3 : ℤ) ∣ 7 ^ k := by
  intro h
  have := Prime.dvd_of_dvd_pow Int.prime_three h
  norm_num at this

/-- A production (U, b) with three prime to s U, one pure half and the other half divisible
by three does not exist in a system whose words at the level N₀ are shaped lists. -/
theorem pure_three_half {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (hs : ∀ U, 0 < s U)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1) (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hq : ∀ U, (W N₀ U).q = s U * 7 ^ N₀)
    (hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hlink : ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W N₀ A).a - s A * (W N₀ B).a) = c₂ * s A * s B * 7 ^ N₀)
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U)
    (U : ι) (β : ℕ) (hβ : β < 2) (h3 : ¬ (3 : ℤ) ∣ s U)
    (hhalf : (s (X β U) = 1 ∧ (3 : ℤ) ∣ s (Y β U)) ∨ (s (Y β U) = 1 ∧ (3 : ℤ) ∣ s (X β U))) :
    False := by
  have hwin := prod_window N₀ s x X Y Λ W hs hq hprod hlink h0
  have wl : ∀ V, 2 * (s (X 0 V) * s (Y 0 V)) < 5 * (7 ^ 0 * s V) := fun V =>
    window_prod_lt _ _ _ _ (hx 0 V).1 (hs _) (hs _) (hwin 0 (by norm_num) V)
  have hl := hlink _ _ _ _ (hprod β hβ 0 (by norm_num) U)
  have hlm := hlam β hβ 0 (by norm_num) U
  -- three does not divide the link numerator
  have hc : ∀ q : ℤ, (3 : ℤ) ∣ q → ¬ (3 : ℤ) ∣ 7 ^ β * s U - x β U * q := by
    intro q hq3 hd
    have h7 : (3 : ℤ) ∣ 7 ^ β * s U := by
      have := dvd_add hd (Dvd.dvd.mul_left hq3 (x β U))
      simpa using this
    rcases Int.prime_three.dvd_or_dvd h7 with h | h
    · exact three_not_dvd_pow_seven β h
    · exact h3 h
  have hR := three_not_dvd_pow_seven N₀
  have small : ∀ V, s V = 1 → ¬ (3 : ℤ) ∣ s (Y 0 V) := by
    intro V hV hd
    have h1 := wl V
    rw [hV, pow_zero, one_mul] at h1
    have h2 := Int.le_of_dvd (hs _) hd
    have h4 := hs (X 0 V)
    nlinarith
  rcases hhalf with ⟨hA, hB3⟩ | ⟨hB, hA3⟩
  · -- A = X b U is pure, B = Y b U has 3 | s B
    have hw3 : (3 : ℤ) ∣ s (Y 0 (Y β U)) := by
      have hd : (3 : ℤ) ∣ (7 ^ β * s U - x β U * s (X β U) * s (Y β U)) *
          s (Y 0 (X β U)) * s (Y 0 (Y β U)) * 7 ^ N₀ := by
        rw [← hl, hA]
        exact Dvd.dvd.mul_right (by simpa using hB3) _
      rcases Int.prime_three.dvd_or_dvd hd with h | h
      · rcases Int.prime_three.dvd_or_dvd h with h | h
        · rcases Int.prime_three.dvd_or_dvd h with h | h
          · exact absurd h (by rw [hA, mul_one]; exact hc _ hB3)
          · exact absurd h (small _ hA)
        · exact h
      · exact absurd h hR
    have hsig := eq_of_signed (s (Y β U) * s (X 0 (X β U)) * s (Y 0 (Y β U)))
      (s (X 0 (Y β U)) * s (Y 0 (X β U))) (ε (Y 0 (X β U))) (ε (Y 0 (Y β U)))
      (mul_pos (mul_pos (hs _) (hs _)) (hs _))
      (mul_pos (hs _) (hs _)) (hε _) (hε _)
      (by rw [hA] at hlm; linear_combination hlm)
    have hP := wl (X β U)
    have hQ := wl (Y β U)
    rw [hA, pow_zero, one_mul] at hP
    rw [pow_zero, one_mul] at hQ
    exact three_core (s (Y β U)) (s (X 0 (X β U))) (s (Y 0 (X β U))) (s (X 0 (Y β U)))
      (s (Y 0 (Y β U))) (hs _) (hs _) (hs _) (hs _) (hs _) hP hQ hw3
      (by linear_combination (-1 : ℤ) * hsig)
  · -- B = Y b U is pure, A = X b U has 3 | s A
    have hw3 : (3 : ℤ) ∣ s (Y 0 (X β U)) := by
      have hd : (3 : ℤ) ∣ (7 ^ β * s U - x β U * s (X β U) * s (Y β U)) *
          s (Y 0 (X β U)) * s (Y 0 (Y β U)) * 7 ^ N₀ := by
        rw [← hl, hB]
        exact Dvd.dvd.mul_right (by simpa using hA3) _
      rcases Int.prime_three.dvd_or_dvd hd with h | h
      · rcases Int.prime_three.dvd_or_dvd h with h | h
        · rcases Int.prime_three.dvd_or_dvd h with h | h
          · exact absurd h (by rw [hB, mul_one]; exact hc _ hA3)
          · exact h
        · exact absurd h (small _ hB)
      · exact absurd h hR
    have hsig := eq_of_signed (s (X 0 (X β U)) * s (Y 0 (Y β U)))
      (s (X β U) * s (X 0 (Y β U)) * s (Y 0 (X β U))) (ε (Y 0 (X β U))) (ε (Y 0 (Y β U)))
      (mul_pos (hs _) (hs _))
      (mul_pos (mul_pos (hs _) (hs _)) (hs _)) (hε _) (hε _)
      (by rw [hB] at hlm; linear_combination hlm)
    have hP := wl (Y β U)
    have hQ := wl (X β U)
    rw [hB, pow_zero, one_mul] at hP
    rw [pow_zero, one_mul] at hQ
    exact three_core (s (X β U)) (s (X 0 (Y β U))) (s (Y 0 (Y β U))) (s (X 0 (X β U)))
      (s (Y 0 (X β U))) (hs _) (hs _) (hs _) (hs _) (hs _) hP hQ hw3
      (by linear_combination hsig)

/-- A production (U, b) with s U odd and halves of cofactors 1 (P) and 2 (Q) forces the even
rows of its halves: s (X 0 P) = 1, s (Y 0 P) = 2, s (X 0 Q) = s (Y 0 Q) = 1. -/
theorem twohalf_cascade {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (hs : ∀ U, 0 < s U)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1) (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hq : ∀ U, (W N₀ U).q = s U * 7 ^ N₀) (hdet : ∀ U, det (W N₀ U) = ε U)
    (hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hlink : ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W N₀ A).a - s A * (W N₀ B).a) = c₂ * s A * s B * 7 ^ N₀)
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U)
    (U : ι) (β : ℕ) (hβ : β < 2) (hU : Odd (s U)) (P Q : ι)
    (hPQ : (P = X β U ∧ Q = Y β U) ∨ (P = Y β U ∧ Q = X β U)) (hP : s P = 1) (hQ : s Q = 2) :
    s (X 0 P) = 1 ∧ s (Y 0 P) = 2 ∧ s (X 0 Q) = 1 ∧ s (Y 0 Q) = 1 := by
  have hwin := prod_window N₀ s x X Y Λ W hs hq hprod hlink h0
  have wl : ∀ V, 2 * (s (X 0 V) * s (Y 0 V)) < 5 * s V := by
    intro V
    have h := window_prod_lt _ _ _ _ (hx 0 V).1 (hs _) (hs _) (hwin 0 (by norm_num) V)
    rw [pow_zero, one_mul] at h
    exact h
  have cop : ∀ V, IsCoprime (W N₀ V).a (s V) := fun V =>
    isCoprime_a_cofactor (W N₀ V) (s V) N₀ (by rw [hdet]; exact hε V) (hq V)
  have hR : Odd ((7 : ℤ) ^ N₀) := Odd.pow ⟨3, by norm_num⟩
  have hc : Odd (7 ^ β * s U - x β U * 2) :=
    ((Odd.pow ⟨3, by norm_num⟩ : Odd ((7 : ℤ) ^ β)).mul hU).sub_even ⟨x β U, by ring⟩
  have hl := hlink _ _ _ _ (hprod β hβ 0 (by norm_num) U)
  have hlm := hlam β hβ 0 (by norm_num) U
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hP, hQ] at hl hlm
    have hsig := eq_of_signed (2 * s (X 0 (X β U)) * s (Y 0 (Y β U)))
      (s (X 0 (Y β U)) * s (Y 0 (X β U))) (ε (Y 0 (X β U))) (ε (Y 0 (Y β U)))
      (mul_pos (mul_pos two_pos (hs _)) (hs _)) (mul_pos (hs _) (hs _)) (hε _) (hε _)
      (by linear_combination hlm)
    have hP' := wl (X β U)
    have hQ' := wl (Y β U)
    rw [hP] at hP'
    rw [hQ] at hQ'
    exact two_core (s (X 0 (X β U))) (s (Y 0 (X β U))) (s (X 0 (Y β U))) (s (Y 0 (Y β U)))
      (W N₀ (Y 0 (X β U))).a (W N₀ (Y 0 (Y β U))).a (7 ^ β * s U - x β U * 2) (7 ^ N₀)
      (hs _) (hs _) (hs _) (hs _) hP' hQ' (by linear_combination (-1 : ℤ) * hsig) hc hR
      (cop _) (cop _) (by linear_combination hl)
  · rw [hP, hQ] at hl hlm
    have hsig := eq_of_signed (s (X 0 (X β U)) * s (Y 0 (Y β U)))
      (2 * s (X 0 (Y β U)) * s (Y 0 (X β U))) (ε (Y 0 (X β U))) (ε (Y 0 (Y β U)))
      (mul_pos (hs _) (hs _)) (mul_pos (mul_pos two_pos (hs _)) (hs _)) (hε _) (hε _)
      (by linear_combination hlm)
    have hP' := wl (Y β U)
    have hQ' := wl (X β U)
    rw [hP] at hP'
    rw [hQ] at hQ'
    exact two_core (s (X 0 (Y β U))) (s (Y 0 (Y β U))) (s (X 0 (X β U))) (s (Y 0 (X β U)))
      (W N₀ (Y 0 (Y β U))).a (W N₀ (Y 0 (X β U))).a (-(7 ^ β * s U - x β U * 2)) (7 ^ N₀)
      (hs _) (hs _) (hs _) (hs _) hP' hQ' (by linear_combination hsig) hc.neg hR
      (cop _) (cop _) (by linear_combination (-1 : ℤ) * hl)

/-- (local form) Digit blindness at a pure name and at its half of cofactor two is
impossible: the even row gives the pure name the halves 1 and 2, the cascade gives the 2-half two
pure halves, and its blind odd row then has 5 |14 - x| < 3. -/
theorem digit_blind_local_empty {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (hs : ∀ U, 0 < s U)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1) (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hq : ∀ U, (W N₀ U).q = s U * 7 ^ N₀) (hdet : ∀ U, det (W N₀ U) = ε U)
    (hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hlink : ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W N₀ A).a - s A * (W N₀ B).a) = c₂ * s A * s B * 7 ^ N₀)
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U) (star : ι) (h1 : s star = 1)
    (hb : X 0 star = X 1 star ∧ Y 0 star = Y 1 star)
    (hbQ : ∀ Q, (Q = X 0 star ∨ Q = Y 0 star) → s Q = 2 → X 0 Q = X 1 Q ∧ Y 0 Q = Y 1 Q) :
    False := by
  have hwin := prod_window N₀ s x X Y Λ W hs hq hprod hlink h0
  have wl := window_prod_lt _ _ _ _ (hx 0 star).1 (hs _) (hs _) (hwin 0 (by norm_num) star)
  rw [h1, pow_zero, one_mul] at wl
  have w1 := hwin 1 (by norm_num) star
  rw [← hb.1, ← hb.2, h1, pow_one] at w1
  have ha := hs (X 0 star)
  have hb' := hs (Y 0 star)
  have hm : s (X 0 star) * s (Y 0 star) = 2 := by
    have hm1 : 0 < s (X 0 star) * s (Y 0 star) := mul_pos ha hb'
    rcases (show s (X 0 star) * s (Y 0 star) = 1 ∨ s (X 0 star) * s (Y 0 star) = 2 by omega)
      with h | h
    · have e : x 1 star * s (X 0 star) * s (Y 0 star) =
          x 1 star * (s (X 0 star) * s (Y 0 star)) := by ring
      rw [e, h] at w1
      have := le_abs_self (7 * 1 - x 1 star * 1)
      linarith [(hx 1 star).2]
    · exact h
  have hodd : Odd (s star) := by rw [h1]; exact odd_one
  have ha2 : s (X 0 star) ≤ 2 := by nlinarith
  have blind_two : ∀ Q, (Q = X 0 star ∨ Q = Y 0 star) → s Q = 2 → s (X 0 Q) = 1 →
      s (Y 0 Q) = 1 → False := by
    intro Q hQ hQ2 hx0 hy0
    obtain ⟨hbx, hby⟩ := hbQ Q hQ hQ2
    have wQ := hwin 1 (by norm_num) Q
    rw [← hbx, ← hby, hx0, hy0, hQ2, pow_one] at wQ
    have := le_abs_self (7 * 2 - x 1 Q * 1 * 1)
    linarith [(hx 1 Q).2]
  rcases (show s (X 0 star) = 1 ∨ s (X 0 star) = 2 by omega) with h | h
  · have h2 : s (Y 0 star) = 2 := by rw [h] at hm; linarith
    obtain ⟨-, -, hx0, hy0⟩ := twohalf_cascade N₀ s ε x X Y Λ W hs hε hx hq hdet hlam hprod
      hlink h0 star 0 (by norm_num) hodd (X 0 star) (Y 0 star) (Or.inl ⟨rfl, rfl⟩) h h2
    exact blind_two _ (Or.inr rfl) h2 hx0 hy0
  · have h2 : s (Y 0 star) = 1 := by rw [h] at hm; linarith
    obtain ⟨-, -, hx0, hy0⟩ := twohalf_cascade N₀ s ε x X Y Λ W hs hε hx hq hdet hlam hprod
      hlink h0 star 0 (by norm_num) hodd (Y 0 star) (X 0 star) (Or.inr ⟨rfl, rfl⟩) h2 h
    exact blind_two _ (Or.inl rfl) h hx0 hy0

/-- The digit-blind class (X 0 U = X 1 U and Y 0 U = Y 1 U at every name) is empty at every
level N₀ whose words are shaped lists. -/
theorem digit_blind_empty {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (hs : ∀ U, 0 < s U)
    (hε : ∀ U, ε U = 1 ∨ ε U = -1) (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hq : ∀ U, (W N₀ U).q = s U * 7 ^ N₀) (hdet : ∀ U, det (W N₀ U) = ε U)
    (hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hlink : ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W N₀ A).a - s A * (W N₀ B).a) = c₂ * s A * s B * 7 ^ N₀)
    (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W N₀ U) (star : ι) (h1 : s star = 1)
    (hblind : ∀ U, X 0 U = X 1 U ∧ Y 0 U = Y 1 U) : False :=
  digit_blind_local_empty N₀ s ε x X Y Λ W hs hε hx hq hdet hlam hprod hlink h0 star h1
    (hblind star) (fun Q _ _ => hblind Q)

end ZarembaSeven

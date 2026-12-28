import ZarembaSeven.InsertionPairRootForm

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The root of the pair `(2, 3)` as a closed form in the level.

At a level `a ≥ 2`, `n = a - 1`, a member of the class `(2, 3)` with prefix row `(q, b)` gives the
element `ζ = (2 q - 3 b) + b √15` of `ℤ√15`, of norm `2 (2 q ^ 2 - 6 q b - 3 b ^ 2)`. The window
law leaves `μ ∈ {-6, -3, -2}`, and `μ = -3` is empty: it makes `b = 2 b'` and
`(q - 3 b') ^ 2 - 15 b' ^ 2 = -7 ^ n` with `n` odd, which has no solution modulo five
(`sq_sub_fifteen_sq_ne_neg_seven_pow`, `two_three_norm_mu`, `pair_two_three_level_mu`).

Seven splits in `ℤ√15` into two primes that are not principal; the square of one of them is
`(8 + √15)`, of norm `49` (`eight_add_mul_eight_sub`). On the branch `q ≡ 2 b` the root is
`(8 + √15) ^ k w` with `k = ⌊n / 2⌋` (`descent_eight_add`), on the branch `q ≡ b` it is
`(8 - √15) ^ k w` (`descent_eight_sub`). The norm of `w` is `-14` at even `a` and `-6` at odd `a`;
then `w = (1 ± √15) v` (`norm_neg_fourteen_eq_add`, `norm_neg_fourteen_eq_sub`), resp.
`w = (3 + √15) v` (`norm_neg_six_eq`), with `v` of norm one, plus or minus a power of `4 + √15`
(`isFundamental_four_one`, `norm_one_eq_zpow_fifteen`). This is `pair_two_three_root_form`; the
member at `a = 2` has `ζ = -(1 - √15)` (`pair_two_three_root_witness`).

No power `(8 + √15) ^ p`, `p ≥ 1`, is a multiple of `(8 - √15) ^ p`, a unit multiple in particular
(`eight_add_pow_not_associated`).

Decide sites: two, the fixed statements on `ZMod 5` in `sq_sub_fifteen_sq_ne_neg_seven_pow` and
the fixed equalities in `ZMod 7` in `eight_add_pow_not_associated`. -/

/-- Forty-nine is the product of `8 + √15` and `8 - √15`. -/
theorem eight_add_mul_eight_sub : (⟨8, 1⟩ : ℤ√15) * ⟨8, -1⟩ = 49 := by
  ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]

/-- Division by `8 + √15`: if seven does not divide `re + im` and `49 ^ k` divides the norm, then
`z = (8 + √15) ^ k w`, and seven does not divide `w.re + w.im`. -/
theorem descent_eight_add (k : ℕ) : ∀ z : ℤ√15, ¬ (7 : ℤ) ∣ z.re + z.im →
    (49 : ℤ) ^ k ∣ z.norm → ∃ w : ℤ√15, z = (⟨8, 1⟩ : ℤ√15) ^ k * w ∧
      z.norm = 49 ^ k * w.norm ∧ ¬ (7 : ℤ) ∣ w.re + w.im := by
  induction k with
  | zero => exact fun z hz _ => ⟨z, by simp, by simp, hz⟩
  | succ k ih =>
    intro z hz hN
    have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    have hn : z.norm = z.re ^ 2 - 15 * z.im ^ 2 := by rw [Zsqrtd.norm_def]; ring
    have h49 : (49 : ℤ) ∣ z.re ^ 2 - 15 * z.im ^ 2 :=
      hn ▸ (dvd_pow_self 49 (Nat.succ_ne_zero k)).trans hN
    have h7N : (7 : ℤ) ∣ z.re ^ 2 - 15 * z.im ^ 2 := (show (7 : ℤ) ∣ 49 by norm_num).trans h49
    have h7s : ¬ (7 : ℤ) ∣ z.im := by
      intro hs
      apply hz
      have h7r : (7 : ℤ) ∣ z.re ^ 2 := by
        have e : z.re ^ 2 = (z.re ^ 2 - 15 * z.im ^ 2) + 15 * z.im ^ 2 := by ring
        rw [e]
        exact dvd_add h7N (dvd_mul_of_dvd_right (dvd_pow hs two_ne_zero) 15)
      exact dvd_add (hp.dvd_of_dvd_pow h7r) hs
    have h1 : (7 : ℤ) ∣ z.re - z.im := by
      have e : (z.re - z.im) * (z.re + z.im) =
          (z.re ^ 2 - 15 * z.im ^ 2) + 7 * (2 * z.im ^ 2) := by ring
      have h' : (7 : ℤ) ∣ (z.re - z.im) * (z.re + z.im) := by
        rw [e]; exact dvd_add h7N (dvd_mul_right 7 _)
      rcases hp.dvd_or_dvd h' with h | h
      · exact h
      · exact absurd h hz
    obtain ⟨t, ht⟩ := h1
    have h2 : (7 : ℤ) ∣ t - z.im := by
      have e : 7 * (2 * z.im * (t - z.im)) = (z.re ^ 2 - 15 * z.im ^ 2) - 49 * t ^ 2 := by
        have hr : z.re = z.im + 7 * t := by linarith
        rw [hr]; ring
      have h' : (7 : ℤ) * 7 ∣ 7 * (2 * z.im * (t - z.im)) := by
        rw [e, show (7 : ℤ) * 7 = 49 by norm_num]
        exact dvd_sub h49 (dvd_mul_right 49 _)
      have h'' := (mul_dvd_mul_iff_left (by norm_num : (7 : ℤ) ≠ 0)).mp h'
      rcases hp.dvd_or_dvd h'' with h | h
      · rcases hp.dvd_or_dvd h with h | h
        · norm_num at h
        · exact absurd h h7s
      · exact h
    obtain ⟨u, hu⟩ := h2
    have hr : z.re = 8 * z.im + 49 * u := by linarith
    have hzz : z = (⟨8, 1⟩ : ℤ√15) * ⟨z.im + 8 * u, -u⟩ := by
      ext
      · simp only [Zsqrtd.re_mul]; linarith
      · simp only [Zsqrtd.im_mul]; ring
    have hnorm : z.norm = 49 * (⟨z.im + 8 * u, -u⟩ : ℤ√15).norm := by
      conv_lhs => rw [hzz]
      rw [Zsqrtd.norm_mul]
      congr 1
    have hz₁ : ¬ (7 : ℤ) ∣ (⟨z.im + 8 * u, -u⟩ : ℤ√15).re + (⟨z.im + 8 * u, -u⟩ : ℤ√15).im := by
      intro h
      apply h7s
      have e1 : (⟨z.im + 8 * u, -u⟩ : ℤ√15).re + (⟨z.im + 8 * u, -u⟩ : ℤ√15).im
          = z.im + 7 * u := by
        simp only; ring
      rw [e1] at h
      have e2 : z.im = (z.im + 7 * u) - 7 * u := by ring
      rw [e2]
      exact dvd_sub h (dvd_mul_right 7 u)
    have hN₁ : (49 : ℤ) ^ k ∣ (⟨z.im + 8 * u, -u⟩ : ℤ√15).norm := by
      rw [hnorm, pow_succ'] at hN
      exact (mul_dvd_mul_iff_left (by norm_num : (49 : ℤ) ≠ 0)).mp hN
    obtain ⟨w, hw, hwn, hw7⟩ := ih _ hz₁ hN₁
    refine ⟨w, ?_, ?_, hw7⟩
    · rw [hzz, hw, pow_succ']; ring
    · rw [hnorm, hwn, pow_succ']; ring

/-- Division by `8 - √15`: if seven does not divide `re - im` and `49 ^ k` divides the norm, then
`z = (8 - √15) ^ k w`, and seven does not divide `w.re - w.im`. -/
theorem descent_eight_sub (k : ℕ) : ∀ z : ℤ√15, ¬ (7 : ℤ) ∣ z.re - z.im →
    (49 : ℤ) ^ k ∣ z.norm → ∃ w : ℤ√15, z = (⟨8, -1⟩ : ℤ√15) ^ k * w ∧
      z.norm = 49 ^ k * w.norm ∧ ¬ (7 : ℤ) ∣ w.re - w.im := by
  induction k with
  | zero => exact fun z hz _ => ⟨z, by simp, by simp, hz⟩
  | succ k ih =>
    intro z hz hN
    have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    have hn : z.norm = z.re ^ 2 - 15 * z.im ^ 2 := by rw [Zsqrtd.norm_def]; ring
    have h49 : (49 : ℤ) ∣ z.re ^ 2 - 15 * z.im ^ 2 :=
      hn ▸ (dvd_pow_self 49 (Nat.succ_ne_zero k)).trans hN
    have h7N : (7 : ℤ) ∣ z.re ^ 2 - 15 * z.im ^ 2 := (show (7 : ℤ) ∣ 49 by norm_num).trans h49
    have h7s : ¬ (7 : ℤ) ∣ z.im := by
      intro hs
      apply hz
      have h7r : (7 : ℤ) ∣ z.re ^ 2 := by
        have e : z.re ^ 2 = (z.re ^ 2 - 15 * z.im ^ 2) + 15 * z.im ^ 2 := by ring
        rw [e]
        exact dvd_add h7N (dvd_mul_of_dvd_right (dvd_pow hs two_ne_zero) 15)
      exact dvd_sub (hp.dvd_of_dvd_pow h7r) hs
    have h1 : (7 : ℤ) ∣ z.re + z.im := by
      have e : (z.re + z.im) * (z.re - z.im) =
          (z.re ^ 2 - 15 * z.im ^ 2) + 7 * (2 * z.im ^ 2) := by ring
      have h' : (7 : ℤ) ∣ (z.re + z.im) * (z.re - z.im) := by
        rw [e]; exact dvd_add h7N (dvd_mul_right 7 _)
      rcases hp.dvd_or_dvd h' with h | h
      · exact h
      · exact absurd h hz
    obtain ⟨t, ht⟩ := h1
    have h2 : (7 : ℤ) ∣ t + z.im := by
      have e : 7 * (2 * z.im * (t + z.im)) = 49 * t ^ 2 - (z.re ^ 2 - 15 * z.im ^ 2) := by
        have hr : z.re = 7 * t - z.im := by linarith
        rw [hr]; ring
      have h' : (7 : ℤ) * 7 ∣ 7 * (2 * z.im * (t + z.im)) := by
        rw [e, show (7 : ℤ) * 7 = 49 by norm_num]
        exact dvd_sub (dvd_mul_right 49 _) h49
      have h'' := (mul_dvd_mul_iff_left (by norm_num : (7 : ℤ) ≠ 0)).mp h'
      rcases hp.dvd_or_dvd h'' with h | h
      · rcases hp.dvd_or_dvd h with h | h
        · norm_num at h
        · exact absurd h h7s
      · exact h
    obtain ⟨u, hu⟩ := h2
    have hr : z.re = 49 * u - 8 * z.im := by linarith
    have hzz : z = (⟨8, -1⟩ : ℤ√15) * ⟨8 * u - z.im, u⟩ := by
      ext
      · simp only [Zsqrtd.re_mul]; linarith
      · simp only [Zsqrtd.im_mul]; ring
    have hnorm : z.norm = 49 * (⟨8 * u - z.im, u⟩ : ℤ√15).norm := by
      conv_lhs => rw [hzz]
      rw [Zsqrtd.norm_mul]
      congr 1
    have hz₁ : ¬ (7 : ℤ) ∣ (⟨8 * u - z.im, u⟩ : ℤ√15).re - (⟨8 * u - z.im, u⟩ : ℤ√15).im := by
      intro h
      apply h7s
      have e1 : (⟨8 * u - z.im, u⟩ : ℤ√15).re - (⟨8 * u - z.im, u⟩ : ℤ√15).im
          = 7 * u - z.im := by
        simp only; ring
      rw [e1] at h
      have e2 : z.im = 7 * u - (7 * u - z.im) := by ring
      rw [e2]
      exact dvd_sub (dvd_mul_right 7 u) h
    have hN₁ : (49 : ℤ) ^ k ∣ (⟨8 * u - z.im, u⟩ : ℤ√15).norm := by
      rw [hnorm, pow_succ'] at hN
      exact (mul_dvd_mul_iff_left (by norm_num : (49 : ℤ) ≠ 0)).mp hN
    obtain ⟨w, hw, hwn, hw7⟩ := ih _ hz₁ hN₁
    refine ⟨w, ?_, ?_, hw7⟩
    · rw [hzz, hw, pow_succ']; ring
    · rw [hnorm, hwn, pow_succ']; ring

/-- The solution `4 + √15` of `x ^ 2 - 15 y ^ 2 = 1`. -/
def fourOne : Pell.Solution₁ 15 := Pell.Solution₁.mk 4 1 (by norm_num)

/-- `4 + √15` is the fundamental solution: `x = 2` would need `15 y ^ 2 = 3` and `x = 3` would need
`15 y ^ 2 = 8`. -/
theorem isFundamental_four_one : Pell.IsFundamental fourOne := by
  refine ⟨by simp [fourOne], by simp [fourOne], fun {b} hb => ?_⟩
  simp only [fourOne, Pell.Solution₁.x_mk]
  by_contra hlt
  have hp := b.prop
  have h23 : b.x = 2 ∨ b.x = 3 := by omega
  rcases h23 with h2 | h2 <;> rw [h2] at hp
  · have h15 : (15 : ℤ) ∣ 3 := ⟨b.y ^ 2, by linear_combination hp⟩
    norm_num at h15
  · have h15 : (15 : ℤ) ∣ 8 := ⟨b.y ^ 2, by linear_combination hp⟩
    norm_num at h15

/-- An element of norm one of `ℤ√15` is plus or minus a power of `4 + √15`. -/
theorem norm_one_eq_zpow_fifteen (v : ℤ√15) (hv : v.norm = 1) :
    ∃ (m : ℤ) (u : Pell.Solution₁ 15), (u = fourOne ^ m ∨ u = -fourOne ^ m) ∧
      v = (u : ℤ√15) := by
  have hp : v.re ^ 2 - 15 * v.im ^ 2 = 1 := by rw [← hv, Zsqrtd.norm_def]; ring
  obtain ⟨m, hm⟩ := isFundamental_four_one.eq_zpow_or_neg_zpow (Pell.Solution₁.mk v.re v.im hp)
  exact ⟨m, _, hm, by rw [Pell.Solution₁.coe_mk]⟩

/-- An element of norm `-14` of `ℤ√15` outside the prime `(7, √15 - 1)` is `1 + √15` times an
element of norm one. -/
theorem norm_neg_fourteen_eq_add (w : ℤ√15) (hw : w.norm = -14)
    (h7 : ¬ (7 : ℤ) ∣ w.re + w.im) : ∃ v : ℤ√15, v.norm = 1 ∧ w = ⟨1, 1⟩ * v := by
  obtain ⟨R, S⟩ := w
  simp only at h7
  have h : R ^ 2 - 15 * S ^ 2 = -14 := by rw [← hw, Zsqrtd.norm_def]; ring
  have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have h1 : (7 : ℤ) ∣ R - S := by
    have e : (R - S) * (R + S) = 7 * (2 * S ^ 2 - 2) := by linear_combination h
    rcases hp.dvd_or_dvd (show (7 : ℤ) ∣ (R - S) * (R + S) from ⟨_, e⟩) with h' | h'
    · exact h'
    · exact absurd h' h7
  obtain ⟨t, ht⟩ := h1
  have hR : R = S + 7 * t := by linarith
  subst hR
  have h2 : (2 : ℤ) ∣ t := by
    have h' : (2 : ℤ) ∣ 49 * t ^ 2 := ⟨7 * S ^ 2 - 7 * S * t - 7, by linear_combination h⟩
    rcases Int.prime_two.dvd_or_dvd h' with h'' | h''
    · norm_num at h''
    · exact Int.prime_two.dvd_of_dvd_pow h''
  obtain ⟨e, rfl⟩ := h2
  refine ⟨⟨S - e, e⟩, ?_, ?_⟩
  · rw [Zsqrtd.norm_def]
    exact mul_left_cancel₀ (by norm_num : (14 : ℤ) ≠ 0) (by linear_combination -h)
  · ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

/-- An element of norm `-14` of `ℤ√15` outside the prime `(7, √15 + 1)` is `1 - √15` times an
element of norm one. -/
theorem norm_neg_fourteen_eq_sub (w : ℤ√15) (hw : w.norm = -14)
    (h7 : ¬ (7 : ℤ) ∣ w.re - w.im) : ∃ v : ℤ√15, v.norm = 1 ∧ w = ⟨1, -1⟩ * v := by
  obtain ⟨R, S⟩ := w
  simp only at h7
  have h : R ^ 2 - 15 * S ^ 2 = -14 := by rw [← hw, Zsqrtd.norm_def]; ring
  have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have h1 : (7 : ℤ) ∣ R + S := by
    have e : (R + S) * (R - S) = 7 * (2 * S ^ 2 - 2) := by linear_combination h
    rcases hp.dvd_or_dvd (show (7 : ℤ) ∣ (R + S) * (R - S) from ⟨_, e⟩) with h' | h'
    · exact h'
    · exact absurd h' h7
  obtain ⟨t, ht⟩ := h1
  have hR : R = 7 * t - S := by linarith
  subst hR
  have h2 : (2 : ℤ) ∣ t := by
    have h' : (2 : ℤ) ∣ 49 * t ^ 2 := ⟨7 * S * t + 7 * S ^ 2 - 7, by linear_combination h⟩
    rcases Int.prime_two.dvd_or_dvd h' with h'' | h''
    · norm_num at h''
    · exact Int.prime_two.dvd_of_dvd_pow h''
  obtain ⟨e, rfl⟩ := h2
  refine ⟨⟨-e - S, -e⟩, ?_, ?_⟩
  · rw [Zsqrtd.norm_def]
    exact mul_left_cancel₀ (by norm_num : (14 : ℤ) ≠ 0) (by linear_combination -h)
  · ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

/-- An element of norm `-6` of `ℤ√15` is `3 + √15` times an element of norm one. -/
theorem norm_neg_six_eq (w : ℤ√15) (hw : w.norm = -6) :
    ∃ v : ℤ√15, v.norm = 1 ∧ w = ⟨3, 1⟩ * v := by
  obtain ⟨R, S⟩ := w
  have h : R ^ 2 - 15 * S ^ 2 = -6 := by rw [← hw, Zsqrtd.norm_def]; ring
  have h3 : (3 : ℤ) ∣ R := Int.prime_three.dvd_of_dvd_pow
    (show (3 : ℤ) ∣ R ^ 2 from ⟨5 * S ^ 2 - 2, by linear_combination h⟩)
  obtain ⟨r, rfl⟩ := h3
  rcases Int.even_or_odd' (r - S) with ⟨e, he | he⟩
  swap
  · exfalso
    have hr : r = S + 2 * e + 1 := by linarith
    subst hr
    have h6 : (6 : ℤ) ∣ 3 :=
      ⟨S ^ 2 - 6 * S * e - 3 * S - 6 * e ^ 2 - 6 * e - 2, by linear_combination h⟩
    norm_num at h6
  have hr : r = S + 2 * e := by linarith
  subst hr
  refine ⟨⟨S - 3 * e, e⟩, ?_, ?_⟩
  · rw [Zsqrtd.norm_def]
    exact mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) (by linear_combination -h)
  · ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

/-- `x ^ 2 - 15 y ^ 2 = -7 ^ n` has no solution at odd `n`: modulo five the right side is two or
three, and neither is a square. Decide site: one, the fixed statements on `ZMod 5`: no square is
two or three, `15 = 0`, `7 ^ 2 = -1`, `-7 = 3`, `-(-1 * 7) = 2`. -/
theorem sq_sub_fifteen_sq_ne_neg_seven_pow (n : ℕ) (hn : Odd n) (X Y : ℤ) :
    X ^ 2 - 15 * Y ^ 2 ≠ -7 ^ n := by
  intro h
  obtain ⟨k, rfl⟩ := hn
  have hr : (∀ x : ZMod 5, x ^ 2 ≠ 2 ∧ x ^ 2 ≠ 3) ∧ (15 : ZMod 5) = 0 ∧ (7 : ZMod 5) ^ 2 = -1 ∧
      -(7 : ZMod 5) = 3 ∧ -(-1 * 7 : ZMod 5) = 2 := by decide
  have h5 := congrArg (Int.cast : ℤ → ZMod 5) h
  push_cast at h5
  rw [hr.2.1, zero_mul, sub_zero, pow_succ (7 : ZMod 5), pow_mul (7 : ZMod 5), hr.2.2.1] at h5
  rcases neg_one_pow_eq_or (ZMod 5) k with hk | hk
  · rw [hk, one_mul, hr.2.2.2.1] at h5
    exact (hr.1 _).2 h5
  · rw [hk, hr.2.2.2.2] at h5
    exact (hr.1 _).1 h5

/-- The norm law of the pair `(2, 3)` with `μ = -3` removed: `μ = -6` at odd `n`, `μ = -2` at
even `n`. -/
theorem two_three_norm_mu (n : ℕ) (μ Q B qy ay : ℤ) (hμ : μ ≤ -1) (hd : μ ∣ 6)
    (hc : IsCoprime Q B) (hq : 3 * qy = μ * (Q - 3 * B)) (ha : 2 * ay = -(μ * B))
    (hn : μ * (2 * Q ^ 2 - 6 * Q * B - 3 * B ^ 2) = 6 * 7 ^ n) :
    (μ = -6 ∧ Odd n) ∨ (μ = -2 ∧ Even n) := by
  rcases two_three_norm_parity n μ Q B qy ay hμ hd hc hq ha hn with ⟨h6 | h3, hodd⟩ | h2
  · exact Or.inl ⟨h6, hodd⟩
  · exfalso
    subst h3
    have h2B : (2 : ℤ) ∣ 3 * B := ⟨ay, by linarith⟩
    rcases Int.prime_two.dvd_or_dvd h2B with h' | h'
    · norm_num at h'
    · obtain ⟨b, rfl⟩ := h'
      exact sq_sub_fifteen_sq_ne_neg_seven_pow n hodd (Q - 3 * b) b
        (mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) (by linear_combination -hn))
  · exact Or.inr h2

/-- At a level `a ≥ 2` the class `(2, 3)` has `μ = -6` with `a` even or `μ = -2` with `a` odd. -/
theorem pair_two_three_level_mu (a : ℕ) (ha : 2 ≤ a) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1)) (h : den (x ++ [2, 3] ++ y) = 7 ^ a) :
    ∃ μ : ℤ, (μ = -6 ∧ Even a ∨ μ = -2 ∧ Odd a) ∧
      3 * (mat y).q = μ * ((mat x).q - 3 * (mat x).b) ∧ 2 * (mat y).a = -(μ * (mat x).b) ∧
      μ * (2 * (mat x).q ^ 2 - 6 * (mat x).q * (mat x).b - 3 * (mat x).b ^ 2)
        = 6 * 7 ^ (a - 1) := by
  obtain ⟨μ, hμ, hd6, -, -, -, hq, ha', hn⟩ := pair_two_three_window a ha x y hx hy hd h
  refine ⟨μ, ?_, hq, ha', hn⟩
  rcases two_three_norm_mu (a - 1) μ _ _ _ _ hμ hd6 (isCoprime_mat_b_q x).symm hq ha' hn with
    ⟨h1, k, hk⟩ | ⟨h1, k, hk⟩
  · exact Or.inl ⟨h1, k + 1, by omega⟩
  · exact Or.inr ⟨h1, k, by omega⟩

/-- The root of the pair `(2, 3)` at a level `a ≥ 2`: with `k = (a - 1) / 2`,
`(2 q - 3 b) + b √15 = g c u` where `g = (8 + √15) ^ k` on the branch `q ≡ 2 b` and
`g = (8 - √15) ^ k` on the branch `q ≡ b`, `c = 1 ± √15` (the sign of the branch) at even `a` and
`c = 3 + √15` at odd `a`, and `u` is plus or minus a power `m` of `4 + √15`. -/
theorem pair_two_three_root_form (a : ℕ) (ha : 2 ≤ a) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1)) (h : den (x ++ [2, 3] ++ y) = 7 ^ a) :
    ∃ (m : ℤ) (u : Pell.Solution₁ 15) (g c : ℤ√15), (u = fourOne ^ m ∨ u = -fourOne ^ m) ∧
      ((g = (⟨8, 1⟩ : ℤ√15) ^ ((a - 1) / 2) ∧ (7 : ℤ) ∣ (mat x).q - 2 * (mat x).b ∧
          (Even a ∧ c = ⟨1, 1⟩ ∨ Odd a ∧ c = ⟨3, 1⟩)) ∨
        (g = (⟨8, -1⟩ : ℤ√15) ^ ((a - 1) / 2) ∧ (7 : ℤ) ∣ (mat x).q - (mat x).b ∧
          (Even a ∧ c = ⟨1, -1⟩ ∨ Odd a ∧ c = ⟨3, 1⟩))) ∧
      (⟨2 * (mat x).q - 3 * (mat x).b, (mat x).b⟩ : ℤ√15) = g * c * (u : ℤ√15) := by
  obtain ⟨μ, hμ, -, -, hn⟩ := pair_two_three_level_mu a ha x y hx hy hd h
  have hbr := pair_two_three_branch a ha x y hx hy hd h
  have hcop : IsCoprime (mat x).q (mat x).b := (isCoprime_mat_b_q x).symm
  generalize (mat x).q = Q at hn hbr hcop ⊢
  generalize (mat x).b = B at hn hbr hcop ⊢
  have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hzn : (⟨2 * Q - 3 * B, B⟩ : ℤ√15).norm = 2 * (2 * Q ^ 2 - 6 * Q * B - 3 * B ^ 2) := by
    rw [Zsqrtd.norm_def]; ring
  obtain ⟨k, hk⟩ : ∃ k, k = (a - 1) / 2 := ⟨_, rfl⟩
  rw [← hk]
  have hlev : (Even a ∧ (⟨2 * Q - 3 * B, B⟩ : ℤ√15).norm = -14 * 49 ^ k) ∨
      (Odd a ∧ (⟨2 * Q - 3 * B, B⟩ : ℤ√15).norm = -6 * 49 ^ k) := by
    rcases hμ with ⟨rfl, he⟩ | ⟨rfl, ho⟩
    · refine Or.inl ⟨he, ?_⟩
      have h7 : (7 : ℤ) ^ (a - 1) = 7 * 49 ^ k := by
        obtain ⟨j, hj⟩ := he
        rw [show a - 1 = 2 * k + 1 by omega, pow_succ, pow_mul]
        ring
      rw [hzn]
      exact mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) (by linear_combination -hn - 6 * h7)
    · refine Or.inr ⟨ho, ?_⟩
      have h7 : (7 : ℤ) ^ (a - 1) = 49 ^ k := by
        obtain ⟨j, hj⟩ := ho
        rw [show a - 1 = 2 * k by omega, pow_mul]
        ring
      rw [hzn]
      linear_combination -hn - 6 * h7
  have h7f : (7 : ℤ) ∣ 2 * Q ^ 2 - 6 * Q * B - 3 * B ^ 2 := by
    have h' : (7 : ℤ) ∣ μ * (2 * Q ^ 2 - 6 * Q * B - 3 * B ^ 2) := by
      rw [hn]; exact dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega)) _
    rcases hp.dvd_or_dvd h' with h'' | h''
    · exfalso
      rcases hμ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num at h''
    · exact h''
  have h7B : ¬ (7 : ℤ) ∣ B := by
    intro hB7
    have hQ2 : (7 : ℤ) ∣ 2 * Q ^ 2 := by
      have e : 2 * Q ^ 2 = (2 * Q ^ 2 - 6 * Q * B - 3 * B ^ 2) + B * (6 * Q + 3 * B) := by ring
      rw [e]; exact dvd_add h7f (dvd_mul_of_dvd_left hB7 _)
    rcases hp.dvd_or_dvd hQ2 with h2 | h2
    · norm_num at h2
    · exact hp.not_isUnit (hcop.isUnit_of_dvd' (hp.dvd_of_dvd_pow h2) hB7)
  have hN : (49 : ℤ) ^ k ∣ (⟨2 * Q - 3 * B, B⟩ : ℤ√15).norm := by
    rcases hlev with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> exact dvd_mul_left _ _
  have hN0 : (49 : ℤ) ^ k ≠ 0 := by positivity
  have hunit : ∀ (g c v : ℤ√15), v.norm = 1 → (⟨2 * Q - 3 * B, B⟩ : ℤ√15) = g * (c * v) →
      ∃ (m : ℤ) (u : Pell.Solution₁ 15), (u = fourOne ^ m ∨ u = -fourOne ^ m) ∧
        (⟨2 * Q - 3 * B, B⟩ : ℤ√15) = g * c * (u : ℤ√15) := by
    intro g c v hv hz
    obtain ⟨m, u, hu, hvu⟩ := norm_one_eq_zpow_fifteen v hv
    exact ⟨m, u, hu, by rw [hz, hvu]; ring⟩
  rcases hbr with hb | hb
  · have hz : ¬ (7 : ℤ) ∣ (⟨2 * Q - 3 * B, B⟩ : ℤ√15).re - (⟨2 * Q - 3 * B, B⟩ : ℤ√15).im := by
      intro h'
      apply h7B
      have e : (⟨2 * Q - 3 * B, B⟩ : ℤ√15).re - (⟨2 * Q - 3 * B, B⟩ : ℤ√15).im
          = 2 * (Q - B) - 2 * B := by
        simp only; ring
      rw [e] at h'
      have h2B : (7 : ℤ) ∣ 2 * B := by
        have e2 : 2 * B = 2 * (Q - B) - (2 * (Q - B) - 2 * B) := by ring
        rw [e2]; exact dvd_sub (dvd_mul_of_dvd_right hb 2) h'
      rcases hp.dvd_or_dvd h2B with h2 | h2
      · norm_num at h2
      · exact h2
    obtain ⟨w, hzw, hnw, hw7⟩ := descent_eight_sub k _ hz hN
    rcases hlev with ⟨he, e⟩ | ⟨ho, e⟩
    · have hw : w.norm = -14 := mul_left_cancel₀ hN0 (by linear_combination e - hnw)
      obtain ⟨v, hv, hwv⟩ := norm_neg_fourteen_eq_sub w hw hw7
      obtain ⟨m, u, hu, hzu⟩ :=
        hunit ((⟨8, -1⟩ : ℤ√15) ^ k) ⟨1, -1⟩ v hv (by rw [hzw, hwv])
      exact ⟨m, u, _, _, hu, Or.inr ⟨rfl, hb, Or.inl ⟨he, rfl⟩⟩, hzu⟩
    · have hw : w.norm = -6 := mul_left_cancel₀ hN0 (by linear_combination e - hnw)
      obtain ⟨v, hv, hwv⟩ := norm_neg_six_eq w hw
      obtain ⟨m, u, hu, hzu⟩ :=
        hunit ((⟨8, -1⟩ : ℤ√15) ^ k) ⟨3, 1⟩ v hv (by rw [hzw, hwv])
      exact ⟨m, u, _, _, hu, Or.inr ⟨rfl, hb, Or.inr ⟨ho, rfl⟩⟩, hzu⟩
  · have hz : ¬ (7 : ℤ) ∣ (⟨2 * Q - 3 * B, B⟩ : ℤ√15).re + (⟨2 * Q - 3 * B, B⟩ : ℤ√15).im := by
      intro h'
      apply h7B
      have e : (⟨2 * Q - 3 * B, B⟩ : ℤ√15).re + (⟨2 * Q - 3 * B, B⟩ : ℤ√15).im
          = 2 * (Q - 2 * B) + 2 * B := by
        simp only; ring
      rw [e] at h'
      have h2B : (7 : ℤ) ∣ 2 * B := by
        have e2 : 2 * B = (2 * (Q - 2 * B) + 2 * B) - 2 * (Q - 2 * B) := by ring
        rw [e2]; exact dvd_sub h' (dvd_mul_of_dvd_right hb 2)
      rcases hp.dvd_or_dvd h2B with h2 | h2
      · norm_num at h2
      · exact h2
    obtain ⟨w, hzw, hnw, hw7⟩ := descent_eight_add k _ hz hN
    rcases hlev with ⟨he, e⟩ | ⟨ho, e⟩
    · have hw : w.norm = -14 := mul_left_cancel₀ hN0 (by linear_combination e - hnw)
      obtain ⟨v, hv, hwv⟩ := norm_neg_fourteen_eq_add w hw hw7
      obtain ⟨m, u, hu, hzu⟩ :=
        hunit ((⟨8, 1⟩ : ℤ√15) ^ k) ⟨1, 1⟩ v hv (by rw [hzw, hwv])
      exact ⟨m, u, _, _, hu, Or.inl ⟨rfl, hb, Or.inl ⟨he, rfl⟩⟩, hzu⟩
    · have hw : w.norm = -6 := mul_left_cancel₀ hN0 (by linear_combination e - hnw)
      obtain ⟨v, hv, hwv⟩ := norm_neg_six_eq w hw
      obtain ⟨m, u, hu, hzu⟩ :=
        hunit ((⟨8, 1⟩ : ℤ√15) ^ k) ⟨3, 1⟩ v hv (by rw [hzw, hwv])
      exact ⟨m, u, _, _, hu, Or.inl ⟨rfl, hb, Or.inr ⟨ho, rfl⟩⟩, hzu⟩

/-- The member `x = [1]`, `y = [1, 3]` of the class `(2, 3)` at `a = 2`
(`pair_insertion_witness_two`) has the row `(1, 1)` and the root
`-1 + √15 = (8 - √15) ^ 0 (1 - √15) (-(4 + √15) ^ 0)`, of norm `-2 * 7`. -/
theorem pair_two_three_root_witness : (mat [1]).q = 1 ∧ (mat [1]).b = 1 ∧
    (⟨2 * (mat [1]).q - 3 * (mat [1]).b, (mat [1]).b⟩ : ℤ√15).norm = -(2 * 7 ^ (2 - 1)) ∧
    (⟨2 * (mat [1]).q - 3 * (mat [1]).b, (mat [1]).b⟩ : ℤ√15) =
      (⟨8, -1⟩ : ℤ√15) ^ ((2 - 1) / 2) * ⟨1, -1⟩ *
        ((-fourOne ^ (0 : ℤ) : Pell.Solution₁ 15) : ℤ√15) := by
  have hq : (mat [1]).q = 1 := rfl
  have hb : (mat [1]).b = 1 := rfl
  refine ⟨hq, hb, ?_, ?_⟩
  · rw [hq, hb, Zsqrtd.norm_def]; norm_num
  · have hu : ((-fourOne ^ (0 : ℤ) : Pell.Solution₁ 15) : ℤ√15) = -1 := by
      rw [zpow_zero]
      ext
      · change (-1 : Pell.Solution₁ 15).x = (-1 : ℤ√15).re
        rw [Pell.Solution₁.x_neg, Pell.Solution₁.x_one]
        simp
      · change (-1 : Pell.Solution₁ 15).y = (-1 : ℤ√15).im
        rw [Pell.Solution₁.y_neg, Pell.Solution₁.y_one]
        simp
    rw [hq, hb, hu]
    ext <;> simp

/-- No power `(8 + √15) ^ p`, `p ≥ 1`, is a multiple of `(8 - √15) ^ p`. Decide site: one, the fixed
equalities `1 * 1 = 15`, `8 + 1 * 1 = 2`, `8 + -1 * 1 = 0`, `2 * 4 = 1` in `ZMod 7`. -/
theorem eight_add_pow_not_associated (p : ℕ) (hp : 1 ≤ p) (u : ℤ√15) :
    (⟨8, 1⟩ : ℤ√15) ^ p ≠ u * (⟨8, -1⟩ : ℤ√15) ^ p := by
  intro h
  have : Fact (1 < 7) := ⟨by norm_num⟩
  have hr : (1 : ZMod 7) * 1 = ((15 : ℤ) : ZMod 7) ∧ (8 : ZMod 7) + 1 * 1 = 2 ∧
      (8 : ZMod 7) + -1 * 1 = 0 ∧ (2 : ZMod 7) * 4 = 1 := by decide
  let φ : ℤ√15 →+* ZMod 7 := Zsqrtd.lift ⟨1, hr.1⟩
  have h1 : φ ⟨8, 1⟩ = 2 := by
    simp only [φ, Zsqrtd.lift_apply_apply]
    push_cast
    exact hr.2.1
  have h2 : φ ⟨8, -1⟩ = 0 := by
    simp only [φ, Zsqrtd.lift_apply_apply]
    push_cast
    exact hr.2.2.1
  have h6 : IsUnit ((2 : ZMod 7) ^ p) := (show IsUnit (2 : ZMod 7) from
    ⟨⟨2, 4, hr.2.2.2, by rw [mul_comm]; exact hr.2.2.2⟩, rfl⟩).pow p
  have hφ := congrArg φ h
  rw [map_pow, map_mul, map_pow, h1, h2, zero_pow (by omega), mul_zero] at hφ
  exact h6.ne_zero hφ

end ZarembaSeven

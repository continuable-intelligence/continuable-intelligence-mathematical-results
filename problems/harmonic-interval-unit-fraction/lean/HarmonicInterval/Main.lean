import HarmonicInterval.Statement
import HarmonicInterval.Asymptotic

set_option autoImplicit false

namespace HarmonicInterval

/-- The fraction `(a + b) / (b + 1 - a)`. -/
def ratio (a b : ℕ) : ℚ := ((a + b : ℕ) : ℚ) / ((b + 1 - a : ℕ) : ℚ)

/-- The length of the interval is the denominator of the fraction times a common divisor. -/
theorem exists_length_eq {a b G : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hG : Nat.gcd (2 * a - 1) (2 * b + 1) ≤ G) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ G ∧ b + 1 - a = d * (ratio a b).den := by
  have hN : 0 < b + 1 - a := by omega
  refine ⟨Nat.gcd (a + b) (b + 1 - a), Nat.gcd_pos_of_pos_right _ hN, le_trans ?_ hG, ?_⟩
  · refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) (Nat.dvd_gcd ?_ ?_)
    · have h := Nat.dvd_sub (Nat.gcd_dvd_left (a + b) (b + 1 - a))
        (Nat.gcd_dvd_right (a + b) (b + 1 - a))
      have e : a + b - (b + 1 - a) = 2 * a - 1 := by omega
      rwa [e] at h
    · have h := Nat.dvd_add (Nat.gcd_dvd_left (a + b) (b + 1 - a))
        (Nat.gcd_dvd_right (a + b) (b + 1 - a))
      have e : a + b + (b + 1 - a) = 2 * b + 1 := by omega
      rwa [e] at h
  · have h : (ratio a b).den = (b + 1 - a) / Nat.gcd (a + b) (b + 1 - a) := by
      have e : ratio a b = mkRat ((a + b : ℕ) : ℤ) (b + 1 - a) := by
        rw [Rat.mkRat_eq_div]
        rfl
      rw [e, Rat.den_mkRat, if_neg hN.ne', Int.natAbs_natCast, Nat.gcd_comm]
    rw [h, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

/-- The scaled error is the quality of the fraction times the square of the common divisor. -/
theorem err_eq {a b d : ℕ} (hab : a ≤ b) (hd : b + 1 - a = d * (ratio a b).den)
    (he : 0 ≤ err a b) :
    err a b = (d : ℝ) ^ 2 * (((ratio a b).den : ℝ) ^ 2 * |cothHalf - (ratio a b : ℚ)|) := by
  have hNpos : 0 < b + 1 - a := by omega
  have hN : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) + 1 - a := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hNR : (0 : ℝ) < (b : ℝ) + 1 - a := by
    rw [← hN]
    exact_mod_cast hNpos
  have hr : ((ratio a b : ℚ) : ℝ) = ((a : ℝ) + b) / ((b : ℝ) + 1 - a) := by
    unfold ratio
    push_cast [← hN]
    rfl
  have hdR : (b : ℝ) + 1 - a = d * ((ratio a b).den : ℝ) := by
    rw [← hN, hd]
    push_cast
    rfl
  have h1 : err a b = ((b : ℝ) + 1 - a) ^ 2 * (cothHalf - (ratio a b : ℚ)) := by
    rw [hr]
    unfold err
    field_simp
  have h2 : 0 ≤ cothHalf - ((ratio a b : ℚ) : ℝ) := by
    rw [h1] at he
    exact nonneg_of_mul_nonneg_right he (by positivity)
  rw [h1, abs_of_nonneg h2, hdR]
  ring

/-- The right end of the interval is bounded by the left end. -/
theorem le_three_mul {a b k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 1) : b ≤ 4 * a := by
  have hs := sum_real hk
  have hu := log_upper ha hab
  rw [hs] at hu
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h1 : 1 / (6 * (2 * (a : ℝ) - 1) ^ 2) ≤ 1 / 6 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    nlinarith
  have h2 : 0 ≤ 1 / (6 * (2 * (b : ℝ) + 1) ^ 2) := by positivity
  have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
  have hq : (0 : ℝ) < 2 * a - 1 := by linarith
  have hp : (0 : ℝ) < 2 * b + 1 := by positivity
  have h4 : Real.log (2 * b + 1) ≤ Real.log (2 * a - 1) + 1 + 1 / 6 := by linarith
  have h5 : Real.log (2 * (b : ℝ) + 1) ≤ Real.log ((2 * a - 1) * 4) := by
    rw [Real.log_mul hq.ne' (by norm_num)]
    have e1 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have e2 := Real.log_two_gt_d9
    linarith
  have h6 := (Real.log_le_log_iff hp (by positivity)).1 h5
  have h7 : (b : ℝ) ≤ 4 * a := by linarith
  exact_mod_cast h7

/-- The main theorem. -/
theorem main : Statement := by
  intro G
  obtain ⟨D, hD⟩ := exists_den_bound (1 / (64 * ((G : ℝ) ^ 2 + 1))) (by positivity)
  obtain ⟨D', hD'⟩ := exists_nat_ge D
  set L : ℕ := bigA + 2 * (G * D') + 2
  refine Set.Finite.subset (Finset.finite_toSet (Finset.Icc 0 L ×ˢ Finset.Icc 0 (4 * L))) ?_
  rintro ⟨a, b⟩ ⟨ha, hab, hG, k, hk0, hk⟩
  simp only at ha hab hG hk
  have hb := le_three_mul ha hab hk
  have haL : a ≤ L := by
    by_contra hlt
    push Not at hlt
    have hbig : bigA ≤ a := by omega
    obtain ⟨he1, he2⟩ := err_bounds hbig hab hk0 hk
    obtain ⟨d, hd1, hdG, hd⟩ := exists_length_eq ha hab hG
    have he := err_eq hab hd (by linarith)
    set Q : ℝ := ((ratio a b).den : ℝ) ^ 2 * |cothHalf - (ratio a b : ℚ)| with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hdGR : (d : ℝ) ≤ G := by exact_mod_cast hdG
    have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd1R
    have hdG2 : (d : ℝ) ^ 2 ≤ (G : ℝ) ^ 2 := by gcongr
    have q1 : 1 / (64 * ((G : ℝ) ^ 2 + 1)) ≤ Q := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have q2 : Q < 1 / 2 := by nlinarith
    have h1 := (hD _ q1 q2).trans hD'
    have h2 : (ratio a b).den ≤ D' := by exact_mod_cast h1
    have h3 : b + 1 - a ≤ G * D' := by
      rw [hd]
      exact Nat.mul_le_mul hdG h2
    have h4 := two_mul_le hbig hab hk0 hk
    omega
  simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
  omega

end HarmonicInterval

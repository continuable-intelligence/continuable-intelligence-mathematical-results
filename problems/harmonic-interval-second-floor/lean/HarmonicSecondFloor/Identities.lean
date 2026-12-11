import HarmonicSecondFloor.Ratio

set_option autoImplicit false

namespace HarmonicSecondFloor

/-- The number `(e + 1) / (e - 1)` is the hyperbolic cotangent of one half. -/
theorem cothHalf_eq : cothHalf = Real.cosh (1 / 2) / Real.sinh (1 / 2) := by
  have ht : 1 < Real.exp (1 / 2) := Real.one_lt_exp_iff.2 (by norm_num)
  have h1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]
    norm_num
  have h2 : Real.exp (-(1 / 2)) = (Real.exp (1 / 2))⁻¹ := Real.exp_neg _
  unfold cothHalf
  rw [Real.cosh_eq, Real.sinh_eq, h1, h2]
  generalize Real.exp (1 / 2) = t at ht
  have ht0 : t ≠ 0 := by linarith
  have h3 : t * t - 1 ≠ 0 := by nlinarith
  have h4 : (t - t⁻¹) / 2 ≠ 0 := by
    have : (t - t⁻¹) / 2 = (t * t - 1) / (2 * t) := by field_simp
    rw [this]
    exact div_ne_zero h3 (by positivity)
  rw [div_eq_div_iff h3 h4]
  field_simp

/-- The two greatest common divisors agree. -/
theorem gcd_eq {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Nat.gcd (a + b) (b + 1 - a) = Nat.gcd (2 * a - 1) (2 * b + 1) := by
  refine Nat.dvd_antisymm (Nat.dvd_gcd ?_ ?_) (Nat.dvd_gcd ?_ ?_)
  · have h := Nat.dvd_sub (Nat.gcd_dvd_left (a + b) (b + 1 - a))
      (Nat.gcd_dvd_right (a + b) (b + 1 - a))
    rwa [show a + b - (b + 1 - a) = 2 * a - 1 by omega] at h
  · have h := Nat.dvd_add (Nat.gcd_dvd_left (a + b) (b + 1 - a))
      (Nat.gcd_dvd_right (a + b) (b + 1 - a))
    rwa [show a + b + (b + 1 - a) = 2 * b + 1 by omega] at h
  all_goals
    have h1 := Nat.gcd_dvd_left (2 * a - 1) (2 * b + 1)
    have h2 := Nat.gcd_dvd_right (2 * a - 1) (2 * b + 1)
    have hodd : Nat.Coprime (Nat.gcd (2 * a - 1) (2 * b + 1)) 2 := by
      refine Nat.Coprime.coprime_dvd_left h2 ?_
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      omega
  · have h := Nat.dvd_add h1 h2
    rw [show 2 * a - 1 + (2 * b + 1) = 2 * (a + b) by omega] at h
    exact hodd.dvd_of_dvd_mul_left h
  · have h := Nat.dvd_sub h2 h1
    rw [show 2 * b + 1 - (2 * a - 1) = 2 * (b + 1 - a) by omega] at h
    exact hodd.dvd_of_dvd_mul_left h

/-- The length is the denominator of the fraction times the greatest common divisor. -/
theorem length_eq {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b + 1 - a = Nat.gcd (2 * a - 1) (2 * b + 1) * (ratio a b).den := by
  obtain ⟨d, hd1, -, hd⟩ := exists_length_eq ha hab le_rfl
  have hN0 : ((b + 1 - a : ℕ) : ℚ) ≠ 0 := by
    have : b + 1 - a ≠ 0 := by omega
    exact_mod_cast this
  have hden0 : ((ratio a b).den : ℚ) ≠ 0 := by
    exact_mod_cast (ratio a b).den_nz
  have hM : ((a + b : ℕ) : ℚ) = d * (ratio a b).num := by
    have h1 : ratio a b * ((b + 1 - a : ℕ) : ℚ) = ((a + b : ℕ) : ℚ) := by
      unfold ratio
      exact div_mul_cancel₀ _ hN0
    have h2 : ratio a b * ((ratio a b).den : ℚ) = (ratio a b).num := Rat.mul_den_eq_num _
    rw [← h1, hd, Nat.cast_mul, ← h2]
    ring
  have hM' : ((a + b : ℕ) : ℤ) = d * (ratio a b).num := by exact_mod_cast hM
  have hM'' : a + b = d * (ratio a b).num.natAbs := by
    have := congrArg Int.natAbs hM'
    rwa [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at this
  have hg : Nat.gcd (a + b) (b + 1 - a) = d := by
    rw [hd]
    conv_lhs => rw [hM'']
    rw [Nat.gcd_mul_left, (ratio a b).reduced, mul_one]
  rw [← gcd_eq ha hab, hg]
  exact hd

/-- The facts of the note on the size of a solution. -/
theorem size_of_large {a b k : ℕ} (ha : bigA ≤ a) (hab : a ≤ b) (hk0 : 1 ≤ k)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 1) :
    b + 1 - a < 2 * k ∧ 2 * a ≤ b ∧ b ≤ 4 * a ∧ b ^ 3 < 512 * k := by
  obtain ⟨hT, h8⟩ := bigA_le ha
  have ha1 : 1 ≤ a := by omega
  have h2 := two_mul_le ha hab hk0 hk
  exact ⟨length_lt ha1 hk0 (half_le ha1 hab hk0 hk) hab (by omega) hk, h2,
    le_three_mul ha1 hab hk, cube_lt ha1 hk0 h2 (by omega) hk⟩

end HarmonicSecondFloor

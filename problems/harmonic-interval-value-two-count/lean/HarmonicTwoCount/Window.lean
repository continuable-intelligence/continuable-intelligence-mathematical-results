import HarmonicIntervalTwo.Main
import HarmonicTwoCount.Statement
import HarmonicTwoCount.Sharp
import HarmonicTwoCount.Conv

/-!
# The window of a far solution

For a solution `[a, b]` with `bigA ≤ a`, the fraction `(a + b) / (b + 1 - a)` is a convergent
`P (n+1) / Q (n+1)` of `coth 1` (`far_conv`, from `err < 2/3` and `exists_conv_of_quality`), and
`err a b = d² · qual n` with `d = gcd (2a - 1) (2b + 1)` (`err_eq_qual`). With `m = 2 n + 3`,
`s = sinh 2 / 6`, `R = m + fpart n = 1 / qual n`:

`m³ (d² - s (m + 2/m)) - 6 s = s (m² (m · fpart n - 2) - 6) + m³ R (err - s)`,

so by `second_order` and `err_sharp`, with `a ≥ Q (n+1) / 9`,
`|m³ (d² - s (m + 2/m)) - sinh 2| ≤ 33 / m + 21636 m³ (m + 2) / Q (n+1)` (`window`):
`33 ≥ 54 · 61/100`, `21636 = 9 · 2404`.

`gcd_eq` and `length_eq` are copied from `HarmonicSecondFloor/Identities.lean` of the same authors
(namespace changed).
-/

set_option autoImplicit false

namespace HarmonicTwoCount

open HarmonicIntervalTwo (P Q seqK2 cothOne ratio exists_length_eq err err_eq err_bounds bigA
  bigA_le le_nine_mul two_mul_le Q_step Q_nonneg)

/-- The greatest common divisor attached to an interval. -/
def divisor (x : ℕ × ℕ) : ℕ := Nat.gcd (2 * x.1 - 1) (2 * x.2 + 1)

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

theorem divisor_pos {x : ℕ × ℕ} (hx : x ∈ solutions) : 1 ≤ divisor x := by
  have h1 := hx.1
  exact Nat.gcd_pos_of_pos_left _ (by omega)

/-- `err = d² · (quality of the fraction)` for a solution with large `a`. -/
theorem sq_divisor {x : ℕ × ℕ} (hx : x ∈ solutions) (ha : bigA ≤ x.1) :
    err x.1 x.2 = (divisor x : ℝ) ^ 2 *
      (((ratio x.1 x.2).den : ℝ) ^ 2 * |cothOne - (ratio x.1 x.2 : ℚ)|) := by
  obtain ⟨h1, hab, k, hk0, hk⟩ := hx
  have he := (err_bounds ha hab hk0 hk).1
  exact err_eq hab (length_eq h1 hab) (by linarith)

/-- The fraction of a solution with large `a` is a convergent. -/
theorem far_conv {x : ℕ × ℕ} (hx : x ∈ solutions) (ha : bigA ≤ x.1) :
    ∃ n : ℕ, ((ratio x.1 x.2).den : ℤ) = Q (n + 1) ∧ (ratio x.1 x.2).num = P (n + 1) := by
  have hd := sq_divisor hx ha
  obtain ⟨h1, hab, k, hk0, hk⟩ := hx
  obtain ⟨he1, he2⟩ := err_bounds ha hab hk0 hk
  have hd1R : (1 : ℝ) ≤ (divisor x : ℝ) := by exact_mod_cast divisor_pos ⟨h1, hab, k, hk0, hk⟩
  have hd2 : (1 : ℝ) ≤ (divisor x : ℝ) ^ 2 := one_le_pow₀ hd1R
  have hQ0 : 0 ≤ ((ratio x.1 x.2).den : ℝ) ^ 2 * |cothOne - (ratio x.1 x.2 : ℚ)| := by
    positivity
  refine exists_conv_of_quality _ ?_
  nlinarith

/-- The quality of the fraction of a solution is the quality of its convergent. -/
theorem quality_of_conv (ρ : ℚ) (n : ℕ) (hden : (ρ.den : ℤ) = Q (n + 1))
    (hnum : ρ.num = P (n + 1)) : (ρ.den : ℝ) ^ 2 * |cothOne - ρ| = qual n := by
  have hQ := Q_succ_pos n
  have hdR : (ρ.den : ℝ) = Q (n + 1) := by exact_mod_cast hden
  have hnR : (ρ.num : ℝ) = P (n + 1) := by exact_mod_cast hnum
  have hr : (ρ : ℝ) = (P (n + 1) : ℝ) / Q (n + 1) := by
    rw [Rat.cast_def, hnR, hdR]
  rw [hr, hdR, qual]
  have e : cothOne - (P (n + 1) : ℝ) / Q (n + 1)
      = ((Q (n + 1) : ℝ) * cothOne - P (n + 1)) / Q (n + 1) := by
    field_simp
  rw [e, abs_div, abs_of_pos hQ]
  field_simp

theorem err_eq_qual {x : ℕ × ℕ} {n : ℕ} (hx : x ∈ solutions) (ha : bigA ≤ x.1)
    (hden : ((ratio x.1 x.2).den : ℤ) = Q (n + 1)) (hnum : (ratio x.1 x.2).num = P (n + 1)) :
    err x.1 x.2 = (divisor x : ℝ) ^ 2 * qual n := by
  rw [sq_divisor hx ha, quality_of_conv _ n hden hnum]

/-- The algebra of the window. -/
theorem window_alg {m f e s d2 a q : ℝ} (hm : 9 ≤ m) (hf0 : 0 ≤ f) (hf2 : f ≤ 2) (hs0 : 0 < s)
    (hs : s < 61 / 100) (hd : d2 = e * (m + f)) (hsec : |m ^ 2 * (m * f - 2) - 6| ≤ 54 / m)
    (he : |e - s| ≤ 2404 / a) (ha : 0 < a) (hq : 0 < q) (haq : q ≤ 9 * a) :
    |m ^ 3 * (d2 - s * (m + 2 / m)) - 6 * s| ≤ 33 / m + 21636 * m ^ 3 * (m + 2) / q := by
  have hm0 : 0 < m := by linarith
  have hid : m ^ 3 * (d2 - s * (m + 2 / m)) - 6 * s
      = s * (m ^ 2 * (m * f - 2) - 6) + m ^ 3 * (m + f) * (e - s) := by
    rw [hd]
    field_simp
    ring
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos hs0]
    calc s * |m ^ 2 * (m * f - 2) - 6| ≤ s * (54 / m) := mul_le_mul_of_nonneg_left hsec hs0.le
      _ = s * 54 / m := by ring
      _ ≤ 33 / m := by
        rw [div_le_div_iff_of_pos_right hm0]
        linarith
  · rw [abs_mul, abs_of_pos (by positivity : 0 < m ^ 3 * (m + f))]
    have h1 : 2404 / a ≤ 21636 / q := by
      rw [div_le_div_iff₀ ha hq]
      linarith
    calc m ^ 3 * (m + f) * |e - s| ≤ m ^ 3 * (m + 2) * (21636 / q) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (he.trans h1) (abs_nonneg _) (by positivity)
      _ = 21636 * m ^ 3 * (m + 2) / q := by ring

/-- The window of a far solution with index `n ≥ 3`. -/
theorem window {x : ℕ × ℕ} {n : ℕ} (hx : x ∈ solutions) (ha : bigA ≤ x.1)
    (hden : ((ratio x.1 x.2).den : ℤ) = Q (n + 1)) (hnum : (ratio x.1 x.2).num = P (n + 1))
    (hn : 3 ≤ n) :
    |(2 * (n : ℝ) + 3) ^ 3 * ((divisor x : ℝ) ^ 2 - limitErr * ((2 * n + 3) + 2 / (2 * n + 3)))
        - 6 * limitErr|
      ≤ 33 / (2 * (n : ℝ) + 3) + 21636 * (2 * (n : ℝ) + 3) ^ 3 * ((2 * n + 3) + 2) / Q (n + 1) := by
  have hq := err_eq_qual hx ha hden hnum
  have hlen := length_eq hx.1 hx.2.1
  obtain ⟨h1, hab, k, hk0, hk⟩ := hx
  have hs := err_sharp ha hab hk0 hk
  have hb := le_nine_mul h1 hab hk
  obtain ⟨s1, s2⟩ := limitErr_bounds
  have hQ := Q_succ_pos n
  have hex := quality_exact n
  have hqpos := qual_pos n
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have haR : (0 : ℝ) < x.1 := by
    have : 0 < x.1 := by omega
    exact_mod_cast this
  have haq : (Q (n + 1) : ℝ) ≤ 9 * x.1 := by
    have h2 : ((ratio x.1 x.2).den : ℤ) ≤ (x.2 + 1 - x.1 : ℕ) := by
      rw [hlen]
      push_cast
      exact le_mul_of_one_le_left (by positivity)
        (by exact_mod_cast divisor_pos ⟨h1, hab, k, hk0, hk⟩)
    have h3 : x.2 + 1 - x.1 ≤ 9 * x.1 := by omega
    have h4 : Q (n + 1) ≤ 9 * (x.1 : ℤ) := by
      rw [← hden]
      exact h2.trans (by exact_mod_cast h3)
    exact_mod_cast h4
  refine window_alg (f := fpart n) (e := err x.1 x.2) (a := x.1) (by linarith) (fpart_nonneg n)
    (fpart_le_two n) (by linarith) s2 ?_ (second_order n hn) hs haR hQ haq
  rw [hq]
  have : (divisor x : ℝ) ^ 2 = (divisor x : ℝ) ^ 2 * (((2 * n + 3 : ℝ) + fpart n) * qual n) := by
    rw [hex, mul_one]
  linear_combination this

/-! ### Growth of the denominators -/

theorem Q_ge_pow (n : ℕ) : (3 : ℤ) ^ n ≤ Q (n + 1) := by
  induction n with
  | zero => simp [HarmonicIntervalTwo.Q]
  | succ n ih =>
    have h := Q_step n
    have h0 := Q_nonneg (n + 1)
    rw [pow_succ]
    nlinarith

/-- The explicit tail: for `n ≥ 32`, `2 · 21636 (2n+3)³ (2n+5) ≤ 3ⁿ`. The base `n = 32` is one
fixed numeral comparison (`norm_num`); the step is the polynomial identity
`3 (2n+3)³ (2n+5) - (2n+5)³ (2n+7) = 32k⁴ + 4256k³ + 212112k² + 4694712k + 38933802`
for `n = k + 32`. -/
theorem tail_pow (k : ℕ) :
    2 * 21636 * (2 * ((k : ℝ) + 32) + 3) ^ 3 * (2 * ((k : ℝ) + 32) + 5) ≤ 3 ^ (k + 32) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e1 : (3 : ℝ) ^ (k + 1 + 32) = 3 * 3 ^ (k + 32) := by ring
    have hpoly : 0 ≤ 32 * (k : ℝ) ^ 4 + 4256 * (k : ℝ) ^ 3 + 212112 * (k : ℝ) ^ 2
        + 4694712 * (k : ℝ) + 38933802 := by positivity
    have e2 : 3 * (2 * 21636 * (2 * ((k : ℝ) + 32) + 3) ^ 3 * (2 * ((k : ℝ) + 32) + 5))
        - 2 * 21636 * (2 * (((k + 1 : ℕ) : ℝ) + 32) + 3) ^ 3
          * (2 * (((k + 1 : ℕ) : ℝ) + 32) + 5)
        = 2 * 21636 * (32 * (k : ℝ) ^ 4 + 4256 * (k : ℝ) ^ 3 + 212112 * (k : ℝ) ^ 2
          + 4694712 * (k : ℝ) + 38933802) := by
      push_cast
      ring
    rw [e1]
    linarith

/-- For `n ≥ 32` the window has width at most `1`. -/
theorem window_le_one {n : ℕ} (hn : 32 ≤ n) :
    33 / (2 * (n : ℝ) + 3) + 21636 * (2 * (n : ℝ) + 3) ^ 3 * ((2 * n + 3) + 2) / Q (n + 1)
      ≤ 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 32 := ⟨n - 32, by omega⟩
  have h1 := tail_pow k
  have h2 : (3 : ℝ) ^ (k + 32) ≤ Q (k + 32 + 1) := by exact_mod_cast Q_ge_pow (k + 32)
  have hQ := Q_succ_pos (k + 32)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  push_cast
  have hA : 33 / (2 * ((k : ℝ) + 32) + 3) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hB : 21636 * (2 * ((k : ℝ) + 32) + 3) ^ 3 * (2 * ((k : ℝ) + 32) + 3 + 2)
      / (Q (k + 32 + 1) : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hQ]
    have e : 21636 * (2 * ((k : ℝ) + 32) + 3) ^ 3 * (2 * ((k : ℝ) + 32) + 3 + 2)
        = 1 / 2 * (2 * 21636 * (2 * ((k : ℝ) + 32) + 3) ^ 3 * (2 * ((k : ℝ) + 32) + 5)) := by
      ring
    rw [e]
    linarith
  linarith

end HarmonicTwoCount

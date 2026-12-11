import HarmonicIntervalTwo.Lambert

/-!
# Rational approximations of `coth 1` with quality below `2/3`

The convergents of `coth 1 = [1; 3, 5, 7, ...]` are written with explicit integer sequences `P`,
`Q` (no `GenContFract`). The main result, `exists_den_bound2`, is a step of Fatou type in
lattice form: a rational number `ρ` with `ε ≤ den(ρ)² |coth 1 - ρ| < 2/3` has a bounded
denominator. Every pair of integers is an integral combination of two consecutive convergents; if
the coefficient of the earlier one is not zero, the quality is at least `2/3` as soon as the
partial quotient is at least `5`; otherwise the number is the convergent itself, whose quality is
at most the reciprocal of the next partial quotient.
-/

set_option autoImplicit false

namespace HarmonicIntervalTwo

/-- Numerators of the convergents, shifted by one: `P 0 = 1`, `P 1 = 1`. -/
def P : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => (2 * n + 3) * P (n + 1) + P n

/-- Denominators of the convergents, shifted by one: `Q 0 = 0`, `Q 1 = 1`. -/
def Q : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => (2 * n + 3) * Q (n + 1) + Q n

theorem P_rec (n : ℕ) : P (n + 2) = (2 * n + 3) * P (n + 1) + P n := rfl

theorem Q_rec (n : ℕ) : Q (n + 2) = (2 * n + 3) * Q (n + 1) + Q n := rfl

theorem Q_nonneg_and_le : ∀ n : ℕ, 0 ≤ Q n ∧ Q n ≤ Q (n + 1)
  | 0 => by simp [Q]
  | n + 1 => by
    obtain ⟨h0, h1⟩ := Q_nonneg_and_le n
    refine ⟨h0.trans h1, ?_⟩
    rw [Q_rec]
    nlinarith

theorem Q_nonneg (n : ℕ) : 0 ≤ Q n := (Q_nonneg_and_le n).1

theorem Q_le_succ (n : ℕ) : Q n ≤ Q (n + 1) := (Q_nonneg_and_le n).2

theorem Q_mono : Monotone Q := monotone_nat_of_le_succ Q_le_succ

theorem Q_succ_ge (n : ℕ) : (n : ℤ) + 1 ≤ Q (n + 1) := by
  induction n with
  | zero => simp [Q]
  | succ n ih =>
    rw [Q_rec]
    have := Q_nonneg n
    push_cast
    nlinarith

theorem Q_step (n : ℕ) : (2 * n + 3) * Q (n + 1) ≤ Q (n + 2) := by
  rw [Q_rec]
  linarith [Q_nonneg n]

/-- The determinant of two consecutive convergents is `± 1`. -/
theorem det_sq : ∀ n : ℕ, (P (n + 1) * Q n - P n * Q (n + 1)) ^ 2 = 1
  | 0 => by simp [P, Q]
  | n + 1 => by
    have h := det_sq n
    rw [P_rec, Q_rec]
    linear_combination h

/-- Every pair of integers is an integral combination of two consecutive convergents. -/
theorem decomp (n : ℕ) (r s : ℤ) :
    ∃ u v : ℤ, r = u * P n + v * P (n + 1) ∧ s = u * Q n + v * Q (n + 1) := by
  set d := P (n + 1) * Q n - P n * Q (n + 1) with hd
  have h := det_sq n
  refine ⟨d * (s * P (n + 1) - r * Q (n + 1)), d * (r * Q n - s * P n), ?_, ?_⟩
  · linear_combination (-r) * h
  · linear_combination (-s) * h

/-- The remainders of the convergents: `Q n coth 1 - P n = (-1)^(n+1) K (n+1) / K 1`. -/
theorem delta_eq : ∀ n : ℕ,
    (Q n : ℝ) * cothOne - P n = (-1) ^ (n + 1) * seqK2 (n + 1) / seqK2 1
  | 0 => by
    have := seqK2_pos 1
    simp [P, Q]
    field_simp
  | 1 => by
    have h1 := seqK2_pos 1
    have h := seqK2_rec 0
    rw [cothOne_eq_div]
    simp [P, Q]
    field_simp
    push_cast at h
    linarith
  | n + 2 => by
    have h0 := delta_eq n
    have h1 := delta_eq (n + 1)
    have hr := seqK2_rec (n + 1)
    have hK := seqK2_pos 1
    rw [P_rec, Q_rec]
    push_cast
    have e : ((2 * (n : ℝ) + 3) * Q (n + 1) + Q n) * cothOne
        - ((2 * (n : ℝ) + 3) * P (n + 1) + P n)
        = (2 * (n : ℝ) + 3) * ((Q (n + 1) : ℝ) * cothOne - P (n + 1))
          + ((Q n : ℝ) * cothOne - P n) := by ring
    simp only [show n + 1 + 1 = n + 2 from rfl] at h1
    rw [e, h0, h1, show n + 2 + 1 = n + 3 from rfl]
    push_cast at hr
    rw [show n + 1 + 1 = n + 2 from rfl, show n + 1 + 2 = n + 3 from rfl] at hr
    field_simp
    linear_combination (-1 : ℝ) ^ (n + 1) * hr

/-- `K 1 = Q (n+1) K (n+1) + Q n K (n+2)`. -/
theorem K1_eq : ∀ n : ℕ, seqK2 1 = Q (n + 1) * seqK2 (n + 1) + Q n * seqK2 (n + 2)
  | 0 => by simp [Q]
  | n + 1 => by
    have h := K1_eq n
    have hr := seqK2_rec (n + 1)
    rw [Q_rec, show n + 1 + 2 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl]
    push_cast at hr ⊢
    rw [show n + 1 + 1 = n + 2 from rfl, show n + 1 + 2 = n + 3 from rfl] at hr
    linear_combination h + (Q (n + 1) : ℝ) * hr

/-- The quality of a combination of two consecutive convergents. -/
theorem abs_comb (n : ℕ) (u v : ℤ) :
    |((u * Q n + v * Q (n + 1) : ℤ) : ℝ) * cothOne - ((u * P n + v * P (n + 1) : ℤ) : ℝ)|
      = seqK2 (n + 2) / seqK2 1 * |u * (seqK2 (n + 1) / seqK2 (n + 2)) - v| := by
  have h0 := delta_eq n
  have h1 := delta_eq (n + 1)
  have hK1 := seqK2_pos 1
  have hK2 := seqK2_pos (n + 2)
  have e : ((u * Q n + v * Q (n + 1) : ℤ) : ℝ) * cothOne - ((u * P n + v * P (n + 1) : ℤ) : ℝ)
      = (-1) ^ (n + 1) * (seqK2 (n + 2) / seqK2 1 * (u * (seqK2 (n + 1) / seqK2 (n + 2)) - v)) := by
    have e1 : ((u * Q n + v * Q (n + 1) : ℤ) : ℝ) * cothOne - ((u * P n + v * P (n + 1) : ℤ) : ℝ)
        = u * ((Q n : ℝ) * cothOne - P n) + v * ((Q (n + 1) : ℝ) * cothOne - P (n + 1)) := by
      push_cast
      ring
    rw [e1, h0, h1, show n + 1 + 1 = n + 2 from rfl]
    field_simp
    ring
  rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
    abs_of_pos (div_pos hK2 hK1)]

/-- The algebraic core: a combination with a nonzero coefficient of the earlier convergent has
quality at least `2/3` once the partial quotient `a` is at least `5`. -/
theorem core {qA qB z κ : ℝ} {a u v : ℤ} (ha : 5 ≤ a) (hqA : 0 ≤ qA) (hAB : qA ≤ qB)
    (hz1 : (a : ℝ) < z) (hz2 : z < a + 1) (hκ : κ * (qB * z + qA) = 1)
    (hs1 : qB ≤ u * qA + v * qB) (hs2 : u * qA + v * qB < a * qB + qA) (hu : u ≠ 0) :
    2 / 3 ≤ (u * qA + v * qB) * (κ * |u * z - v|) := by
  have haR : (5 : ℝ) ≤ a := by exact_mod_cast ha
  have hz5 : (5 : ℝ) < z := by linarith
  have hqB : 0 < qB := by
    by_contra hneg
    push Not at hneg
    have : qB * z + qA ≤ 0 := by nlinarith
    nlinarith
  have hden : 0 < qB * z + qA := by positivity
  have hκ0 : 0 < κ := by
    by_contra hneg
    push Not at hneg
    nlinarith
  suffices key : 2 / 3 * (qB * z + qA) ≤ (u * qA + v * qB) * |u * z - v| by
    have e : (u * qA + v * qB) * (κ * |u * z - v|) = κ * ((u * qA + v * qB) * |u * z - v|) := by
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left key hκ0.le
    nlinarith
  have hs0 : 0 < (u * qA + v * qB : ℝ) := lt_of_lt_of_le hqB hs1
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · -- `u ≤ -1`: then `v ≥ 1`
    have hu1 : (u : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    have hv : (1 : ℝ) ≤ v := by
      have h1 : (u : ℝ) * qA ≤ 0 := by nlinarith
      have h2 : (0 : ℝ) < v * qB := by linarith
      have h3 : (0 : ℝ) < v := pos_of_mul_pos_left h2 hqB.le
      have h4 : (0 : ℤ) < v := by exact_mod_cast h3
      exact_mod_cast h4
    have hab : 1 + z ≤ |u * z - v| := le_trans (by nlinarith) (neg_le_abs _)
    nlinarith
  · have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hpos
    rcases le_or_gt v 0 with hv0 | hv1
    · -- `u ≥ 1`, `v ≤ 0`
      have hvR : (v : ℝ) ≤ 0 := by exact_mod_cast hv0
      have hab : z ≤ |u * z - v| := le_trans (by nlinarith) (le_abs_self _)
      nlinarith
    · -- `u ≥ 1`, `1 ≤ v ≤ a - 1`
      have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv1
      have hva : v ≤ a - 1 := by
        have h1 : (v : ℝ) * qB < a * qB := by nlinarith
        have h2 : (v : ℝ) < a := lt_of_mul_lt_mul_right h1 hqB.le
        have h3 : v < a := by exact_mod_cast h2
        omega
      have hvaR : (v : ℝ) ≤ a - 1 := by exact_mod_cast hva
      have hzv : 1 < z - v := by linarith
      have hab : u * z - v ≤ |u * z - v| := le_abs_self _
      have h1 : (qA + v * qB) * (z - v) ≤ (u * qA + v * qB) * (u * z - v) := by
        have h2 : qA + v * qB ≤ u * qA + v * qB := by nlinarith
        have h3 : z - v ≤ u * z - v := by nlinarith
        exact mul_le_mul h2 h3 (by linarith) hs0.le
      have h4 : z - 1 ≤ v * (z - v) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hvR) (sub_nonneg.2 hvaR),
          mul_nonneg (sub_nonneg.2 hvR) (sub_nonneg.2 hz1.le)]
      have h5 : 2 / 3 * (qB * z + qA) ≤ (qA + v * qB) * (z - v) := by
        have h6 : qB * (z - 1) ≤ qB * (v * (z - v)) := mul_le_mul_of_nonneg_left h4 hqB.le
        nlinarith
      have h7 : 0 ≤ (u * qA + v * qB) * (|u * z - v| - (u * z - v)) :=
        mul_nonneg hs0.le (by linarith)
      nlinarith

/-- The quality of a convergent is at most the reciprocal of the next partial quotient. -/
theorem convergent_quality (n : ℕ) :
    (Q (n + 1) : ℝ) * |(Q (n + 1) : ℝ) * cothOne - P (n + 1)| ≤ 1 / (2 * n + 3) := by
  have h1 := delta_eq (n + 1)
  have hK := K1_eq (n + 1)
  have hstep : (2 * (n : ℝ) + 3) * Q (n + 1) ≤ Q (n + 2) := by exact_mod_cast Q_step n
  have hK1 := seqK2_pos 1
  have hK2 := seqK2_pos (n + 2)
  have hK3 := seqK2_pos (n + 3)
  have hQ1 : (0 : ℝ) ≤ Q (n + 1) := by exact_mod_cast Q_nonneg (n + 1)
  rw [show n + 1 + 1 = n + 2 from rfl] at h1 hK
  rw [show n + 1 + 2 = n + 3 from rfl] at hK
  rw [h1, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hK2,
    abs_of_pos hK1, mul_div_assoc', div_le_div_iff₀ hK1 (by positivity)]
  have : 0 ≤ (Q (n + 1) : ℝ) * seqK2 (n + 3) := by positivity
  nlinarith

/-- Every positive integer lies between two consecutive convergent denominators. -/
theorem exists_bracket (s : ℤ) (hs : 1 ≤ s) : ∃ n : ℕ, Q (n + 1) ≤ s ∧ s < Q (n + 2) := by
  classical
  have hex : ∃ m : ℕ, s < Q (m + 2) := by
    refine ⟨s.toNat, ?_⟩
    have := Q_succ_ge (s.toNat + 1)
    rw [show s.toNat + 1 + 1 = s.toNat + 2 from rfl] at this
    push_cast at this
    omega
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]
    simpa [Q] using hs
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
    have hmin := Nat.find_min hex (show k < Nat.find hex by omega)
    push Not at hmin
    rw [hk, show 0 + k + 1 + 1 = k + 2 by omega]
    exact hmin

/-- **Fatou-type step for `coth 1`.** Rational numbers whose quality lies between a positive
constant and `2/3` have bounded denominators. -/
theorem exists_den_bound2 (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, ∀ ρ : ℚ, ε ≤ (ρ.den : ℝ) ^ 2 * |cothOne - ρ| →
      (ρ.den : ℝ) ^ 2 * |cothOne - ρ| < 2 / 3 → (ρ.den : ℝ) ≤ D := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨Q (n₀ + 2), fun ρ h1 h2 => ?_⟩
  set s : ℤ := (ρ.den : ℤ) with hsdef
  set r : ℤ := ρ.num with hrdef
  have hs1 : 1 ≤ s := by
    have := ρ.den_pos
    omega
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs1
  have hden : (ρ.den : ℝ) = s := by simp [hsdef]
  have hqual : (ρ.den : ℝ) ^ 2 * |cothOne - ρ| = (s : ℝ) * |(s : ℝ) * cothOne - r| := by
    have e : cothOne - (ρ : ℝ) = ((s : ℝ) * cothOne - r) / s := by
      rw [Rat.cast_def, ← hden, hrdef]
      field_simp
    rw [e, abs_div, abs_of_pos hsR, hden]
    field_simp
  rw [hqual] at h1 h2
  obtain ⟨n, hn1, hn2⟩ := exists_bracket s hs1
  have hnle : n ≤ n₀ := by
    by_contra hlt
    push Not at hlt
    have hn1' : 1 ≤ n := by omega
    obtain ⟨u, v, hr, hsv⟩ := decomp n r s
    rcases eq_or_ne u 0 with hu | hu
    · -- the convergent itself
      subst hu
      simp only [zero_mul, zero_add] at hr hsv
      have hQpos : 0 < Q (n + 1) := by have := Q_succ_ge n; omega
      have hv0 : 0 < v := by
        rw [hsv] at hs1
        exact pos_of_mul_pos_left (by omega) hQpos.le
      have hv1 : v = 1 := by
        refine Int.eq_one_of_dvd_one hv0.le ?_
        have hg : Int.gcd r s = 1 := by
          rw [Int.gcd_eq_natAbs, hsdef, Int.natAbs_natCast]
          exact ρ.reduced
        have := Int.dvd_coe_gcd (Dvd.intro _ hr.symm) (Dvd.intro _ hsv.symm)
        rwa [hg, Nat.cast_one] at this
      subst hv1
      simp only [one_mul] at hr hsv
      have hq := convergent_quality n
      rw [← hr, ← hsv] at hq
      have h3 := h1.trans hq
      have h4 : (0 : ℝ) < 2 * n + 3 := by positivity
      rw [le_div_iff₀ h4] at h3
      rw [div_lt_iff₀ hε] at hn₀
      have h5 : (n₀ : ℝ) < n := by exact_mod_cast hlt
      nlinarith
    · -- a combination with a nonzero coefficient of the earlier convergent
      have hK1 := seqK2_pos 1
      have hK2 := seqK2_pos (n + 2)
      have hK3 := seqK2_pos (n + 3)
      have hrec := seqK2_rec (n + 1)
      have hdec := seqK2_succ_lt (n + 2)
      rw [show n + 1 + 1 = n + 2 from rfl, show n + 1 + 2 = n + 3 from rfl] at hrec
      push_cast at hrec
      have hz1 : ((2 * n + 3 : ℤ) : ℝ) < seqK2 (n + 1) / seqK2 (n + 2) := by
        rw [lt_div_iff₀ hK2]
        push_cast
        linarith
      have hz2 : seqK2 (n + 1) / seqK2 (n + 2) < ((2 * n + 3 : ℤ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hK2]
        push_cast
        nlinarith
      have hκ : seqK2 (n + 2) / seqK2 1 *
          ((Q (n + 1) : ℝ) * (seqK2 (n + 1) / seqK2 (n + 2)) + Q n) = 1 := by
        have := K1_eq n
        field_simp
        linarith
      have hs1' : (Q (n + 1) : ℝ) ≤ (u : ℝ) * Q n + v * Q (n + 1) := by
        have : Q (n + 1) ≤ u * Q n + v * Q (n + 1) := hsv ▸ hn1
        exact_mod_cast this
      have hs2' : (u : ℝ) * Q n + v * Q (n + 1) < ((2 * n + 3 : ℤ) : ℝ) * Q (n + 1) + Q n := by
        have : u * Q n + v * Q (n + 1) < (2 * n + 3) * Q (n + 1) + Q n := by
          rw [← Q_rec, ← hsv]
          exact hn2
        exact_mod_cast this
      have hc := core (a := 2 * n + 3) (by omega) (by exact_mod_cast Q_nonneg n)
        (by exact_mod_cast Q_le_succ n) hz1 hz2 hκ hs1' hs2' hu
      have hab := abs_comb n u v
      rw [← hr, ← hsv] at hab
      have e : (s : ℝ) = (u : ℝ) * Q n + v * Q (n + 1) := by rw [hsv]; push_cast; ring
      rw [hab, e] at h2
      linarith
  have h3 : s < Q (n₀ + 2) := lt_of_lt_of_le hn2 (Q_mono (by omega))
  rw [hden]
  exact_mod_cast h3.le

end HarmonicIntervalTwo

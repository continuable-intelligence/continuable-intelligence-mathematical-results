import HarmonicIntervalTwo.Extras
import HarmonicTwoCount.Quality

/-!
# Fractions of quality below `2/3` are convergents of `coth 1`

`exists_conv_of_quality` removes the bound on the denominator from the Fatou-type step
`HarmonicIntervalTwo.exists_den_bound2`: a rational number of quality below `2/3` lies between two
consecutive convergent denominators `Q (n+1) ≤ den < Q (n+2)`; for `n ≥ 1` a combination with a
nonzero coefficient of the earlier convergent has quality at least `2/3` (`core`, partial quotient
`2 n + 3 ≥ 5`), so the number is the convergent itself; for `n = 0` the denominators `1` and `2`
are settled by `1.313 < coth 1 < 1.3131`.

`convergent_eq` identifies `P (n+1) / Q (n+1)` with mathlib's `Real.convergent` of
`cosh 1 / sinh 1`, through the complete quotients `K n / K (n+1)` (adapted from
`HarmonicSecondFloor/Coth.lean` of the same authors, partial quotients `2 n + 1` in place of
`4 n + 2`).
-/

set_option autoImplicit false

namespace HarmonicTwoCount

open GenContFract
open HarmonicIntervalTwo (P Q seqK2 cothOne P_rec Q_rec Q_nonneg Q_le_succ seqK2_rec seqK2_pos
  seqK2_succ_lt delta_eq K1_eq decomp core abs_comb exists_bracket exp_two_gt exp_two_lt
  cothOne_eq_div cothOne_eq)

theorem cothOne_bounds : 1.313 < cothOne ∧ cothOne < 1.3131 := by
  have h1 := exp_two_gt
  have h2 := exp_two_lt
  unfold cothOne
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith

/-- A rational number of quality below `2/3` is a convergent of `coth 1`. -/
theorem exists_conv_of_quality (ρ : ℚ) (h : (ρ.den : ℝ) ^ 2 * |cothOne - ρ| < 2 / 3) :
    ∃ n : ℕ, (ρ.den : ℤ) = Q (n + 1) ∧ ρ.num = P (n + 1) := by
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
  rw [hqual] at h
  obtain ⟨n, hn1, hn2⟩ := exists_bracket s hs1
  obtain ⟨z1, z2⟩ := cothOne_bounds
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have hQ1 : Q (0 + 1) = 1 := rfl
    have hQ2 : Q (0 + 2) = 3 := rfl
    rw [hQ1] at hn1
    rw [hQ2] at hn2
    rcases (show s = 1 ∨ s = 2 by omega) with h1 | h2
    · refine ⟨0, h1, ?_⟩
      rw [h1] at h
      push_cast at h
      rw [one_mul, one_mul, abs_lt] at h
      have hr1 : (0 : ℝ) < r := by linarith
      have hr2 : (r : ℝ) < 2 := by linarith
      have hr1' : (0 : ℤ) < r := by exact_mod_cast hr1
      have hr2' : r < 2 := by exact_mod_cast hr2
      change r = P 1
      have hP1 : P 1 = 1 := rfl
      omega
    · exfalso
      rw [h2] at h
      push_cast at h
      have h3 : |2 * cothOne - r| < 1 / 3 := by linarith
      rw [abs_lt] at h3
      have hr1 : (2 : ℝ) < r := by linarith
      have hr2 : (r : ℝ) < 3 := by linarith
      have hr1' : (2 : ℤ) < r := by exact_mod_cast hr1
      have hr2' : r < 3 := by exact_mod_cast hr2
      omega
  · obtain ⟨u, v, hr, hsv⟩ := decomp n r s
    rcases eq_or_ne u 0 with hu | hu
    · -- the convergent itself
      subst hu
      simp only [zero_mul, zero_add] at hr hsv
      have hQpos : 0 < Q (n + 1) := by have := HarmonicIntervalTwo.Q_succ_ge n; omega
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
      exact ⟨n, hsv, hr⟩
    · -- a combination with a nonzero coefficient of the earlier convergent
      exfalso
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
      rw [hab, e] at h
      linarith

/-! ### The link with `Real.convergent` -/

/-- The complete quotients of `coth 1`. -/
noncomputable def quot2 (n : ℕ) : ℝ := seqK2 n / seqK2 (n + 1)

theorem quot2_zero : quot2 0 = cothOne := by
  rw [cothOne_eq_div]
  rfl

theorem quot2_eq (n : ℕ) : quot2 n = ((2 * n + 1 : ℤ) : ℝ) + (quot2 (n + 1))⁻¹ := by
  have h1 := seqK2_pos (n + 1)
  have h2 := seqK2_rec n
  unfold quot2
  rw [inv_div, h2, add_div, mul_div_assoc, div_self h1.ne']
  push_cast
  ring

theorem quot2_inv_pos (n : ℕ) : 0 < (quot2 n)⁻¹ :=
  inv_pos.2 (div_pos (seqK2_pos n) (seqK2_pos (n + 1)))

theorem quot2_inv_lt_one (n : ℕ) : (quot2 n)⁻¹ < 1 := by
  unfold quot2
  rw [inv_div, div_lt_one (seqK2_pos n)]
  exact seqK2_succ_lt n

theorem fract_quot2 (n : ℕ) : Int.fract (quot2 n) = (quot2 (n + 1))⁻¹ := by
  rw [quot2_eq, Int.fract_intCast_add, Int.fract_eq_self]
  exact ⟨(quot2_inv_pos _).le, quot2_inv_lt_one _⟩

theorem floor_quot2 (n : ℕ) : ⌊quot2 n⌋ = 2 * (n : ℤ) + 1 := by
  rw [quot2_eq, Int.floor_intCast_add, Int.floor_eq_zero_iff.2, add_zero]
  exact ⟨(quot2_inv_pos _).le, quot2_inv_lt_one _⟩

theorem get_quot2 (n : ℕ) : ∀ m : ℕ,
    (GenContFract.of (quot2 m)).s.get? n = some ⟨1, ((2 * ((m + n + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ)⟩ := by
  induction n with
  | zero =>
    intro m
    have h : Int.fract (quot2 m) ≠ 0 := by
      rw [fract_quot2]
      exact (quot2_inv_pos _).ne'
    have h1 := of_s_head h
    rw [fract_quot2, inv_inv, floor_quot2] at h1
    exact h1
  | succ n ih =>
    intro m
    rw [of_s_succ, fract_quot2, inv_inv, ih (m + 1)]
    congr 4
    push_cast
    ring

theorem get_cothOne (n : ℕ) :
    (GenContFract.of cothOne).s.get? n = some ⟨1, ((2 * n + 3 : ℤ) : ℝ)⟩ := by
  rw [← quot2_zero, get_quot2]
  congr 3
  push_cast
  ring

/-- The continuants of `coth 1` are the sequences `P`, `Q`. -/
theorem contsAux_eq (n : ℕ) :
    (GenContFract.of cothOne).contsAux n = ⟨(P n : ℝ), (Q n : ℝ)⟩ ∧
      (GenContFract.of cothOne).contsAux (n + 1) = ⟨(P (n + 1) : ℝ), (Q (n + 1) : ℝ)⟩ := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [zeroth_contAux_eq_one_zero]
      simp [P, Q]
    · rw [first_contAux_eq_h_one, of_h_eq_floor, ← quot2_zero, floor_quot2]
      simp [P, Q]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [contsAux_recurrence (get_cothOne n) ih.1 ih.2, show n + 1 + 1 = n + 2 from rfl, P_rec,
      Q_rec]
    push_cast
    congr 1 <;> ring

theorem convs_eq (n : ℕ) :
    (GenContFract.of cothOne).convs n = (P (n + 1) : ℝ) / Q (n + 1) := by
  rw [conv_eq_num_div_den, num_eq_conts_a, den_eq_conts_b, nth_cont_eq_succ_nth_contAux,
    (contsAux_eq n).2]

/-- The convergents of `cosh 1 / sinh 1` in mathlib's sense are `P (n+1) / Q (n+1)`. -/
theorem convergent_eq (n : ℕ) :
    (Real.cosh 1 / Real.sinh 1).convergent n = (P (n + 1) : ℚ) / Q (n + 1) := by
  rw [← cothOne_eq]
  have h := Real.convs_eq_convergent cothOne n
  rw [convs_eq] at h
  exact_mod_cast h.symm

end HarmonicTwoCount

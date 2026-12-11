import HarmonicSecondFloor.Integrals

set_option autoImplicit false

namespace HarmonicSecondFloor

open GenContFract

/-- The number `coth (1 / 2) = (e + 1) / (e - 1)`. -/
noncomputable def cothHalf : ℝ := (Real.exp 1 + 1) / (Real.exp 1 - 1)

/-- The complete quotients of `cothHalf`. -/
noncomputable def quot (n : ℕ) : ℝ := seqK n / seqK (n + 1)

theorem quot_zero : quot 0 = cothHalf := by
  simp [quot, seqK, bumpInt_zero, cothHalf]

theorem quot_eq (n : ℕ) : quot n = (4 * n + 2 : ℤ) + (quot (n + 1))⁻¹ := by
  have h1 := seqK_pos (n + 1)
  have h2 := seqK_rec n
  unfold quot
  rw [inv_div, h2, add_div, mul_div_assoc, div_self h1.ne']
  push_cast
  ring

theorem quot_inv_pos (n : ℕ) : 0 < (quot n)⁻¹ :=
  inv_pos.2 (div_pos (seqK_pos n) (seqK_pos (n + 1)))

theorem quot_inv_lt_one (n : ℕ) : (quot n)⁻¹ < 1 := by
  unfold quot
  rw [inv_div, div_lt_one (seqK_pos n)]
  exact seqK_succ_lt n

theorem fract_quot (n : ℕ) : Int.fract (quot n) = (quot (n + 1))⁻¹ := by
  rw [quot_eq, Int.fract_intCast_add, Int.fract_eq_self]
  exact ⟨(quot_inv_pos _).le, quot_inv_lt_one _⟩

theorem floor_quot (n : ℕ) : ⌊quot n⌋ = 4 * (n : ℤ) + 2 := by
  rw [quot_eq, Int.floor_intCast_add, Int.floor_eq_zero_iff.2, add_zero]
  exact ⟨(quot_inv_pos _).le, quot_inv_lt_one _⟩

theorem get_quot (n : ℕ) : ∀ m : ℕ,
    (GenContFract.of (quot m)).s.get? n = some ⟨1, ((4 * ((m + n + 1 : ℕ) : ℤ) + 2 : ℤ) : ℝ)⟩ := by
  induction n with
  | zero =>
    intro m
    have h : Int.fract (quot m) ≠ 0 := by
      rw [fract_quot]
      exact (quot_inv_pos _).ne'
    have h1 := of_s_head h
    rw [fract_quot, inv_inv, floor_quot] at h1
    exact h1
  | succ n ih =>
    intro m
    rw [of_s_succ, fract_quot, inv_inv, ih (m + 1)]
    congr 4
    push_cast
    ring

theorem get_cothHalf (n : ℕ) :
    (GenContFract.of cothHalf).s.get? n = some ⟨1, ((4 * n + 6 : ℤ) : ℝ)⟩ := by
  rw [← quot_zero, get_quot]
  congr 3
  push_cast
  ring

/-- Numerators and denominators of the convergents are integers. -/
theorem exists_int_conts (n : ℕ) :
    (∃ A B : ℤ, (GenContFract.of cothHalf).contsAux n = ⟨(A : ℝ), (B : ℝ)⟩) ∧
      ∃ A B : ℤ, (GenContFract.of cothHalf).contsAux (n + 1) = ⟨(A : ℝ), (B : ℝ)⟩ := by
  induction n with
  | zero =>
    refine ⟨⟨1, 0, ?_⟩, ⟨2, 1, ?_⟩⟩
    · rw [zeroth_contAux_eq_one_zero]
      simp
    · rw [first_contAux_eq_h_one, of_h_eq_floor, ← quot_zero, floor_quot]
      simp
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨⟨A, B, h1⟩, A', B', h2⟩ := ih
    refine ⟨(4 * n + 6) * A' + A, (4 * n + 6) * B' + B, ?_⟩
    rw [contsAux_recurrence (get_cothHalf n) h1 h2]
    push_cast
    congr 1 <;> ring

theorem one_le_dens (n : ℕ) : 1 ≤ (GenContFract.of cothHalf).dens n := by
  induction n with
  | zero => rw [zeroth_den_eq_one]
  | succ n ih => exact ih.trans of_den_mono

/-- The denominator of a rational number equal to a convergent is at most the denominator of this
convergent. -/
theorem den_le_dens (r : ℚ) (n : ℕ) (h : (GenContFract.of cothHalf).convs n = r) :
    (r.den : ℝ) ≤ (GenContFract.of cothHalf).dens n := by
  obtain ⟨-, A, B, hAB⟩ := exists_int_conts n
  have hB : (GenContFract.of cothHalf).dens n = B := by
    rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, hAB]
  have hA : (GenContFract.of cothHalf).nums n = A := by
    rw [num_eq_conts_a, nth_cont_eq_succ_nth_contAux, hAB]
  have h1 := one_le_dens n
  rw [hB] at h1 ⊢
  have h2 : 1 ≤ B := by exact_mod_cast h1
  have h3 : r = (A : ℚ) / B := by
    rw [conv_eq_num_div_den, hA, hB] at h
    exact_mod_cast h.symm
  have h4 : (r.den : ℤ) ∣ B := by
    rw [h3, ← Rat.divInt_eq_div]
    exact Rat.den_dvd A B
  exact_mod_cast Int.le_of_dvd (by omega) h4

theorem dens_step (n : ℕ) :
    (4 * n + 6) * (GenContFract.of cothHalf).dens n ≤ (GenContFract.of cothHalf).dens (n + 1) := by
  have h := le_of_succ_get?_den (partDen_eq_s_b (get_cothHalf n))
  push_cast at h
  exact h

/-- The quality of a convergent tends to zero. -/
theorem quality_le (r : ℚ) (n : ℕ) (h : (GenContFract.of cothHalf).convs n = r) :
    (r.den : ℝ) ^ 2 * |cothHalf - r| ≤ 1 / (4 * n + 6) := by
  have hnt : ¬ (GenContFract.of cothHalf).TerminatedAt n := by
    rw [terminatedAt_iff_s_none, get_cothHalf]
    simp
  have h1 := abs_sub_convs_le hnt
  rw [h] at h1
  have h2 := den_le_dens r n h
  have h3 := one_le_dens n
  have h4 := dens_step n
  set B := (GenContFract.of cothHalf).dens n
  set B' := (GenContFract.of cothHalf).dens (n + 1)
  have h5 : (0 : ℝ) < 4 * n + 6 := by positivity
  have h6 : 0 < B' := lt_of_lt_of_le (by positivity) h4
  have hB : 0 < B := by linarith
  calc (r.den : ℝ) ^ 2 * |cothHalf - r| ≤ B ^ 2 * (1 / (B * B')) := by
        gcongr
    _ = B / B' := by
        field_simp
    _ ≤ 1 / (4 * n + 6) := by
        rw [div_le_div_iff₀ h6 h5]
        linarith

/-- Rational numbers whose quality is below `1 / 2` and bounded away from zero have bounded
denominators. -/
theorem exists_den_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, ∀ r : ℚ, ε ≤ (r.den : ℝ) ^ 2 * |cothHalf - r| →
      (r.den : ℝ) ^ 2 * |cothHalf - r| < 1 / 2 → (r.den : ℝ) ≤ D := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨(GenContFract.of cothHalf).dens n₀, fun r h1 h2 => ?_⟩
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have h3 : |cothHalf - r| < 1 / (2 * (r.den : ℝ) ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨n, hn⟩ := Real.exists_convs_eq_rat h3
  have h4 := h1.trans (quality_le r n hn)
  have h5 : n ≤ n₀ := by
    by_contra hlt
    push Not at hlt
    have h6 : (n₀ : ℝ) < n := by exact_mod_cast hlt
    rw [div_lt_iff₀ hε] at hn₀
    rw [le_div_iff₀ (by positivity)] at h4
    nlinarith
  have hmono : Monotone (GenContFract.of cothHalf).dens :=
    monotone_nat_of_le_succ fun _ => of_den_mono
  exact (den_le_dens r n hn).trans (hmono h5)

end HarmonicSecondFloor

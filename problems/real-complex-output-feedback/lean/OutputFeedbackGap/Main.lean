import OutputFeedbackGap.Companion
import OutputFeedbackGap.Hautus
import OutputFeedbackGap.Small

set_option autoImplicit false

/-!
# The main theorem

For `n ≥ 3` put `w = exp (i π / n)`, so that `w ^ n = -1` and `0 < Re w`. Write
`(z + w) ^ n = a(z) + i b(z)` with real polynomials `a`, `b`. The gain `i` places all closed-loop
eigenvalues at `-w`. The value at zero of `a + k b` is `-1` for every real `k`, so a real gain
always leaves a positive eigenvalue. A common root of `a` and `b` would be a common root of
`(z + w) ^ n` and `(z + w̄) ^ n`, and `w ≠ w̄`.
-/

namespace OutputFeedbackGap

open Matrix

/-- The lower coefficients of `(z + w) ^ n`. -/
noncomputable def coeffs (n : ℕ) (w : ℂ) (j : Fin n) : ℂ := w ^ (n - j) * (n.choose j : ℂ)

theorem add_pow_eq (n : ℕ) (w z : ℂ) :
    z ^ n + ∑ j, coeffs n w j * z ^ (j : ℕ) = (z + w) ^ n := by
  rw [add_pow, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range
    (fun j => z ^ j * w ^ (n - j) * (n.choose j : ℂ)) n]
  simp only [coeffs, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem coeffs_conj (n : ℕ) (w : ℂ) (j : Fin n) :
    coeffs n (starRingEnd ℂ w) j = (coeffs n w j).re + -Complex.I * (coeffs n w j).im := by
  have h : coeffs n (starRingEnd ℂ w) j = starRingEnd ℂ (coeffs n w j) := by
    simp [coeffs]
  rw [h]
  apply Complex.ext <;> simp

theorem coeffs_re_im (n : ℕ) (w : ℂ) (j : Fin n) :
    ((coeffs n w j).re : ℂ) + Complex.I * (coeffs n w j).im = coeffs n w j := by
  rw [mul_comm]
  exact Complex.re_add_im _

/-- A positive root of a real monic polynomial that is negative at zero. -/
theorem exists_pos_root {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (h0 : q ⟨0, hn⟩ < 0) :
    ∃ x : ℝ, 0 < x ∧ x ^ n + ∑ j, q j * x ^ (j : ℕ) = 0 := by
  set f : ℝ → ℝ := fun x => x ^ n + ∑ j, q j * x ^ (j : ℕ)
  have hf : Continuous f := by fun_prop
  have hf0 : f 0 < 0 := by
    have : ∑ j, q j * (0 : ℝ) ^ (j : ℕ) = q ⟨0, hn⟩ := by
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp
      · intro j _ hj
        have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
        simp [this]
      · simp
    simp only [f, this, zero_pow hn.ne', zero_add, h0]
  -- at a point `R ≥ 1` above the sum of the absolute values of the coefficients `f` is nonnegative
  set R : ℝ := 1 + ∑ j, |q j|
  have hR1 : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hR : 0 ≤ f R := by
    have h1 : ∀ j : Fin n, -(|q j| * R ^ (n - 1)) ≤ q j * R ^ (j : ℕ) := fun j => by
      have h2 : R ^ (j : ℕ) ≤ R ^ (n - 1) := pow_le_pow_right₀ hR1 (by omega)
      have h3 : 0 ≤ R ^ (j : ℕ) := by positivity
      have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (q j))
      have h5 := mul_le_mul_of_nonneg_right (neg_abs_le (q j)) h3
      linarith
    have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at h2
    have h3 : R ^ n = R * R ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    have h4 : 0 ≤ R ^ (n - 1) := by positivity
    have h5 : R * R ^ (n - 1) = R ^ (n - 1) + (∑ j, |q j|) * R ^ (n - 1) := by
      simp only [R]; ring
    simp only [f]
    linarith
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ R) hf.continuousOn
    ⟨hf0.le, hR⟩
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, hfx⟩
  rintro rfl
  exact hf0.ne hfx

/-- The choice `w = exp (i π / n)`. -/
theorem exists_w {n : ℕ} (hn : 3 ≤ n) : ∃ w : ℂ, w ^ n = -1 ∧ 0 < w.re ∧ w.im ≠ 0 := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < Real.pi / n := div_pos Real.pi_pos (by linarith)
  have hlt : Real.pi / n < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
  refine ⟨Complex.exp ((Real.pi / n : ℝ) * Complex.I), ?_, ?_, ?_⟩
  · rw [← Complex.exp_nat_mul]
    have : (n : ℂ) * ((Real.pi / n : ℝ) * Complex.I) = Real.pi * Complex.I := by
      have : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      push_cast
      field_simp
    rw [this, Complex.exp_pi_mul_I]
  · rw [Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
  · rw [Complex.exp_ofReal_mul_I_im]
    exact (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith)).ne'

/-- The state matrix of the plant: the companion matrix of `a = Re (z + w) ^ n`. -/
noncomputable def plantA (n : ℕ) (w : ℂ) : Matrix (Fin n) (Fin n) ℝ :=
  companion fun j => (coeffs n w j).re

/-- The output matrix of the plant: minus the coefficients of `b = Im (z + w) ^ n`. -/
noncomputable def plantC (n : ℕ) (w : ℂ) : Matrix (Fin 1) (Fin n) ℝ :=
  replicateRow (Fin 1) (-fun j => (coeffs n w j).im)

/-- The gain `k = i`. -/
noncomputable def gainI : Matrix (Fin 1) (Fin 1) ℂ := of fun _ _ => Complex.I

/-- The plant `(plantA n w, lastInput ℝ n, plantC n w)` is controllable and observable, the gain `i`
stabilizes it and no real gain does. -/
theorem plant_gap {n : ℕ} (hn0 : 0 < n) {w : ℂ} (hw : w ^ n = -1) (hre : 0 < w.re)
    (him : w.im ≠ 0) :
    Controllable (plantA n w) (lastInput ℝ n) ∧ Observable (plantA n w) (plantC n w) ∧
      IsHurwitz (toComplex (plantA n w) +
        toComplex (lastInput ℝ n) * gainI * toComplex (plantC n w)) ∧
      ¬ RealStabilizable (plantA n w) (lastInput ℝ n) (plantC n w) := by
  unfold plantA plantC gainI
  set a : Fin n → ℝ := fun j => (coeffs n w j).re
  set b : Fin n → ℝ := fun j => (coeffs n w j).im
  have hCc : toComplex (replicateRow (Fin 1) (-b)) =
      replicateRow (Fin 1) (-fun j => (b j : ℂ)) := by
    ext i j; simp
  have h0 : coeffs n w ⟨0, hn0⟩ = -1 := by simp [coeffs, hw]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine controllable_of_eigenvector fun z v h1 h2 => ?_
    change (toComplex (companion a))ᵀ *ᵥ v = z • v at h1
    change (toComplex (lastInput ℝ n))ᵀ *ᵥ v = 0 at h2
    rw [toComplex_companion] at h1
    rw [toComplex_lastInput] at h2
    exact companion_transpose_eigenvector h1 h2
  · refine observable_of_eigenvector fun z v h1 h2 => ?_
    rw [toComplex_companion] at h1
    rw [hCc] at h2
    by_contra hv
    have hp := companion_eigenvector hn0 h1
    have hv0 : v ⟨0, hn0⟩ ≠ 0 := fun h => hv (by ext j; rw [hp j, h, mul_zero]; rfl)
    have ha := companion_root hn0 h1 hv
    have hb : ∑ j, (b j : ℂ) * z ^ (j : ℕ) = 0 := by
      have h3 : ∑ j, (b j : ℂ) * v j = 0 := by
        simpa [mulVec, dotProduct] using congrFun h2 0
      have h4 : ∑ j, (b j : ℂ) * v j = (∑ j, (b j : ℂ) * z ^ (j : ℕ)) * v ⟨0, hn0⟩ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [hp j, mul_assoc]
      exact (mul_eq_zero.1 (h4 ▸ h3)).resolve_right hv0
    have hsum : ∀ c : ℂ, z ^ n + ∑ j, ((a j : ℂ) + c * b j) * z ^ (j : ℕ) = 0 := fun c => by
      have : ∑ j, ((a j : ℂ) + c * b j) * z ^ (j : ℕ) =
          ∑ j, (a j : ℂ) * z ^ (j : ℕ) + c * ∑ j, (b j : ℂ) * z ^ (j : ℕ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hb, mul_zero, add_zero, ha]
    have h5 := hsum Complex.I
    have h6 := hsum (-Complex.I)
    simp only [a, b, coeffs_re_im] at h5
    simp only [a, b, ← coeffs_conj] at h6
    rw [add_pow_eq] at h5 h6
    have h7 := eq_zero_of_pow_eq_zero h5
    have h8 := eq_zero_of_pow_eq_zero h6
    have h9 : z.im + w.im = 0 := by simpa using congrArg Complex.im h7
    have h10 : z.im + -w.im = 0 := by simpa using congrArg Complex.im h8
    exact him (by linarith)
  · rw [toComplex_companion, toComplex_lastInput, hCc, companion_add_feedback,
      isHurwitz_iff_mulVec]
    intro z v hv h1
    have h2 := companion_root hn0 h1 hv
    simp only [of_apply, a, b, coeffs_re_im] at h2
    rw [add_pow_eq] at h2
    have h3 : z.re + w.re = 0 := by simpa using congrArg Complex.re (eq_zero_of_pow_eq_zero h2)
    linarith
  · rintro ⟨K, hK⟩
    rw [companion_add_feedback, toComplex_companion, isHurwitz_iff_mulVec] at hK
    obtain ⟨x, hx, hroot⟩ := exists_pos_root hn0 (fun j => a j + K 0 0 * b j) (by
      simp [a, b, h0])
    have h1 := companion_mulVec_pow (q := fun j => ((a j + K 0 0 * b j : ℝ) : ℂ)) (z := (x : ℂ))
      (by exact_mod_cast hroot)
    have h2 := hK x _ (fun h => by simpa using congrFun h ⟨0, hn0⟩) h1
    rw [Complex.ofReal_re] at h2
    linarith

theorem hasMinimalGap {n : ℕ} (hn : 3 ≤ n) : HasMinimalGap n := by
  obtain ⟨w, hw, hre, him⟩ := exists_w hn
  obtain ⟨h1, h2, h3, h4⟩ := plant_gap (by omega) hw hre him
  exact ⟨_, _, _, h1, h2, ⟨_, h3⟩, h4⟩

theorem main : Statement := by
  rw [statement_iff]
  refine ⟨fun n hn => hasMinimalGap hn, fun n hn => ?_⟩
  interval_cases n
  · exact not_hasGap_zero
  · exact not_hasGap_one
  · exact not_hasGap_two

/-- The only binder of the statement is the dimension. -/
theorem statement_witness : ∃ _ : ℕ, True := ⟨3, trivial⟩

/-- The spectra quantified over in the definition of Hurwitz are not empty in positive dimension. -/
theorem spectrum_nonempty {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℂ) :
    (spectrum ℂ M).Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ M

end OutputFeedbackGap

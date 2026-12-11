import OutputFeedbackGap.Sanity

set_option autoImplicit false

/-!
# State dimension two

In dimension two a complex stabilizing gain always yields a real one.
-/

namespace OutputFeedbackGap

open Matrix

theorem mem_spectrum_two (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    z ∈ spectrum ℂ M ↔ z ^ 2 - M.trace * z + M.det = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two]
  simp [Polynomial.IsRoot]

/-- Necessary condition for a complex `2 × 2` matrix to be Hurwitz. -/
theorem IsHurwitz.two {M : Matrix (Fin 2) (Fin 2) ℂ} (h : IsHurwitz M) :
    M.trace.re < 0 ∧
      0 < M.trace.re ^ 2 * M.det.re + M.trace.re * M.trace.im * M.det.im - M.det.im ^ 2 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (M.trace ^ 2 - 4 * M.det) (n := 2) two_pos
  set T := M.trace
  set D := M.det
  set u : ℂ := (T + s) / 2
  set v : ℂ := (T - s) / 2
  have hT : T = u + v := by simp only [u, v]; ring
  have hD : D = u * v := by
    have : u * v = (T ^ 2 - s ^ 2) / 4 := by simp only [u, v]; ring
    rw [this, hs]; ring
  have hu : u.re < 0 := h u ((mem_spectrum_two M u).2 (by
    change u ^ 2 - T * u + D = 0
    rw [hT, hD]; ring))
  have hv : v.re < 0 := h v ((mem_spectrum_two M v).2 (by
    change v ^ 2 - T * v + D = 0
    rw [hT, hD]; ring))
  rw [hT, hD]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  refine ⟨by linarith, ?_⟩
  have h1 : 0 < u.re * v.re := mul_pos_of_neg_of_neg hu hv
  have h2 : 0 < (u.re + v.re) ^ 2 + (u.im - v.im) ^ 2 := by
    have : 0 < (u.re + v.re) ^ 2 := by
      have : u.re + v.re < 0 := by linarith
      exact sq_pos_of_neg this
    positivity
  nlinarith [mul_pos h1 h2]

/-- Sufficient condition for a real `2 × 2` matrix to be Hurwitz. -/
theorem isHurwitz_two {M : Matrix (Fin 2) (Fin 2) ℝ} (hT : M.trace < 0) (hD : 0 < M.det) :
    IsHurwitz (toComplex M) := by
  intro z hz
  rw [mem_spectrum_two] at hz
  have h1 : (toComplex M).trace = (M.trace : ℂ) := by simp [Matrix.trace_fin_two]
  have h2 : (toComplex M).det = (M.det : ℂ) := by simp [Matrix.det_fin_two]
  rw [h1, h2] at hz
  have hre : z.re * z.re - z.im * z.im - M.trace * z.re + M.det = 0 := by
    simpa [pow_two] using congrArg Complex.re hz
  have him : z.re * z.im + z.im * z.re - M.trace * z.im = 0 := by
    simpa [pow_two] using congrArg Complex.im hz
  by_contra hcon
  have hx : 0 ≤ z.re := not_lt.1 hcon
  have hy : z.im = 0 := by
    have : z.im * (2 * z.re - M.trace) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  rw [hy] at hre
  nlinarith [mul_nonneg hx hx, mul_nonneg hx (neg_nonneg.2 hT.le)]

theorem not_hasGap_two : ¬ HasGap 2 := by
  rw [hasGap_iff_scalar]
  rintro ⟨A, b, c, ⟨k, hk⟩, hr⟩
  -- trace and determinant of `A + k b cᵀ` are affine in `k`
  set t := A.trace
  set d := A.det
  set τ := b 0 * c 0 + b 1 * c 1
  set δ := A 0 0 * (b 1 * c 1) + A 1 1 * (b 0 * c 0) - A 0 1 * (b 1 * c 0) - A 1 0 * (b 0 * c 1)
  have hT : ∀ x : ℝ, (A + x • vecMulVec b c).trace = t + x * τ := fun x => by
    simp [t, τ, Matrix.trace_fin_two]
  have hD : ∀ x : ℝ, (A + x • vecMulVec b c).det = d + x * δ := fun x => by
    simp [d, δ, Matrix.det_fin_two, vecMulVec_apply]; ring
  have hTc : (toComplex A + k • toComplex (vecMulVec b c)).trace = t + k * τ := by
    simp [t, τ, Matrix.trace_fin_two, vecMulVec_apply]
  have hDc : (toComplex A + k • toComplex (vecMulVec b c)).det = d + k * δ := by
    simp [d, δ, Matrix.det_fin_two, vecMulVec_apply]; ring
  have key : ∀ x : ℝ, t + x * τ < 0 → 0 < d + x * δ → False := fun x h1 h2 =>
    hr x (isHurwitz_two (by rwa [hT]) (by rwa [hD]))
  obtain ⟨g1, g2⟩ := hk.two
  rw [hTc] at g1 g2
  rw [hDc] at g2
  have h1 : t + k.re * τ < 0 := by simpa using g1
  have h2 : 0 < (t + k.re * τ) ^ 2 * (d + k.re * δ) + (t + k.re * τ) * (k.im * τ) * (k.im * δ) -
      (k.im * δ) ^ 2 := by simpa using g2
  rcases lt_or_ge (τ * δ) 0 with hneg | hpos
  · -- a large gain works
    have hτ : τ ≠ 0 := fun h => by simp [h] at hneg
    have hτ2 : 0 < τ ^ 2 := by positivity
    have hnd : 0 < -(τ * δ) := by linarith
    refine key (-(τ * ((|t| + 1) / τ ^ 2 + (|d| + 1) / -(τ * δ)))) ?_ ?_
    · have e : t + -(τ * ((|t| + 1) / τ ^ 2 + (|d| + 1) / -(τ * δ))) * τ =
          t - (|t| + 1) - τ ^ 2 * ((|d| + 1) / -(τ * δ)) := by
        field_simp
        ring
      rw [e]
      have : 0 ≤ τ ^ 2 * ((|d| + 1) / -(τ * δ)) := by positivity
      linarith [le_abs_self t]
    · have e : d + -(τ * ((|t| + 1) / τ ^ 2 + (|d| + 1) / -(τ * δ))) * δ =
          d + (|d| + 1) + -(τ * δ) * ((|t| + 1) / τ ^ 2) := by
        have hδ : δ ≠ 0 := fun h => by simp [h] at hneg
        field_simp
        ring
      rw [e]
      have : 0 ≤ -(τ * δ) * ((|t| + 1) / τ ^ 2) := by positivity
      linarith [neg_abs_le d]
  · -- the real part of the gain works
    refine key k.re h1 ?_
    have h3 : 0 < (t + k.re * τ) ^ 2 * (d + k.re * δ) +
        k.im ^ 2 * ((t + k.re * τ) * (τ * δ) - δ ^ 2) := by nlinarith
    have h4 : k.im ^ 2 * ((t + k.re * τ) * (τ * δ) - δ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (by linarith [mul_nonpos_of_nonpos_of_nonneg h1.le hpos, sq_nonneg δ])
    have h5 : 0 < (t + k.re * τ) ^ 2 * (d + k.re * δ) := by linarith
    exact (pos_iff_pos_of_mul_pos h5).1 (sq_pos_of_neg h1)

end OutputFeedbackGap

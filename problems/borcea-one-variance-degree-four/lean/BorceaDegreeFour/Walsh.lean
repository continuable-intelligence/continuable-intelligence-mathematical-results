import Mathlib

set_option autoImplicit false

/-!
# Walsh's coincidence theorem in degree two (closed disk centered at `0`)

For a point `w` of the closed disk `‖z‖ ≤ R`, the Laguerre quantity
`lag R w u = (R² - |w|²)|u|² + 2 Re(w u)` is convex in `u`, and `lag R w (w - r)⁻¹ < 1` holds
exactly when `‖r‖ > R` (`lag_lt_one`, `lt_norm_of_lag`). Averaging gives Laguerre's theorem for a
quadratic, hence Walsh's theorem: if the polar form of `(z - r₁)(z - r₂)` vanishes at two points
of the disk, one of `r₁, r₂` lies in the disk (`walsh_two`).
-/

namespace BorceaDegreeFour

lemma norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma norm_mul_sub_one_sq (z : ℂ) : ‖z - 1‖ ^ 2 = ‖z‖ ^ 2 - 2 * z.re + 1 := by
  rw [norm_sq_eq_re_im, norm_sq_eq_re_im]; simp; ring

/-- The Laguerre quantity of a point `u` seen from `w`, for the disk `‖z‖ ≤ R`. -/
noncomputable def lag (R : ℝ) (w u : ℂ) : ℝ := (R ^ 2 - ‖w‖ ^ 2) * ‖u‖ ^ 2 + 2 * (w * u).re

lemma norm_sq_mul_inv (w r : ℂ) (h : w - r ≠ 0) :
    ‖r‖ ^ 2 * ‖(w - r)⁻¹‖ ^ 2 = ‖w‖ ^ 2 * ‖(w - r)⁻¹‖ ^ 2 - 2 * (w * (w - r)⁻¹).re + 1 := by
  have e : r * (w - r)⁻¹ = w * (w - r)⁻¹ - 1 := by field_simp; ring
  have := norm_mul_sub_one_sq (w * (w - r)⁻¹)
  rw [← e, norm_mul, norm_mul, mul_pow, mul_pow] at this
  linarith

/-- A point `r` outside the closed disk of radius `R`, seen from a point `w` of the disk, has
Laguerre quantity `< 1`. -/
lemma lag_lt_one (R : ℝ) (w r : ℂ) (hw : ‖w‖ ≤ R) (hr : R < ‖r‖) :
    lag R w (w - r)⁻¹ < 1 := by
  have hwr : w - r ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h] at hw; linarith
  have hu : 0 < ‖(w - r)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hwr)
  have key := norm_sq_mul_inv w r hwr
  have hR : 0 ≤ R := (norm_nonneg w).trans hw
  have h2 : R ^ 2 < ‖r‖ ^ 2 := by nlinarith
  have h3 : R ^ 2 * ‖(w - r)⁻¹‖ ^ 2 < ‖r‖ ^ 2 * ‖(w - r)⁻¹‖ ^ 2 :=
    mul_lt_mul_of_pos_right h2 (by positivity)
  unfold lag
  nlinarith

/-- Converse: Laguerre quantity `< 1` at `(w - ζ)⁻¹` puts `ζ` outside the closed disk. -/
lemma lt_norm_of_lag (R : ℝ) (hR : 0 ≤ R) (w ζ : ℂ) (hwz : w - ζ ≠ 0)
    (h : lag R w (w - ζ)⁻¹ < 1) : R < ‖ζ‖ := by
  have key := norm_sq_mul_inv w ζ hwz
  have hu : 0 < ‖(w - ζ)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hwz)
  unfold lag at h
  have h3 : R ^ 2 * ‖(w - ζ)⁻¹‖ ^ 2 < ‖ζ‖ ^ 2 * ‖(w - ζ)⁻¹‖ ^ 2 := by nlinarith
  have h4 : R ^ 2 < ‖ζ‖ ^ 2 := lt_of_mul_lt_mul_right h3 (by positivity)
  nlinarith [norm_nonneg ζ]

/-- Convexity of the Laguerre quantity (two points, `‖w‖ ≤ R`). -/
lemma lag_avg_two (R : ℝ) (w u₁ u₂ : ℂ) (hw : ‖w‖ ≤ R) :
    lag R w ((u₁ + u₂) / 2) ≤ (lag R w u₁ + lag R w u₂) / 2 := by
  have hR : 0 ≤ R := (norm_nonneg w).trans hw
  have hk : 0 ≤ R ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hn : ‖(u₁ + u₂) / 2‖ ^ 2 ≤ (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) / 2 := by
    rw [norm_sq_eq_re_im, norm_sq_eq_re_im, norm_sq_eq_re_im]
    simp
    nlinarith [sq_nonneg (u₁.re - u₂.re), sq_nonneg (u₁.im - u₂.im)]
  have hre : (w * ((u₁ + u₂) / 2)).re = ((w * u₁).re + (w * u₂).re) / 2 := by
    simp [Complex.mul_re]; ring
  unfold lag
  rw [hre]
  nlinarith [mul_le_mul_of_nonneg_left hn hk]

/-- Walsh's coincidence theorem in degree two for a closed disk centered at `0`: if the polar
form `2 h₁ h₂ - (r₁ + r₂)(h₁ + h₂) + 2 r₁ r₂` of `(z - r₁)(z - r₂)` vanishes at two points of the
disk, then `r₁` or `r₂` lies in the disk. -/
theorem walsh_two (r₁ r₂ h₁ h₂ : ℂ) (R : ℝ)
    (hpol : 2 * h₁ * h₂ - (r₁ + r₂) * (h₁ + h₂) + 2 * r₁ * r₂ = 0)
    (h₁R : ‖h₁‖ ≤ R) (h₂R : ‖h₂‖ ≤ R) : ‖r₁‖ ≤ R ∨ ‖r₂‖ ≤ R := by
  by_contra hcon
  simp only [not_or, not_le] at hcon
  obtain ⟨hr₁, hr₂⟩ := hcon
  have hR : 0 ≤ R := (norm_nonneg h₁).trans h₁R
  have hA : h₁ - r₁ ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h] at h₁R; linarith
  have hB : h₁ - r₂ ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h] at h₁R; linarith
  have hpol' : 2 * (h₁ - r₁) * (h₁ - r₂) = (h₁ - h₂) * ((h₁ - r₁) + (h₁ - r₂)) := by
    linear_combination hpol
  by_cases hwz : h₁ - h₂ = 0
  · rw [hwz, zero_mul] at hpol'
    exact (mul_ne_zero (mul_ne_zero two_ne_zero hA) hB) hpol'
  · have havg : ((h₁ - r₁)⁻¹ + (h₁ - r₂)⁻¹) / 2 = (h₁ - h₂)⁻¹ := by
      field_simp
      linear_combination (-1 : ℂ) * hpol
    have l1 := lag_lt_one R h₁ r₁ h₁R hr₁
    have l2 := lag_lt_one R h₁ r₂ h₁R hr₂
    have lav := lag_avg_two R h₁ (h₁ - r₁)⁻¹ (h₁ - r₂)⁻¹ h₁R
    rw [havg] at lav
    have := lt_norm_of_lag R hR h₁ h₂ hwz (by linarith)
    linarith

end BorceaDegreeFour

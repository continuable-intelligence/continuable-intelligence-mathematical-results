import BorceaDegreeFour.Walsh

set_option autoImplicit false

/-!
# Walsh's coincidence theorem in degree three (closed disk centered at `0`)

Laguerre's step: if all zeros `r₁, r₂, r₃` of a cubic lie outside the closed disk `‖z‖ ≤ R` and
`h` lies in the disk, then every zero `z` of the polar derivative
`3 f(z) + (h - z) f'(z)` lies outside the disk (`laguerre_three`): at such a `z` inside the disk,
`(z - h)⁻¹` is the average of the `(z - r_k)⁻¹`, and the convexity of the Laguerre quantity
(`lag_avg_three`) contradicts `lag_lt_one`, `lt_norm_of_lag`. The polar form of `f` at
`(h₁, h₂, h₃)` is the polar form of the quadratic polar derivative at `h₃`, evaluated at
`(h₁, h₂)`, so `walsh_two` finishes (`walsh_three`).
-/

namespace BorceaDegreeFour

/-- Convexity of the Laguerre quantity (three points, `‖w‖ ≤ R`). -/
lemma lag_avg_three (R : ℝ) (w u₁ u₂ u₃ : ℂ) (hw : ‖w‖ ≤ R) :
    lag R w ((u₁ + u₂ + u₃) / 3) ≤ (lag R w u₁ + lag R w u₂ + lag R w u₃) / 3 := by
  have hR : 0 ≤ R := (norm_nonneg w).trans hw
  have hk : 0 ≤ R ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hn : ‖(u₁ + u₂ + u₃) / 3‖ ^ 2 ≤ (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2) / 3 := by
    rw [norm_sq_eq_re_im, norm_sq_eq_re_im, norm_sq_eq_re_im, norm_sq_eq_re_im]
    simp
    nlinarith [sq_nonneg (u₁.re - u₂.re), sq_nonneg (u₁.im - u₂.im),
      sq_nonneg (u₁.re - u₃.re), sq_nonneg (u₁.im - u₃.im),
      sq_nonneg (u₂.re - u₃.re), sq_nonneg (u₂.im - u₃.im)]
  have hre : (w * ((u₁ + u₂ + u₃) / 3)).re = ((w * u₁).re + (w * u₂).re + (w * u₃).re) / 3 := by
    simp [Complex.mul_re]; ring
  unfold lag
  rw [hre]
  nlinarith [mul_le_mul_of_nonneg_left hn hk]

/-- Laguerre's step in degree three: if the zeros `r₁, r₂, r₃` lie outside the closed disk
`‖z‖ ≤ R` and `‖h‖ ≤ R`, every zero `z` of the polar derivative `3 f(z) + (h - z) f'(z)` of
`f = (z - r₁)(z - r₂)(z - r₃)` lies outside the disk. -/
lemma laguerre_three (r₁ r₂ r₃ h z : ℂ) (R : ℝ) (hh : ‖h‖ ≤ R)
    (hr₁ : R < ‖r₁‖) (hr₂ : R < ‖r₂‖) (hr₃ : R < ‖r₃‖)
    (hz : 3 * ((z - r₁) * (z - r₂) * (z - r₃)) + (h - z) *
      ((z - r₂) * (z - r₃) + (z - r₁) * (z - r₃) + (z - r₁) * (z - r₂)) = 0) :
    R < ‖z‖ := by
  by_contra hcon
  rw [not_lt] at hcon
  have hR : 0 ≤ R := (norm_nonneg h).trans hh
  have ne : ∀ r : ℂ, R < ‖r‖ → z - r ≠ 0 := by
    intro r hr e; rw [sub_eq_zero] at e; rw [e] at hcon; linarith
  have h1 := ne r₁ hr₁
  have h2 := ne r₂ hr₂
  have h3 := ne r₃ hr₃
  by_cases hzh : z - h = 0
  · have e : h - z = 0 := by rw [← neg_sub, hzh, neg_zero]
    rw [e, zero_mul, add_zero] at hz
    exact (mul_ne_zero (three_ne_zero) (mul_ne_zero (mul_ne_zero h1 h2) h3)) hz
  · have havg : ((z - r₁)⁻¹ + (z - r₂)⁻¹ + (z - r₃)⁻¹) / 3 = (z - h)⁻¹ := by
      field_simp
      linear_combination (-1 : ℂ) * hz
    have l1 := lag_lt_one R z r₁ hcon hr₁
    have l2 := lag_lt_one R z r₂ hcon hr₂
    have l3 := lag_lt_one R z r₃ hcon hr₃
    have lav := lag_avg_three R z (z - r₁)⁻¹ (z - r₂)⁻¹ (z - r₃)⁻¹ hcon
    rw [havg] at lav
    have := lt_norm_of_lag R hR z h hzh (by linarith)
    linarith

/-- The polar form (times three) of `f = (z - r₁)(z - r₂)(z - r₃)` at `(x, y, w)`:
`3xyw - p₁(xy + xw + yw) + p₂(x + y + w) - 3p₃`, with `p_k` the elementary symmetric
functions of the zeros. -/
def polar3 (r₁ r₂ r₃ x y w : ℂ) : ℂ :=
  3 * x * y * w - (r₁ + r₂ + r₃) * (x * y + x * w + y * w)
    + (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * (x + y + w) - 3 * (r₁ * r₂ * r₃)

lemma polar3_symm₁₂ (r₁ r₂ r₃ x y w : ℂ) : polar3 r₁ r₂ r₃ x y w = polar3 r₁ r₂ r₃ y x w := by
  unfold polar3; ring

lemma polar3_symm₁₃ (r₁ r₂ r₃ x y w : ℂ) : polar3 r₁ r₂ r₃ x y w = polar3 r₁ r₂ r₃ w y x := by
  unfold polar3; ring

lemma polar3_diag (r₁ r₂ r₃ m : ℂ) :
    polar3 r₁ r₂ r₃ m m m = 3 * ((m - r₁) * (m - r₂) * (m - r₃)) := by
  unfold polar3; ring

/-- The core of `walsh_three`: the case where the polar derivative at `w` is a genuine
quadratic (`3w ≠ r₁ + r₂ + r₃`). -/
lemma walsh_three_core (r₁ r₂ r₃ x y w : ℂ) (R : ℝ) (hA : 3 * w - (r₁ + r₂ + r₃) ≠ 0)
    (hpol : polar3 r₁ r₂ r₃ x y w = 0) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖r₁‖ ≤ R ∨ ‖r₂‖ ≤ R ∨ ‖r₃‖ ≤ R := by
  by_contra hcon
  simp only [not_or, not_le] at hcon
  obtain ⟨hr₁, hr₂, hr₃⟩ := hcon
  set A := 3 * w - (r₁ + r₂ + r₃) with hA_def
  set B := (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) - (r₁ + r₂ + r₃) * w with hB_def
  set C := (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * w - 3 * (r₁ * r₂ * r₃) with hC_def
  clear_value A B C
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (B ^ 2 - A * C)
  set t₁ := (-B + s) / A with ht₁
  set t₂ := (-B - s) / A with ht₂
  clear_value t₁ t₂
  have hsum : t₁ + t₂ = -2 * B / A := by rw [ht₁, ht₂]; field_simp; ring
  have hprod : t₁ * t₂ = C / A := by
    have e : t₁ * t₂ = (B ^ 2 - s * s) / (A * A) := by rw [ht₁, ht₂]; field_simp; ring
    rw [e, ← hs]; field_simp; ring
  -- the polar derivative at `w`, evaluated at `z`, is `A (z - t₁)(z - t₂)`
  have hD : ∀ z : ℂ, 3 * ((z - r₁) * (z - r₂) * (z - r₃)) + (w - z) *
      ((z - r₂) * (z - r₃) + (z - r₁) * (z - r₃) + (z - r₁) * (z - r₂))
      = A * ((z - t₁) * (z - t₂)) := by
    intro z
    have e1 : A * ((z - t₁) * (z - t₂)) = A * z ^ 2 - A * (t₁ + t₂) * z + A * (t₁ * t₂) := by
      ring
    rw [e1, hsum, hprod]
    field_simp
    rw [hA_def, hB_def, hC_def]
    ring
  have hz₁ : R < ‖t₁‖ := laguerre_three r₁ r₂ r₃ w t₁ R hw hr₁ hr₂ hr₃ (by rw [hD]; ring)
  have hz₂ : R < ‖t₂‖ := laguerre_three r₁ r₂ r₃ w t₂ R hw hr₁ hr₂ hr₃ (by rw [hD]; ring)
  have hpol2 : 2 * x * y - (t₁ + t₂) * (x + y) + 2 * t₁ * t₂ = 0 := by
    have e : polar3 r₁ r₂ r₃ x y w = A * (x * y) + B * (x + y) + C := by
      unfold polar3; rw [hA_def, hB_def, hC_def]; ring
    rw [e] at hpol
    rw [mul_assoc 2 t₁ t₂, hsum, hprod]
    field_simp
    linear_combination 2 * hpol
  rcases walsh_two t₁ t₂ x y R hpol2 hx hy with h | h <;> linarith

/-- Walsh's coincidence theorem in degree three for a closed disk centered at `0`: if the polar
form of `(z - r₁)(z - r₂)(z - r₃)` vanishes at three points of the disk, then one of `r₁, r₂, r₃`
lies in the disk. -/
theorem walsh_three (r₁ r₂ r₃ h₁ h₂ h₃ : ℂ) (R : ℝ) (hpol : polar3 r₁ r₂ r₃ h₁ h₂ h₃ = 0)
    (h₁R : ‖h₁‖ ≤ R) (h₂R : ‖h₂‖ ≤ R) (h₃R : ‖h₃‖ ≤ R) :
    ‖r₁‖ ≤ R ∨ ‖r₂‖ ≤ R ∨ ‖r₃‖ ≤ R := by
  by_cases hA₃ : 3 * h₃ - (r₁ + r₂ + r₃) ≠ 0
  · exact walsh_three_core r₁ r₂ r₃ h₁ h₂ h₃ R hA₃ hpol h₁R h₂R h₃R
  by_cases hA₁ : 3 * h₁ - (r₁ + r₂ + r₃) ≠ 0
  · rw [polar3_symm₁₃] at hpol
    exact walsh_three_core r₁ r₂ r₃ h₃ h₂ h₁ R hA₁ hpol h₃R h₂R h₁R
  by_cases hA₂ : 3 * h₂ - (r₁ + r₂ + r₃) ≠ 0
  · rw [polar3_symm₁₂, polar3_symm₁₃] at hpol
    exact walsh_three_core r₁ r₂ r₃ h₃ h₁ h₂ R hA₂ hpol h₃R h₁R h₂R
  simp only [ne_eq, not_not] at hA₁ hA₂ hA₃
  have e₁ : h₁ = h₃ := by linear_combination (hA₁ - hA₃) / 3
  have e₂ : h₂ = h₃ := by linear_combination (hA₂ - hA₃) / 3
  rw [e₁, e₂, polar3_diag] at hpol
  have hp : (h₃ - r₁) * (h₃ - r₂) * (h₃ - r₃) = 0 := by
    have := hpol; linear_combination this / 3
  rcases mul_eq_zero.mp hp with h | h
  · rcases mul_eq_zero.mp h with h | h
    · left; rw [← sub_eq_zero.mp h]; exact h₃R
    · right; left; rw [← sub_eq_zero.mp h]; exact h₃R
  · right; right; rw [← sub_eq_zero.mp h]; exact h₃R

end BorceaDegreeFour

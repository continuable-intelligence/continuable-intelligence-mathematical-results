import LiebThirringSum.Sanity

set_option autoImplicit false

/-!
# The semiclassical constants and their lifting law

`Lcl γ d = Γ(γ + 1) / ((4π)^{d/2} Γ(γ + d/2 + 1))`, the semiclassical Lieb–Thirring constant
`L^cl_{γ,d}`. The lifting law `Lcl_mul`: `Lcl γ d₁ * Lcl (γ + d₁/2) d₂ = Lcl γ (d₁ + d₂)` (the
Gamma factors telescope). It is the arithmetic of every dimension-lifting chain: integrating
`d₁` free directions in closed form raises the exponent by `d₁/2`, and when the remaining
`d₂`-dimensional constant is semiclassical the chain loses nothing. Instances: `Lcl 1 3 = Lcl13`,
`Lcl 1 2 = 1/(8π)`, and the chains `Lcl 1 2 * Lcl 2 1 = Lcl 1 3`, `Lcl 1 1 * Lcl (3/2) 2 = Lcl 1 3`,
`Lcl 1 1 * Lcl (3/2) 1 = Lcl 1 2`; the two-dimensional pairing `1/(4 (2π/R)) = R Lcl 1 2`.
-/

namespace LiebThirringSum

/-- The semiclassical constant `L^cl_{γ,d} = Γ(γ + 1) / ((4π)^{d/2} Γ(γ + d/2 + 1))`. -/
noncomputable def Lcl (γ d : ℝ) : ℝ :=
  Real.Gamma (γ + 1) / ((4 * Real.pi) ^ (d / 2) * Real.Gamma (γ + d / 2 + 1))

/-- The lifting law of the semiclassical constants. -/
theorem Lcl_mul {γ d₁ d₂ : ℝ} (hγ : 0 ≤ γ) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) :
    Lcl γ d₁ * Lcl (γ + d₁ / 2) d₂ = Lcl γ (d₁ + d₂) := by
  have h4 : (0 : ℝ) < 4 * Real.pi := by positivity
  have g1 : Real.Gamma (γ + d₁ / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have g2 : Real.Gamma (γ + d₁ / 2 + d₂ / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have p1 : (4 * Real.pi) ^ (d₁ / 2) ≠ 0 := (Real.rpow_pos_of_pos h4 _).ne'
  have p2 : (4 * Real.pi) ^ (d₂ / 2) ≠ 0 := (Real.rpow_pos_of_pos h4 _).ne'
  unfold Lcl
  rw [show γ + (d₁ + d₂) / 2 + 1 = γ + d₁ / 2 + d₂ / 2 + 1 by ring,
    show (d₁ + d₂) / 2 = d₁ / 2 + d₂ / 2 by ring, Real.rpow_add h4]
  field_simp

theorem Lcl_one_three : Lcl 1 3 = Lcl13 := by
  rw [← Lcl13_eq]
  unfold Lcl
  norm_num

theorem Lcl_one_two : Lcl 1 2 = 1 / (8 * Real.pi) := by
  have g3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]
    norm_num
  unfold Lcl
  rw [show (1 : ℝ) + 2 / 2 + 1 = 3 by norm_num, g3, show (1 : ℝ) + 1 = 2 by norm_num,
    Real.Gamma_two, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  ring

/-- Layered potentials, and the lifting from two dimensions:
`L^cl_{1,2} L^cl_{2,1} = L^cl_{1,3}`. -/
theorem Lcl_lift_two_one : Lcl 1 2 * Lcl 2 1 = Lcl 1 3 := by
  have h := Lcl_mul (γ := 1) (d₁ := 2) (d₂ := 1) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- Columnar potentials, and the lifting from one dimension:
`L^cl_{1,1} L^cl_{3/2,2} = L^cl_{1,3}`. -/
theorem Lcl_lift_one_two : Lcl 1 1 * Lcl (3 / 2) 2 = Lcl 1 3 := by
  have h := Lcl_mul (γ := 1) (d₁ := 1) (d₂ := 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- The Laptev–Weidl chain in two dimensions: `L^cl_{1,1} L^cl_{3/2,1} = L^cl_{1,2}`. -/
theorem Lcl_lift_one_one : Lcl 1 1 * Lcl (3 / 2) 1 = Lcl 1 2 := by
  have h := Lcl_mul (γ := 1) (d₁ := 1) (d₂ := 1) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- The two-dimensional pairing: the kinetic constant `2π / R` is dual to the spectral constant
`R L^cl_{1,2}` (`legendre_two_two` with `J = 2π / R`). -/
theorem kinetic_spectral_two {R : ℝ} (hR : 0 < R) :
    1 / (4 * (2 * Real.pi / R)) = R * Lcl 1 2 := by
  rw [Lcl_one_two]
  have : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

end LiebThirringSum

import BorceaDegreeFour.RBound

set_option autoImplicit false

/-!
# The two-point (Lagrange) certificate for `σ_1` in degree four

`le_pVariance_of_lagrange`: for pairwise distinct zeros `a, x, y, z` and any two points
`c₁, c₂ : ℂ`, if `4ρ ‖(u - c₁)(u - c₂)‖ ≤ ‖∏_{v ≠ u} (u - v)‖` at each zero `u`, then
`ρ ≤ σ_1(F)`. Dual certificate `u_k = 4ρ (z_k - c₁)(z_k - c₂) / ∏_{l ≠ k} (z_k - z_l)`:
`‖u_k‖ ≤ 1`, and Lagrange interpolation at the four nodes gives `∑_k u_k (z_k - c) = 4ρ` for
every center `c` (`lagW_identity`: the third divided difference of the monic cubic
`(z - c₁)(z - c₂)(z - c)` is one).

Every quadratic `P` with nonzero leading coefficient is a multiple of some `(z - c₁)(z - c₂)`, so
this family is the Lagrange form of the whole dual of the geometric-median problem in degree four,
written with the zeros only (no critical points). Instances: `c₁, c₂` the zeros of `F''` gives the
`F''/F'` certificate (`le_pVariance_of_rsum`); `c₁, c₂` two critical points gives the nearest-zero
bound at the third; `c₁, c₂` two zeros gives the pair bound; `c₁ = c₂ = m` is tight at every
regular 4-gon `(z - m)^4 - b`.
-/

namespace BorceaDegreeFour

open Polynomial

/-- The Lagrange weight of the zero `p` (other zeros `q, s, t`) for the quadratic
`(z - c₁)(z - c₂)`: `(p - c₁)(p - c₂) / ((p - q)(p - s)(p - t))`. -/
noncomputable def lagW (c₁ c₂ p q s t : ℂ) : ℂ :=
  (p - c₁) * (p - c₂) / ((p - q) * (p - s) * (p - t))

/-- Lagrange interpolation at four distinct nodes: the third divided difference of the monic
quadratic `(z - c₁)(z - c₂)(z - c)` (degree three, leading coefficient one) is one. -/
lemma lagW_identity (a x y z c₁ c₂ c : ℂ) (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    lagW c₁ c₂ a x y z * (a - c) + lagW c₁ c₂ x a y z * (x - c)
      + lagW c₁ c₂ y a x z * (y - c) + lagW c₁ c₂ z a x y * (z - c) = 1 := by
  have h1 : a - x ≠ 0 := sub_ne_zero.mpr hax
  have h2 : a - y ≠ 0 := sub_ne_zero.mpr hay
  have h3 : a - z ≠ 0 := sub_ne_zero.mpr haz
  have h4 : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have h5 : x - z ≠ 0 := sub_ne_zero.mpr hxz
  have h6 : y - z ≠ 0 := sub_ne_zero.mpr hyz
  have h1' : x - a ≠ 0 := sub_ne_zero.mpr hax.symm
  have h2' : y - a ≠ 0 := sub_ne_zero.mpr hay.symm
  have h3' : z - a ≠ 0 := sub_ne_zero.mpr haz.symm
  have h4' : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have h5' : z - x ≠ 0 := sub_ne_zero.mpr hxz.symm
  have h6' : z - y ≠ 0 := sub_ne_zero.mpr hyz.symm
  unfold lagW
  field_simp
  ring

/-- One zero's share: `4ρ ‖(p - c₁)(p - c₂)‖ ≤ ‖(p - q)(p - s)(p - t)‖` gives
`Re(4ρ w (p - c)) ≤ ‖p - c‖` for the Lagrange weight `w`. -/
lemma lagShare_le (c₁ c₂ p q s t c : ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hd : (p - q) * (p - s) * (p - t) ≠ 0)
    (h : 4 * ρ * ‖(p - c₁) * (p - c₂)‖ ≤ ‖(p - q) * (p - s) * (p - t)‖) :
    ((4 * ρ : ℝ) * (lagW c₁ c₂ p q s t * (p - c))).re ≤ ‖p - c‖ := by
  have hpos : 0 < ‖(p - q) * (p - s) * (p - t)‖ := norm_pos_iff.mpr hd
  have hw : 4 * ρ * ‖lagW c₁ c₂ p q s t‖ ≤ 1 := by
    unfold lagW
    rw [norm_div, ← mul_div_assoc, div_le_one hpos]
    exact h
  calc ((4 * ρ : ℝ) * (lagW c₁ c₂ p q s t * (p - c))).re
      ≤ ‖((4 * ρ : ℝ) : ℂ) * (lagW c₁ c₂ p q s t * (p - c))‖ := Complex.re_le_norm _
    _ = 4 * ρ * ‖lagW c₁ c₂ p q s t‖ * ‖p - c‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
    _ ≤ 1 * ‖p - c‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    _ = ‖p - c‖ := one_mul _

/-- The two-point (Lagrange) certificate, the dual of the geometric-median problem in degree
four: for any `c₁ c₂ : ℂ`, if `4ρ ‖(u - c₁)(u - c₂)‖ ≤ ‖∏_{v ≠ u} (u - v)‖` at each of the four
pairwise distinct zeros `u`, then `ρ ≤ σ_1(F)`. -/
theorem le_pVariance_of_lagrange (F : ℂ[X]) (hF : F.natDegree = 4) (a x y z : ℂ)
    (hr : F.roots = a ::ₘ x ::ₘ y ::ₘ {z}) (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (c₁ c₂ : ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (ha : 4 * ρ * ‖(a - c₁) * (a - c₂)‖ ≤ ‖(a - x) * (a - y) * (a - z)‖)
    (hx : 4 * ρ * ‖(x - c₁) * (x - c₂)‖ ≤ ‖(x - a) * (x - y) * (x - z)‖)
    (hy : 4 * ρ * ‖(y - c₁) * (y - c₂)‖ ≤ ‖(y - a) * (y - x) * (y - z)‖)
    (hz : 4 * ρ * ‖(z - c₁) * (z - c₂)‖ ≤ ‖(z - a) * (z - x) * (z - y)‖) :
    ρ ≤ pVariance 1 F := by
  apply le_pVariance_one
  intro c
  rw [meanDist_four F hF a x y z hr c]
  have hid := lagW_identity a x y z c₁ c₂ c hax hay haz hxy hxz hyz
  have key : ((4 * ρ : ℝ) * (lagW c₁ c₂ a x y z * (a - c))).re
      + ((4 * ρ : ℝ) * (lagW c₁ c₂ x a y z * (x - c))).re
      + ((4 * ρ : ℝ) * (lagW c₁ c₂ y a x z * (y - c))).re
      + ((4 * ρ : ℝ) * (lagW c₁ c₂ z a x y * (z - c))).re = 4 * ρ := by
    rw [← Complex.add_re, ← Complex.add_re, ← Complex.add_re, ← mul_add, ← mul_add, ← mul_add,
      hid]
    simp
  have d1 : (a - x) * (a - y) * (a - z) ≠ 0 := by
    simp [sub_eq_zero, hax, hay, haz]
  have d2 : (x - a) * (x - y) * (x - z) ≠ 0 := by
    simp [sub_eq_zero, hax.symm, hxy, hxz]
  have d3 : (y - a) * (y - x) * (y - z) ≠ 0 := by
    simp [sub_eq_zero, hay.symm, hxy.symm, hyz]
  have d4 : (z - a) * (z - x) * (z - y) ≠ 0 := by
    simp [sub_eq_zero, haz.symm, hxz.symm, hyz.symm]
  have e1 := lagShare_le c₁ c₂ a x y z c ρ hρ d1 ha
  have e2 := lagShare_le c₁ c₂ x a y z c ρ hρ d2 hx
  have e3 := lagShare_le c₁ c₂ y a x z c ρ hρ d3 hy
  have e4 := lagShare_le c₁ c₂ z a x y c ρ hρ d4 hz
  linarith

end BorceaDegreeFour

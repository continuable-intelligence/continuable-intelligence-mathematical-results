import TetrablockParrott.YesClosure

/-!
# A matrix polynomial bounded on the closed tetrablock (node F2)

`F_ρ(x) = (ρ x₃ I + L(x)) (I + ρ L(x))⁻¹` with `L(x) = [[0, x₁], [x₂, 0]]` and `ρ = 3/4` is
`[MR]`, Theorem 2.6, for `B = (E₁₂, E₂₁, I)`, written with `L² = x₁ x₂ I`. Its bound on the closed
tetrablock is proved here directly from the inequalities of `YesClosure`, through the Gram form
`|u₀ + ρx₁u₁|² + |ρx₂u₀ + u₁|² - |ρx₃u₀ + x₁u₁|² - |x₂u₀ + ρx₃u₁|²
  = d₁|u₀|² + d₂|u₁|² + 2ρ Re(u₀ ū₁ ō)`, `o = x₁(1 - x̄₃) + x̄₂(1 - x₃)`.
The polynomial `P = F_ρ (1 - (ρ²x₁x₂)⁴)` has `sup_Ē ‖P‖ ≤ 1 + ρ⁸`.
-/

set_option autoImplicit false

open Set
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace TetrablockParrott

/-- The Gram identity. -/
theorem gram_identity (x0 x1 x2 u0 u1 : ℂ) (r : ℝ) :
    ‖u0 + r * x0 * u1‖ ^ 2 + ‖r * x1 * u0 + u1‖ ^ 2 - ‖r * x2 * u0 + x0 * u1‖ ^ 2 -
        ‖x1 * u0 + r * x2 * u1‖ ^ 2 =
      (1 - r ^ 2 * ‖x2‖ ^ 2 - (1 - r ^ 2) * ‖x1‖ ^ 2) * ‖u0‖ ^ 2 +
        (1 - r ^ 2 * ‖x2‖ ^ 2 - (1 - r ^ 2) * ‖x0‖ ^ 2) * ‖u1‖ ^ 2 +
          2 * r * (u0 * conj u1 * conj (x0 * (1 - conj x2) + conj x1 * (1 - x2))).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im,
    map_add, map_sub, map_mul, map_one, Complex.conj_conj]
  ring

/-- `o = (x₁ - x̄₂ x₃) + conj (x₂ - x̄₁ x₃)`. -/
theorem norm_o_le (x0 x1 x2 : ℂ) :
    ‖x0 * (1 - conj x2) + conj x1 * (1 - x2)‖ ≤
      ‖x0 - conj x1 * x2‖ + ‖x1 - conj x0 * x2‖ := by
  have e : x0 * (1 - conj x2) + conj x1 * (1 - x2) =
      (x0 - conj x1 * x2) + conj (x1 - conj x0 * x2) := by
    simp only [map_sub, map_mul, Complex.conj_conj]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_conj]

/-- `2 e a b ≤ d₁ a² + d₂ b²` when `e² ≤ d₁ d₂`, `d₁, d₂ ≥ 0`. -/
theorem two_mul_le_of_sq_le {d1 d2 e a b : ℝ} (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (he : e ^ 2 ≤ d1 * d2) : 2 * e * a * b ≤ d1 * a ^ 2 + d2 * b ^ 2 := by
  rcases hd1.eq_or_lt with h0 | hpos
  · subst h0
    have : e = 0 := by nlinarith [sq_nonneg e]
    subst this
    nlinarith [sq_nonneg b]
  · have key : d1 * (2 * e * a * b) ≤ d1 * (d1 * a ^ 2 + d2 * b ^ 2) := by
      nlinarith [sq_nonneg (d1 * a - e * b), mul_nonneg (sub_nonneg.2 he) (sq_nonneg b)]
    exact le_of_mul_le_mul_left key hpos

/-- **The Gram inequality on the closed tetrablock**, `ρ = 3/4`:
`‖(ρ x₃ + L) u‖ ≤ ‖(I + ρ L) u‖`. -/
theorem gram_le {x : Fin 3 → ℂ} (hx : x ∈ closure tetrablock) (u0 u1 : ℂ) :
    ‖((3 / 4 : ℝ) : ℂ) * x 2 * u0 + x 0 * u1‖ ^ 2 + ‖x 1 * u0 + ((3 / 4 : ℝ) : ℂ) * x 2 * u1‖ ^ 2 ≤
      ‖u0 + ((3 / 4 : ℝ) : ℂ) * x 0 * u1‖ ^ 2 + ‖((3 / 4 : ℝ) : ℂ) * x 1 * u0 + u1‖ ^ 2 := by
  obtain ⟨hsum, hp, hq, hs, hpq⟩ := closure_bounds hx
  have e := gram_identity (x 0) (x 1) (x 2) u0 u1 (3 / 4)
  set o := x 0 * (1 - conj (x 2)) + conj (x 1) * (1 - x 2)
  have ho : ‖o‖ ≤ 1 - ‖x 2‖ ^ 2 := (norm_o_le _ _ _).trans hsum
  have hre : -(‖u0‖ * ‖u1‖ * ‖o‖) ≤ (u0 * conj u1 * conj o).re := by
    have := Complex.abs_re_le_norm (u0 * conj u1 * conj o)
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj] at this
    linarith [neg_abs_le (u0 * conj u1 * conj o).re]
  set p := ‖x 0‖
  set q := ‖x 1‖
  set s := ‖x 2‖
  have hp0 : 0 ≤ p := norm_nonneg _
  have hq0 : 0 ≤ q := norm_nonneg _
  have hs0 : 0 ≤ s := norm_nonneg _
  set d1 : ℝ := 1 - (3 / 4) ^ 2 * s ^ 2 - (1 - (3 / 4) ^ 2) * q ^ 2
  set d2 : ℝ := 1 - (3 / 4) ^ 2 * s ^ 2 - (1 - (3 / 4) ^ 2) * p ^ 2
  have hs1 : s ^ 2 ≤ 1 := pow_le_one₀ hs0 hs
  have hp1 : p ^ 2 ≤ 1 := pow_le_one₀ hp0 hp
  have hq1 : q ^ 2 ≤ 1 := pow_le_one₀ hq0 hq
  have hd1 : 0 ≤ d1 := by simp only [d1]; linarith
  have hd2 : 0 ≤ d2 := by simp only [d2]; linarith
  have hdd : ((3 / 4) * (1 - s ^ 2)) ^ 2 ≤ d1 * d2 := by
    have h1 : d1 * d2 - ((3 / 4) * (1 - s ^ 2)) ^ 2 =
        (3 / 4) ^ 2 * (1 - (3 / 4) ^ 2) * (1 - s ^ 2) * (1 + s ^ 2 - p ^ 2 - q ^ 2) +
          (1 - (3 / 4) ^ 2) ^ 2 * (1 - p ^ 2) * (1 - q ^ 2) := by ring
    have h2 : 0 ≤ 1 - s ^ 2 := by nlinarith
    have h3 : 0 ≤ 1 - p ^ 2 := by nlinarith
    have h4 : 0 ≤ 1 - q ^ 2 := by nlinarith
    have h5 : 0 ≤ 1 + s ^ 2 - p ^ 2 - q ^ 2 := by linarith
    have : 0 ≤ d1 * d2 - ((3 / 4) * (1 - s ^ 2)) ^ 2 := by rw [h1]; positivity
    linarith
  have amgm := two_mul_le_of_sq_le hd1 hd2 hdd (a := ‖u0‖) (b := ‖u1‖)
  have hu : 0 ≤ ‖u0‖ * ‖u1‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hoo : ‖u0‖ * ‖u1‖ * ‖o‖ ≤ ‖u0‖ * ‖u1‖ * (1 - s ^ 2) := mul_le_mul_of_nonneg_left ho hu
  nlinarith

end TetrablockParrott

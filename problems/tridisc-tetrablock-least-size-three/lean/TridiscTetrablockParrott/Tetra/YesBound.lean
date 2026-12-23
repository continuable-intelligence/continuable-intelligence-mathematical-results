import TridiscTetrablockParrott.Tetra.YesClosure

/-!
# Junction J: the row realizer is bounded on the closed tetrablock

For `0 ≤ t ≤ 1`, `p² = 1 - t²` and `x` in the closed tetrablock (coordinates `a = x₁`, `b = x₂`,
`c = x₃`, numbered `0, 1, 2` in Lean), with `D = 1 + t a`, `N = c + t b - p² a b`,
`K = 1 + t ā - p² |a|²`, `s = 1 - |a|²`, `u = |b - ā c|`, `v = |a b - c|`, `X = 1 - p² |a|²`:

1. `u ≤ s` (`le_of_mem_closure` at `w = ā`);
2. `u + v ≤ s`, from `u² - v² = s (|b|² - |c|²)` and `2u ≤ 1 + |b|² - |a|² - |c|²`;
3. `s N = t (b - ā c) D - (a b - c) K` (a polynomial identity);
4. `X |D|² - |K|² = p² |a|² s ≥ 0` and `t² ≤ X`;
5. `(s |N|)² ≤ (t u |D| + v |K|)² ≤ (u + v)(u t² |D|² + v |K|²) ≤ s² X |D|²`, so `|N|² ≤ X |D|²`;
   at `s = 0` step 2 gives `c = a b` and `N = t b D`.

The conclusion `p² |a|² |D|² + |N|² ≤ |D|²` (`row_bound`) says that the row
`F(x) = (p x₁, N / D)` has norm at most `1` on `Ē`; it is `[MR]` (2.15) at `ρ = 1` for a rank-one
`B`. No division, no cover of a region and no evaluation at points.
-/

set_option autoImplicit false

open Set
open scoped ComplexConjugate

namespace TridiscTetrablockParrott.Tetra

/-- Step 1: `|x₂ - x̄₁ x₃| ≤ 1 - |x₁|²` on the closed tetrablock (the second inequality of
`le_of_mem_closure` at `w = x̄₁`). -/
theorem norm_sub_conj_mul_le {x : Fin 3 → ℂ} (hx : x ∈ closure tetrablock) :
    ‖x 1 - conj (x 0) * x 2‖ ≤ 1 - ‖x 0‖ ^ 2 := by
  have ha := (norm_le_one_of_mem_closure hx).1
  have h := (le_of_mem_closure hx (w := conj (x 0)) (by rw [Complex.norm_conj]; exact ha)).2
  have e1 : x 1 - x 2 * conj (x 0) = x 1 - conj (x 0) * x 2 := by ring
  have e2 : (1 : ℂ) - x 0 * conj (x 0) = ((1 - ‖x 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj']; push_cast; ring
  have hs : 0 ≤ 1 - ‖x 0‖ ^ 2 := by nlinarith [norm_nonneg (x 0)]
  rwa [e1, e2, Complex.norm_real, Real.norm_of_nonneg hs] at h

/-- Step 2, the identity: `|b - ā c|² - |a b - c|² = (1 - |a|²)(|b|² - |c|²)`. -/
theorem sq_sub_sq_row (a b c : ℂ) :
    ‖b - conj a * c‖ ^ 2 - ‖a * b - c‖ ^ 2 = (1 - ‖a‖ ^ 2) * (‖b‖ ^ 2 - ‖c‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Step 3, the identity: `(1 - |a|²) N = t (b - ā c) D - (a b - c) K`. -/
theorem row_numerator_identity (a b c : ℂ) (t : ℝ) :
    (1 - a * conj a) * (c + (t : ℂ) * b - ((1 - t ^ 2 : ℝ) : ℂ) * a * b) =
      (t : ℂ) * (b - conj a * c) * (1 + (t : ℂ) * a) -
        (a * b - c) * (1 + (t : ℂ) * conj a - ((1 - t ^ 2 : ℝ) : ℂ) * a * conj a) := by
  push_cast
  ring

/-- Step 4, the identity: `X |D|² - |K|² = (1 - t²) |a|² (1 - |a|²)`, `X = 1 - (1 - t²)|a|²`. -/
theorem row_denominator_identity (a : ℂ) (t : ℝ) :
    (1 - (1 - t ^ 2) * ‖a‖ ^ 2) * ‖1 + (t : ℂ) * a‖ ^ 2 -
        ‖1 + (t : ℂ) * conj a - ((1 - t ^ 2 : ℝ) : ℂ) * a * conj a‖ ^ 2 =
      (1 - t ^ 2) * ‖a‖ ^ 2 * (1 - ‖a‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Step 2, the real inequality: from `u ≤ s`, `2u ≤ s + B - C` and `u² - v² = s (B - C)`,
`u + v ≤ s`. -/
theorem real_add_le {s u v B C : ℝ} (hs0 : 0 ≤ s) (hu : u ≤ s)
    (h2 : 2 * u ≤ s + B - C) (hid : u ^ 2 - v ^ 2 = s * (B - C)) : u + v ≤ s := by
  have h := mul_le_mul_of_nonneg_left h2 hs0
  have hsq : v ^ 2 ≤ (s - u) ^ 2 := by nlinarith
  by_contra hc
  push Not at hc
  nlinarith

/-- Step 5, the real inequality: `(s n)² ≤ s² X d²` from `s n ≤ t u d + v k`, `u + v ≤ s`,
`t² ≤ X` and `k² ≤ X d²` (Cauchy-Schwarz with weights `u`, `v`). -/
theorem real_row {s u v t d k n X : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (huv : u + v ≤ s)
    (hXt : t ^ 2 ≤ X) (hkX : k ^ 2 ≤ X * d ^ 2)
    (hn : s * n ≤ t * u * d + v * k) (hsn : 0 ≤ s * n) :
    (s * n) ^ 2 ≤ s ^ 2 * (X * d ^ 2) := by
  have hXd : 0 ≤ X * d ^ 2 := (mul_nonneg (sq_nonneg t) (sq_nonneg d)).trans
    (mul_le_mul_of_nonneg_right hXt (sq_nonneg _))
  have h1 : (s * n) ^ 2 ≤ (t * u * d + v * k) ^ 2 := pow_le_pow_left₀ hsn hn 2
  have h2 : (t * u * d + v * k) ^ 2 ≤ (u + v) * (u * (t ^ 2 * d ^ 2) + v * k ^ 2) := by
    have e : (u + v) * (u * (t ^ 2 * d ^ 2) + v * k ^ 2) - (t * u * d + v * k) ^ 2 =
        u * v * (t * d - k) ^ 2 := by ring
    have := mul_nonneg (mul_nonneg hu0 hv0) (sq_nonneg (t * d - k))
    linarith
  have h3 : u * (t ^ 2 * d ^ 2) + v * k ^ 2 ≤ (u + v) * (X * d ^ 2) := by
    have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hXt (sq_nonneg d)) hu0
    have a2 := mul_le_mul_of_nonneg_left hkX hv0
    have e : (u + v) * (X * d ^ 2) = u * (X * d ^ 2) + v * (X * d ^ 2) := by ring
    linarith
  have h4 : (u + v) * (u * (t ^ 2 * d ^ 2) + v * k ^ 2) ≤ (u + v) * ((u + v) * (X * d ^ 2)) :=
    mul_le_mul_of_nonneg_left h3 (add_nonneg hu0 hv0)
  have h5 : (u + v) * ((u + v) * (X * d ^ 2)) ≤ s ^ 2 * (X * d ^ 2) := by
    have huv2 : (u + v) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (add_nonneg hu0 hv0) huv 2
    have := mul_le_mul_of_nonneg_right huv2 hXd
    have e : (u + v) * ((u + v) * (X * d ^ 2)) = (u + v) ^ 2 * (X * d ^ 2) := by ring
    linarith
  linarith

/-- **Junction J.** For `0 ≤ t ≤ 1` and `x` in the closed tetrablock,
`(1 - t²)|x₁|²|1 + t x₁|² + |x₃ + t x₂ - (1 - t²) x₁x₂|² ≤ |1 + t x₁|²`: the row
`F(x) = (√(1 - t²) x₁, (x₃ + t x₂ - (1 - t²) x₁x₂) / (1 + t x₁))` has norm at most `1` on `Ē`. -/
theorem row_bound {x : Fin 3 → ℂ} (hx : x ∈ closure tetrablock) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    (1 - t ^ 2) * ‖x 0‖ ^ 2 * ‖1 + (t : ℂ) * x 0‖ ^ 2 +
        ‖x 2 + (t : ℂ) * x 1 - ((1 - t ^ 2 : ℝ) : ℂ) * x 0 * x 1‖ ^ 2 ≤
      ‖1 + (t : ℂ) * x 0‖ ^ 2 := by
  obtain ⟨-, ha1, hb1, -, -⟩ := closure_bounds hx
  have hs0 : 0 ≤ 1 - ‖x 0‖ ^ 2 := by nlinarith [norm_nonneg (x 0)]
  have huv : ‖x 1 - conj (x 0) * x 2‖ + ‖x 0 * x 1 - x 2‖ ≤ 1 - ‖x 0‖ ^ 2 :=
    real_add_le (B := ‖x 1‖ ^ 2) (C := ‖x 2‖ ^ 2) hs0 (norm_sub_conj_mul_le hx)
      (by linarith [(two_mul_norm_le hx).1])
      (sq_sub_sq_row (x 0) (x 1) (x 2))
  have e3 := row_numerator_identity (x 0) (x 1) (x 2) t
  have hmc : (1 : ℂ) - x 0 * conj (x 0) = ((1 - ‖x 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj']; push_cast; ring
  rw [hmc] at e3
  have hNle : (1 - ‖x 0‖ ^ 2) *
      ‖x 2 + (t : ℂ) * x 1 - ((1 - t ^ 2 : ℝ) : ℂ) * x 0 * x 1‖ ≤
      t * ‖x 1 - conj (x 0) * x 2‖ * ‖1 + (t : ℂ) * x 0‖ +
        ‖x 0 * x 1 - x 2‖ *
          ‖1 + (t : ℂ) * conj (x 0) - ((1 - t ^ 2 : ℝ) : ℂ) * x 0 * conj (x 0)‖ := by
    have h := congrArg norm e3
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0] at h
    rw [h]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
  have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hXt : t ^ 2 ≤ 1 - (1 - t ^ 2) * ‖x 0‖ ^ 2 := by nlinarith [mul_nonneg ht2 hs0]
  have hKX := row_denominator_identity (x 0) t
  have hKX' : ‖1 + (t : ℂ) * conj (x 0) - ((1 - t ^ 2 : ℝ) : ℂ) * x 0 * conj (x 0)‖ ^ 2 ≤
      (1 - (1 - t ^ 2) * ‖x 0‖ ^ 2) * ‖1 + (t : ℂ) * x 0‖ ^ 2 := by
    have := mul_nonneg (mul_nonneg ht2 (sq_nonneg ‖x 0‖)) hs0
    linarith
  have hmain := real_row (norm_nonneg _) (norm_nonneg _) huv hXt hKX' hNle
    (mul_nonneg hs0 (norm_nonneg _))
  suffices hfin : ‖x 2 + (t : ℂ) * x 1 - ((1 - t ^ 2 : ℝ) : ℂ) * x 0 * x 1‖ ^ 2 ≤
      (1 - (1 - t ^ 2) * ‖x 0‖ ^ 2) * ‖1 + (t : ℂ) * x 0‖ ^ 2 by
    linarith
  rcases hs0.eq_or_lt with h0 | hpos
  · -- `|x₁| = 1`: then `x₃ = x₁ x₂` and the numerator is `t x₂ (1 + t x₁)`
    have hv : ‖x 0 * x 1 - x 2‖ = 0 :=
      le_antisymm (by linarith [norm_nonneg (x 1 - conj (x 0) * x 2)]) (norm_nonneg _)
    have hc : x 2 = x 0 * x 1 := by
      have : x 0 * x 1 - x 2 = 0 := norm_eq_zero.1 hv
      linear_combination -this
    have hND : x 2 + (t : ℂ) * x 1 - ((1 - t ^ 2 : ℝ) : ℂ) * x 0 * x 1 =
        (t : ℂ) * x 1 * (1 + (t : ℂ) * x 0) := by
      rw [hc]; push_cast; ring
    rw [hND, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
    have hb2 : ‖x 1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hb1
    have a1 := mul_le_mul_of_nonneg_right hXt (sq_nonneg ‖1 + (t : ℂ) * x 0‖)
    have a2 := mul_le_mul_of_nonneg_left hb2
      (mul_nonneg (sq_nonneg t) (sq_nonneg ‖1 + (t : ℂ) * x 0‖))
    have e : (t * ‖x 1‖ * ‖1 + (t : ℂ) * x 0‖) ^ 2 =
        t ^ 2 * ‖1 + (t : ℂ) * x 0‖ ^ 2 * ‖x 1‖ ^ 2 := by ring
    rw [e]
    linarith
  · have hs2 : 0 < (1 - ‖x 0‖ ^ 2) ^ 2 := by positivity
    rw [mul_pow] at hmain
    exact le_of_mul_le_mul_left hmain hs2

end TridiscTetrablockParrott.Tetra

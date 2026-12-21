import TridiscParrott.Sanity

/-!
# Costara's maps are bounded by one on the closed symmetrized tridisc

For `|μ| < 1` and `s ∈ Γ₃`: `|s₁ - 2μ s₂ + 3μ² s₃| ≤ |3 - 2μ s₁ + μ² s₂|`, and the
right side does not vanish (`costara_le`, `costara_den_ne_zero`). These are the maps `f_μ` of
C. Costara used in N. Nikolov, P. Pflug, P. J. Thomas, W. Zwonek, arXiv:math/0608496v2,
Section 2 (there with the coordinates of `G_n` written without alternating signs).
Our proof: with `w_i = 1 - μ z_i` and `ζ_i = z_i / w_i`, numerator and denominator are
`W Σ ζ_i` and `W (3 + μ Σ ζ_i)`, `W = w₁ w₂ w₃`; `|z_i| ≤ 1` reads
`(1 - |μ|²)|ζ_i|² - 2 Re(μ ζ_i) - 1 ≤ 0`, a convex condition, so it holds for the average of
the `ζ_i`.
-/

set_option autoImplicit false

open scoped ComplexConjugate

namespace TridiscParrott

/-- The real inequality: the convex condition passes to the sum of three points. -/
theorem convex_three {a b x0 y0 x1 y1 x2 y2 : ℝ} (hab : a ^ 2 + b ^ 2 < 1)
    (h0 : (1 - a ^ 2 - b ^ 2) * (x0 ^ 2 + y0 ^ 2) - 2 * (a * x0 - b * y0) - 1 ≤ 0)
    (h1 : (1 - a ^ 2 - b ^ 2) * (x1 ^ 2 + y1 ^ 2) - 2 * (a * x1 - b * y1) - 1 ≤ 0)
    (h2 : (1 - a ^ 2 - b ^ 2) * (x2 ^ 2 + y2 ^ 2) - 2 * (a * x2 - b * y2) - 1 ≤ 0) :
    (1 - a ^ 2 - b ^ 2) * ((x0 + x1 + x2) ^ 2 + (y0 + y1 + y2) ^ 2) -
      6 * (a * (x0 + x1 + x2) - b * (y0 + y1 + y2)) - 9 ≤ 0 := by
  have hpos : 0 < 1 - a ^ 2 - b ^ 2 := by linarith
  have hcs : (x0 + x1 + x2) ^ 2 + (y0 + y1 + y2) ^ 2 ≤
      3 * ((x0 ^ 2 + y0 ^ 2) + (x1 ^ 2 + y1 ^ 2) + (x2 ^ 2 + y2 ^ 2)) := by
    nlinarith [sq_nonneg (x0 - x1), sq_nonneg (x1 - x2), sq_nonneg (x0 - x2),
      sq_nonneg (y0 - y1), sq_nonneg (y1 - y2), sq_nonneg (y0 - y2)]
  nlinarith [mul_le_mul_of_nonneg_left hcs hpos.le]

/-- `|z| ≤ 1` in the coordinate `ζ = z / (1 - μ z)`. -/
theorem zeta_cond {μ z : ℂ} (hμ : ‖μ‖ < 1) (hz : ‖z‖ ≤ 1) :
    (1 - μ.re ^ 2 - μ.im ^ 2) * ((z / (1 - μ * z)).re ^ 2 + (z / (1 - μ * z)).im ^ 2) -
      2 * (μ.re * (z / (1 - μ * z)).re - μ.im * (z / (1 - μ * z)).im) - 1 ≤ 0 := by
  have hw : 1 - μ * z ≠ 0 := by
    intro h
    have h1 := congrArg norm (sub_eq_zero.1 h).symm
    rw [norm_mul, norm_one] at h1
    nlinarith [norm_nonneg μ, norm_nonneg z]
  set ζ := z / (1 - μ * z) with hζ
  have hz' : z = ζ / (1 + μ * ζ) := by
    have h1 : 1 + μ * ζ = 1 / (1 - μ * z) := by
      rw [hζ]; field_simp; ring
    have hw' : 1 - z * μ ≠ 0 := by rwa [mul_comm]
    rw [h1, hζ]; field_simp
  have hd : 1 + μ * ζ ≠ 0 := by
    intro h
    have h1 : 1 + μ * ζ = 1 / (1 - μ * z) := by rw [hζ]; field_simp; ring
    rw [h1] at h; simp [hw] at h
  have hn : ‖ζ‖ ^ 2 ≤ ‖1 + μ * ζ‖ ^ 2 := by
    have : ‖ζ‖ ≤ ‖1 + μ * ζ‖ := by
      rw [hz', norm_div, div_le_one (norm_pos_iff.2 hd)] at hz
      exact hz
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im] at hn
  nlinarith [hn]

/-- **Costara's inequality** on the closed polydisc, in the coordinates of `Γ₃`. -/
theorem costara_le_polydisc {μ : ℂ} (hμ : ‖μ‖ < 1) {z : Fin 3 → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖symmetrize z 0 - 2 * μ * symmetrize z 1 + 3 * μ ^ 2 * symmetrize z 2‖ ≤
      ‖3 - 2 * μ * symmetrize z 0 + μ ^ 2 * symmetrize z 1‖ := by
  have hw : ∀ i, 1 - μ * z i ≠ 0 := by
    intro i h
    have h1 := congrArg norm (sub_eq_zero.1 h).symm
    rw [norm_mul, norm_one] at h1
    nlinarith [norm_nonneg μ, norm_nonneg (z i), hz i]
  have hw' : ∀ i, 1 - z i * μ ≠ 0 := fun i => by rw [mul_comm]; exact hw i
  set S : ℂ := z 0 / (1 - μ * z 0) + z 1 / (1 - μ * z 1) + z 2 / (1 - μ * z 2) with hS
  set W : ℂ := (1 - μ * z 0) * (1 - μ * z 1) * (1 - μ * z 2) with hW
  have hN : symmetrize z 0 - 2 * μ * symmetrize z 1 + 3 * μ ^ 2 * symmetrize z 2 = W * S := by
    simp only [symmetrize, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hS, hW]
    field_simp [hw' 0, hw' 1, hw' 2]
    ring
  have hD0 : 3 - 2 * μ * symmetrize z 0 + μ ^ 2 * symmetrize z 1 =
      3 * W + μ * (symmetrize z 0 - 2 * μ * symmetrize z 1 + 3 * μ ^ 2 * symmetrize z 2) := by
    simp only [symmetrize, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hW]
    ring
  have hD : 3 - 2 * μ * symmetrize z 0 + μ ^ 2 * symmetrize z 1 = W * (3 + μ * S) := by
    rw [hD0, hN]; ring
  have hμ2 : μ.re ^ 2 + μ.im ^ 2 < 1 := by
    have : ‖μ‖ ^ 2 < 1 := by nlinarith [norm_nonneg μ]
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
  have key := convex_three hμ2 (zeta_cond hμ (hz 0)) (zeta_cond hμ (hz 1)) (zeta_cond hμ (hz 2))
  have hSle : ‖S‖ ≤ ‖3 + μ * S‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    simp only [Complex.sq_norm, Complex.normSq_apply, hS, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im] at key ⊢
    norm_num
    nlinarith [key]
  rw [hN, hD, norm_mul W S, norm_mul W (3 + μ * S)]
  exact mul_le_mul_of_nonneg_left hSle (norm_nonneg _)

/-- **Costara's inequality** on `Γ₃`. -/
theorem costara_le {μ : ℂ} (hμ : ‖μ‖ < 1) {s : Fin 3 → ℂ} (hs : s ∈ closedSymmetrizedTridisc) :
    ‖s 0 - 2 * μ * s 1 + 3 * μ ^ 2 * s 2‖ ≤ ‖3 - 2 * μ * s 0 + μ ^ 2 * s 1‖ := by
  obtain ⟨z, hz, rfl⟩ := hs
  exact costara_le_polydisc hμ hz

/-- The denominator of Costara's map does not vanish on `Γ₃`. -/
theorem costara_den_ne_zero {μ : ℂ} (hμ : ‖μ‖ < 1) {s : Fin 3 → ℂ}
    (hs : s ∈ closedSymmetrizedTridisc) : 3 - 2 * μ * s 0 + μ ^ 2 * s 1 ≠ 0 := by
  obtain ⟨z, hz, rfl⟩ := hs
  have hw : ∀ i, 1 - μ * z i ≠ 0 := by
    intro i h
    have h1 := congrArg norm (sub_eq_zero.1 h).symm
    rw [norm_mul, norm_one] at h1
    nlinarith [norm_nonneg μ, norm_nonneg (z i), hz i]
  intro h0
  have hle := costara_le_polydisc hμ hz
  rw [h0, norm_zero] at hle
  have hN := norm_le_zero_iff.1 hle
  -- numerator and denominator both vanish: `W S = 0` and `W (3 + μ S) = 0` with `W ≠ 0`
  have hW : (1 - μ * z 0) * (1 - μ * z 1) * (1 - μ * z 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (hw 2)
  have e : (3 : ℂ) * ((1 - μ * z 0) * (1 - μ * z 1) * (1 - μ * z 2)) =
      (3 - 2 * μ * symmetrize z 0 + μ ^ 2 * symmetrize z 1) -
        μ * (symmetrize z 0 - 2 * μ * symmetrize z 1 + 3 * μ ^ 2 * symmetrize z 2) := by
    simp only [symmetrize, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [h0, hN, mul_zero, sub_zero] at e
  exact hW (by simpa using e)

end TridiscParrott

import TridiscParrott.YesWitness
import TridiscParrott.YesOuter
import TridiscParrott.YesReduce

/-!
# The witness is contractive on the outer set

For `a = (a₁, a₂, a₃)` with `9|a₁|² < 1`, `|a₃| ≤ 1` and the slice conditions `CurveCond` at the
points `π₃(1, 1, p)`, `p = 1, e, ē`, the matrix
`M(a) = Σ a_j • witnessCore j = [[√6 a₁, −(√3/2) a₂], [(√3/2) a₂, √(2/3) a₃]]` has norm at most
`6/5` (`norm_witness_le`). The chain: `star`, its square and the reverse triangle
inequality give the hypotheses of `reduce_real` with `s = √5`; the determinant margin it returns and
the first column margin (`36/25 − 6x² − (3/4)Y > 0`) close the `2 × 2` criterion `quad_le_of_gram`;
`norm_le_of_sq` turns the quadratic bound into the operator norm bound.

`norm_le_of_sq` is copied verbatim from the package `tetrablock-parrott-four-by-four`
(`TetrablockParrott/YesWitness.lean`).
-/

set_option autoImplicit false

open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace TridiscParrott

/-- A `2 × 2` matrix has operator norm at most `C ≥ 0` once the quadratic bound holds for every
vector. -/
theorem norm_le_of_sq {M : Matrix (Fin 2) (Fin 2) ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : Fin 2 → ℂ,
      ‖(M.mulVec v) 0‖ ^ 2 + ‖(M.mulVec v) 1‖ ^ 2 ≤ C ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)) :
    ‖M‖ ≤ C := by
  refine (Matrix.l2_opNorm_def _).trans_le ?_
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun y => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simpa [Matrix.ofLp_toEuclideanCLM] using h y.ofLp

/-- **The `2 × 2` criterion.** If the first column margin `r − |m₀₀|² − |m₁₀|²` is positive and the
determinant margin `r² − r ‖M‖_F² + |det M|²` is nonnegative, then `‖M v‖² ≤ r ‖v‖²`. The identity
behind it: `g (r‖v‖² − ‖Mv‖²) = |g v₀ − (m̄₀₀ m₀₁ + m̄₁₀ m₁₁) v₁|² + Δ |v₁|²`. -/
theorem quad_le_of_gram {m00 m01 m10 m11 : ℂ} {r : ℝ}
    (hg : 0 < r - ‖m00‖ ^ 2 - ‖m10‖ ^ 2)
    (hΔ : 0 ≤ r ^ 2 - r * (‖m00‖ ^ 2 + ‖m01‖ ^ 2 + ‖m10‖ ^ 2 + ‖m11‖ ^ 2) +
      ‖m00 * m11 - m01 * m10‖ ^ 2) (v0 v1 : ℂ) :
    ‖m00 * v0 + m01 * v1‖ ^ 2 + ‖m10 * v0 + m11 * v1‖ ^ 2 ≤ r * (‖v0‖ ^ 2 + ‖v1‖ ^ 2) := by
  set g := r - ‖m00‖ ^ 2 - ‖m10‖ ^ 2 with hgdef
  set Δ := r ^ 2 - r * (‖m00‖ ^ 2 + ‖m01‖ ^ 2 + ‖m10‖ ^ 2 + ‖m11‖ ^ 2) +
      ‖m00 * m11 - m01 * m10‖ ^ 2 with hΔdef
  have key : g * (r * (‖v0‖ ^ 2 + ‖v1‖ ^ 2) -
      (‖m00 * v0 + m01 * v1‖ ^ 2 + ‖m10 * v0 + m11 * v1‖ ^ 2)) =
      ‖(g : ℂ) * v0 - (conj m00 * m01 + conj m10 * m11) * v1‖ ^ 2 + Δ * ‖v1‖ ^ 2 := by
    apply Complex.ofReal_injective
    simp only [hgdef, hΔdef]
    push_cast
    simp only [← Complex.mul_conj', map_add, map_sub, map_mul, Complex.conj_ofReal,
      Complex.conj_conj]
    ring
  have h1 : 0 ≤ ‖(g : ℂ) * v0 - (conj m00 * m01 + conj m10 * m11) * v1‖ ^ 2 + Δ * ‖v1‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg hΔ (sq_nonneg _))
  rw [← key] at h1
  have h2 := (mul_nonneg_iff_of_pos_left hg).1 h1
  linarith

/-- `‖t w‖² = t² ‖w‖²` for a real `t`. -/
theorem sq_norm_ofReal_mul (t : ℝ) (w : ℂ) : ‖(t : ℂ) * w‖ ^ 2 = t ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- The witness combination as an explicit matrix with real scalars. -/
theorem sum_witnessCore (a : Fin 3 → ℂ) :
    ∑ j, a j • witnessCore j =
      !![((3 * cA : ℝ) : ℂ) * a 0, -(((3 / 2 * cB : ℝ) : ℂ) * a 1);
        ((3 / 2 * cB : ℝ) : ℂ) * a 1, (cA : ℂ) * a 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessCore, Fin.sum_univ_three] <;> ring

/-- `|2 a₁ a₃ + (3/4) a₂²|² = 4|a₁|²|a₃|² + (9/16)|a₂|⁴ + 3 Re(a₁ a₃ ā₂²)`. -/
theorem sq_norm_det (a0 a1 a2 : ℂ) :
    ‖2 * a0 * a2 + 3 / 4 * a1 ^ 2‖ ^ 2 =
      4 * ‖a0‖ ^ 2 * ‖a2‖ ^ 2 + 9 / 16 * (‖a1‖ ^ 2) ^ 2 + 3 * (a0 * a2 * conj a1 ^ 2).re := by
  apply Complex.ofReal_injective
  have hre : (((a0 * a2 * conj a1 ^ 2).re : ℝ) : ℂ) =
      (a0 * a2 * conj a1 ^ 2 + conj (a0 * a2 * conj a1 ^ 2)) / 2 := by
    rw [Complex.re_eq_add_conj]
  push_cast
  rw [hre]
  simp only [← Complex.mul_conj', map_add, map_mul, map_pow, map_ofNat, map_div₀,
    Complex.conj_conj]
  ring

/-- `|4D a₃ − 108 ā₁ a₂²|² = 16 D² |a₃|² + 11664 |a₁|² |a₂|⁴ − 864 D Re(a₁ a₃ ā₂²)`. -/
theorem sq_norm_star (D : ℝ) (a0 a1 a2 : ℂ) :
    ‖((4 * D : ℝ) : ℂ) * a2 - 108 * conj a0 * a1 ^ 2‖ ^ 2 =
      16 * D ^ 2 * ‖a2‖ ^ 2 + 11664 * ‖a0‖ ^ 2 * (‖a1‖ ^ 2) ^ 2 -
        864 * D * (a0 * a2 * conj a1 ^ 2).re := by
  apply Complex.ofReal_injective
  have hre : (((a0 * a2 * conj a1 ^ 2).re : ℝ) : ℂ) =
      (a0 * a2 * conj a1 ^ 2 + conj (a0 * a2 * conj a1 ^ 2)) / 2 := by
    rw [Complex.re_eq_add_conj]
  push_cast
  rw [hre]
  simp only [← Complex.mul_conj', map_sub, map_mul, map_pow, map_ofNat, Complex.conj_conj,
    Complex.conj_ofReal]
  ring

theorem two_lt_sqrt_five : 2 < Real.sqrt 5 := by
  rw [show (2 : ℝ) = Real.sqrt 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem sqrt_five_lt : Real.sqrt 5 < 9 / 4 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- **The norm bound (Proposition 9 of the note).** Under `9|a₁|² < 1`, `|a₃| ≤ 1` and the slice
conditions at `π₃(1, 1, 1)`, `π₃(1, 1, e)`, `π₃(1, 1, ē)` (with any common `b, c, d`), the witness
combination has norm at most `6/5`. -/
theorem norm_witness_le {a : Fin 3 → ℂ} {b c d : ℂ} (ha₁ : 9 * ‖a 0‖ ^ 2 < 1)
    (ha₃ : ‖a 2‖ ≤ 1) (H1 : CurveCond (a 0) (a 1) (a 2) b c d 1)
    (He : CurveCond (a 0) (a 1) (a 2) b c d eS)
    (Hb : CurveCond (a 0) (a 1) (a 2) b c d (conj eS)) :
    ‖∑ j, a j • witnessCore j‖ ≤ 6 / 5 := by
  have hst := star ha₁ H1 He Hb
  set x := ‖a 0‖ with hx
  set z := ‖a 2‖ with hz
  set Y := ‖a 1‖ ^ 2 with hY
  set R := (a 0 * a 2 * conj (a 1) ^ 2).re with hR
  set D := 5 - 9 * x ^ 2 with hD
  have hx0 : 0 ≤ x := norm_nonneg _
  have hz0 : 0 ≤ z := norm_nonneg _
  have hY0 : 0 ≤ Y := sq_nonneg _
  have hx3 : 3 * x ≤ 1 := by nlinarith
  have hDpos : 0 < D := by nlinarith
  have hs1 := two_lt_sqrt_five
  have hs2 := sqrt_five_lt
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  set B := bS x (Real.sqrt 5) Y with hBdef
  have hst' : ‖((4 * D : ℝ) : ℂ) * a 2 - 108 * conj (a 0) * a 1 ^ 2‖ ≤ B := by
    simpa only [hBdef, bS, hD, hY, mul_comm] using hst
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hst'
  -- `star` squared
  have hS : 16 * (5 - 9 * x ^ 2) ^ 2 * z ^ 2 + 11664 * x ^ 2 * Y ^ 2 - B ^ 2 ≤
      864 * (5 - 9 * x ^ 2) * R := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hst' 2
    rw [sq_norm_star] at h
    simp only [← hD, ← hx, ← hz, ← hY, ← hR] at h ⊢
    linarith
  -- the moduli of the two terms of `star`
  have nu : ‖((4 * D : ℝ) : ℂ) * a 2‖ = 4 * D * z := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have nv : ‖108 * conj (a 0) * a 1 ^ 2‖ = 108 * x * Y := by
    rw [norm_mul, norm_mul, Complex.norm_conj, norm_pow, hx, hY]
    norm_num
  have hc2 : 4 * (5 - 9 * x ^ 2) * z - 108 * x * Y ≤ B := by
    have h := norm_sub_norm_le (((4 * D : ℝ) : ℂ) * a 2) (108 * conj (a 0) * a 1 ^ 2)
    rw [nu, nv] at h
    linarith
  have hc3 : 108 * x * Y - 4 * (5 - 9 * x ^ 2) * z ≤ B := by
    have h := norm_sub_norm_le (108 * conj (a 0) * a 1 ^ 2) (((4 * D : ℝ) : ℂ) * a 2)
    rw [nu, nv, norm_sub_rev] at h
    linarith
  have hT : -(x * Y * z) ≤ R := by
    have h := Complex.abs_re_le_norm (a 0 * a 2 * conj (a 1) ^ 2)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj] at h
    have := (abs_le.1 h).1
    simp only [← hx, ← hz, ← hY, ← hR] at this
    linarith
  have hred := reduce_real hs hs1 hs2 hx0 hx3 hz0 ha₃ hY0 hT hS hc2 hc3
  -- the column margin
  have hYb : 36 * Y ≤ D ^ 2 + D * (1 - 9 * x ^ 2) / 2 := by
    have h1 : Real.sqrt 5 * (36 * Y) ≤ Real.sqrt 5 * D ^ 2 + D * (1 - 9 * x ^ 2) := by
      simp only [hBdef, bS, ← hD] at hB0
      linarith
    have h2 : 0 ≤ D * (1 - 9 * x ^ 2) := mul_nonneg hDpos.le (by linarith)
    nlinarith
  have hgpos : 0 < 36 / 25 - 6 * x ^ 2 - 3 / 4 * Y := by nlinarith
  rw [sum_witnessCore]
  refine norm_le_of_sq (by norm_num) fun v => ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  have hA := cA_sq
  have hBq := cB_sq
  have n00 : ‖((3 * cA : ℝ) : ℂ) * a 0‖ ^ 2 = 6 * x ^ 2 := by
    rw [sq_norm_ofReal_mul, mul_pow, hA]; ring
  have n01 : ‖-(((3 / 2 * cB : ℝ) : ℂ) * a 1)‖ ^ 2 = 3 / 4 * Y := by
    rw [norm_neg, sq_norm_ofReal_mul, mul_pow, hBq]; ring
  have n10 : ‖((3 / 2 * cB : ℝ) : ℂ) * a 1‖ ^ 2 = 3 / 4 * Y := by
    rw [sq_norm_ofReal_mul, mul_pow, hBq]; ring
  have n11 : ‖(cA : ℂ) * a 2‖ ^ 2 = 2 / 3 * z ^ 2 := by
    rw [sq_norm_ofReal_mul, hA]
  have hdet : ((3 * cA : ℝ) : ℂ) * a 0 * ((cA : ℂ) * a 2) -
      -(((3 / 2 * cB : ℝ) : ℂ) * a 1) * (((3 / 2 * cB : ℝ) : ℂ) * a 1) =
      2 * a 0 * a 2 + 3 / 4 * a 1 ^ 2 := by
    have hA' : ((cA : ℂ)) ^ 2 = 2 / 3 := by rw [← Complex.ofReal_pow, hA]; push_cast; ring
    have hB' : ((cB : ℂ)) ^ 2 = 1 / 3 := by rw [← Complex.ofReal_pow, hBq]; push_cast; ring
    push_cast
    linear_combination 3 * a 0 * a 2 * hA' + 9 / 4 * a 1 ^ 2 * hB'
  have hgram := quad_le_of_gram (m00 := ((3 * cA : ℝ) : ℂ) * a 0)
    (m01 := -(((3 / 2 * cB : ℝ) : ℂ) * a 1)) (m10 := ((3 / 2 * cB : ℝ) : ℂ) * a 1)
    (m11 := (cA : ℂ) * a 2) (r := (6 / 5) ^ 2)
    (by rw [n00, n10]; linarith)
    (by rw [n00, n01, n10, n11, hdet, sq_norm_det]; simp only [← hx, ← hz, ← hY, ← hR]; nlinarith)
    (v 0) (v 1)
  simpa only [mul_comm (v 0), mul_comm (v 1), mul_assoc] using hgram

end TridiscParrott

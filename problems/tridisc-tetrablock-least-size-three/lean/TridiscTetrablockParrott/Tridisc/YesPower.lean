import TridiscTetrablockParrott.Statement

/-!
# Polynomial approximants of Costara's maps on the closed symmetrized tridisc

For `|μ| = r < 1` Costara's map is a function of one average: with `u_i = 1 / (1 - μ z_i)` and
`U = (u₁ + u₂ + u₃) / 3`, `f_μ(π₃(z)) = (U - 1) / (μ U)`. The points `u_i` lie in a disc which
the average does not leave, and on that disc `1 / U` is a geometric series. Both series are cut:

* `upoly μ N = (1/3) Σ_{k<N} μ^k p_k`, `p_k` the Newton power sums (`nsum`, a three-term recursion
  in the coordinates of `Γ₃`), so `upoly(π₃(z)) = (1/3) Σ_i Σ_{k<N} (μ z_i)^k`;
* `phiPoly μ β N L = μ⁻¹ (upoly - 1) · β Σ_{l<L} (1 - β upoly)^l`, `β = 1 - r₁²`, `r < r₁ < 1`.

The truncated kernel `Σ_{k<N} w^k` maps `|w| ≤ r` into the disc `|1 - β x| ≤ r₁` as soon as
`4 r₁ r^N ≤ r₁² - r²` (`trunc_disc`; identity `(1 - β q)(1 - w) = r₁² - w + β w^N`), on that disc
`|x - 1| ≤ r₁ |x|` (identity `β(|x - 1|² - r₁²|x|²) = |1 - βx|² - r₁²`) and
`β x Σ_{l<L} y^l = 1 - y^L`, `y = 1 - βx`; together `r |phiPoly| ≤ r₁ (1 + r₁^L)` on `Γ₃`
(`norm_phiPoly_le`). No point of `Γ₃` is evaluated: the bound is uniform.

At the origin `phiPoly` vanishes and its gradient is `(1 - (1 - β)^L) (1/3, -2μ/3, μ²)` for
`N ≥ 4` (`djet_phiPoly`): only the power sums of weighted degree at most three have a linear part.
-/

set_option autoImplicit false

open MvPolynomial
open scoped ComplexConjugate

namespace TridiscTetrablockParrott.Tridisc

/-! ## Newton power sums -/

/-- Newton power sums in the coordinates of `Γ₃`: `p_k(π₃(z)) = z₁^k + z₂^k + z₃^k`. -/
noncomputable def nsum : ℕ → MvPolynomial (Fin 3) ℂ
  | 0 => C 3
  | 1 => X 0
  | 2 => X 0 * X 0 - C 2 * X 1
  | k + 3 => X 0 * nsum (k + 2) - X 1 * nsum (k + 1) + X 2 * nsum k

theorem eval_nsum (z : Fin 3 → ℂ) :
    ∀ k, eval (symmetrize z) (nsum k) = z 0 ^ k + z 1 ^ k + z 2 ^ k
  | 0 => by simp [nsum]; norm_num
  | 1 => by simp [nsum, symmetrize]
  | 2 => by simp [nsum, symmetrize]; ring
  | k + 3 => by
    rw [nsum, map_add, map_sub, map_mul, map_mul, map_mul, eval_nsum z (k + 2),
      eval_nsum z (k + 1), eval_nsum z k]
    simp [symmetrize]
    ring

theorem eval_zero_nsum : ∀ k, eval 0 (nsum (k + 1)) = 0
  | 0 => by simp only [nsum, eval_X, Pi.zero_apply]
  | 1 => by simp only [nsum, map_sub, map_mul, eval_X, eval_C, Pi.zero_apply, mul_zero, sub_zero]
  | k + 2 => by
    change eval 0 (nsum (k + 3)) = 0
    simp only [nsum, map_add, map_sub, map_mul, eval_X, Pi.zero_apply, zero_mul, sub_zero,
      add_zero]

/-- The gradient at the origin. -/
noncomputable def djet (p : MvPolynomial (Fin 3) ℂ) (j : Fin 3) : ℂ := eval 0 (pderiv j p)

theorem djet_X_mul (i j : Fin 3) (p : MvPolynomial (Fin 3) ℂ) :
    djet (X i * p) j = eval 0 (pderiv j (X i : MvPolynomial (Fin 3) ℂ)) * eval 0 p := by
  simp only [djet, Derivation.leibniz, smul_eq_mul, map_add, map_mul, eval_X, Pi.zero_apply,
    zero_mul, zero_add]
  ring

theorem djet_nsum_add_four (k : ℕ) (j : Fin 3) : djet (nsum (k + 4)) j = 0 := by
  have e : nsum (k + 4) = X 0 * nsum (k + 3) - X 1 * nsum (k + 2) + X 2 * nsum (k + 1) := by
    rw [nsum]
  have h3 := eval_zero_nsum (k + 2)
  have h2 := eval_zero_nsum (k + 1)
  have h1 := eval_zero_nsum k
  rw [e]
  simp only [djet, map_add, map_sub] at *
  have a := djet_X_mul 0 j (nsum (k + 3))
  have b := djet_X_mul 1 j (nsum (k + 2))
  have c := djet_X_mul 2 j (nsum (k + 1))
  simp only [djet] at a b c
  rw [a, b, c, h1, h2, h3]
  ring

/-! ## The truncated average of the Cauchy kernels -/

/-- `upoly μ N = (1/3) Σ_{k<N} μ^k p_k`. -/
noncomputable def upoly (μ : ℂ) (N : ℕ) : MvPolynomial (Fin 3) ℂ :=
  ∑ k ∈ Finset.range N, C (μ ^ k / 3) * nsum k

theorem eval_upoly (μ : ℂ) (N : ℕ) (z : Fin 3 → ℂ) :
    eval (symmetrize z) (upoly μ N) =
      (∑ k ∈ Finset.range N, (μ * z 0) ^ k + ∑ k ∈ Finset.range N, (μ * z 1) ^ k +
        ∑ k ∈ Finset.range N, (μ * z 2) ^ k) / 3 := by
  simp only [upoly, map_sum, map_mul, eval_C, eval_nsum, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem eval_zero_upoly (μ : ℂ) (N : ℕ) : eval 0 (upoly μ (N + 1)) = 1 := by
  rw [upoly, Finset.sum_range_succ']
  simp only [map_add, map_sum, map_mul, eval_C, eval_zero_nsum, mul_zero,
    Finset.sum_const_zero, zero_add, pow_zero, nsum]
  norm_num

theorem djet_upoly (μ : ℂ) (N : ℕ) (j : Fin 3) :
    djet (upoly μ (N + 4)) j = μ * ![1 / 3, -(2 / 3) * μ, μ ^ 2] j := by
  have hC : ∀ (c : ℂ) (p : MvPolynomial (Fin 3) ℂ), djet (C c * p) j = c * djet p j :=
    fun c p => by simp [djet]
  have hs : djet (upoly μ (N + 4)) j = ∑ k ∈ Finset.range (N + 4), μ ^ k / 3 * djet (nsum k) j := by
    simp only [upoly, djet, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact hC _ _
  rw [hs, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ']
  simp only [djet_nsum_add_four, mul_zero, Finset.sum_const_zero, zero_add]
  fin_cases j <;>
    simp [djet, nsum, Derivation.leibniz, pderiv_X] <;> ring

/-! ## The approximant -/

/-- `β Σ_{l<L} (1 - β x)^l`, a truncated geometric series for `1 / x`. -/
noncomputable def rsum (β : ℂ) (L : ℕ) (x : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  ∑ l ∈ Finset.range L, C β * (1 - C β * x) ^ l

/-- The polynomial approximant of Costara's map `f_μ`. -/
noncomputable def phiPoly (μ β : ℂ) (N L : ℕ) : MvPolynomial (Fin 3) ℂ :=
  C μ⁻¹ * (upoly μ N - 1) * rsum β L (upoly μ N)

theorem eval_zero_phiPoly (μ β : ℂ) (N L : ℕ) : eval 0 (phiPoly μ β (N + 1) L) = 0 := by
  simp only [phiPoly, map_mul, eval_C, map_sub, map_one, eval_zero_upoly, sub_self, mul_zero,
    zero_mul]

theorem eval_zero_rsum (μ β : ℂ) (N L : ℕ) :
    eval 0 (rsum β L (upoly μ (N + 1))) = 1 - (1 - β) ^ L := by
  have h : eval 0 (rsum β L (upoly μ (N + 1))) = β * ∑ l ∈ Finset.range L, (1 - β) ^ l := by
    simp only [rsum, map_sum, map_mul, eval_C, map_pow, map_sub, map_one, eval_zero_upoly, mul_one,
      Finset.mul_sum]
  rw [h]
  have g := geom_sum_mul (1 - β) L
  linear_combination -g

/-- **The gradient of the approximant at the origin.** -/
theorem djet_phiPoly {μ : ℂ} (hμ : μ ≠ 0) (β : ℂ) (N L : ℕ) (j : Fin 3) :
    djet (phiPoly μ β (N + 4) L) j = (1 - (1 - β) ^ L) * ![1 / 3, -(2 / 3) * μ, μ ^ 2] j := by
  have hu := djet_upoly μ N j
  have h0 : eval 0 (upoly μ (N + 4)) = 1 := eval_zero_upoly μ (N + 3)
  have hr : eval 0 (rsum β L (upoly μ (N + 4))) = 1 - (1 - β) ^ L := eval_zero_rsum μ β (N + 3) L
  simp only [djet] at hu ⊢
  have hd : pderiv j (phiPoly μ β (N + 4) L) =
      (C μ⁻¹ * (upoly μ (N + 4) - 1)) * pderiv j (rsum β L (upoly μ (N + 4))) +
        rsum β L (upoly μ (N + 4)) * (C μ⁻¹ * pderiv j (upoly μ (N + 4))) := by
    simp only [phiPoly, Derivation.leibniz, smul_eq_mul, map_sub, Derivation.map_one_eq_zero,
      pderiv_C, sub_zero, mul_zero, add_zero]
  rw [hd]
  simp only [map_add, map_mul, eval_C, map_sub, map_one, h0, hr, hu, sub_self, mul_zero, zero_mul,
    zero_add]
  field_simp

/-! ## The bound on `Γ₃` -/

/-- The truncated Cauchy kernel maps `|w| ≤ r` into the disc `|1 - β x| ≤ r₁`. -/
theorem trunc_disc {r r₁ : ℝ} {w : ℂ} {N : ℕ} (hr0 : 0 ≤ r) (hrr : r < r₁) (hr1 : r₁ < 1)
    (hw : ‖w‖ ≤ r) (hN : 4 * r₁ * r ^ N ≤ r₁ ^ 2 - r ^ 2) :
    ‖1 - ((1 - r₁ ^ 2 : ℝ) : ℂ) * ∑ k ∈ Finset.range N, w ^ k‖ ≤ r₁ := by
  have hβ : 0 < 1 - r₁ ^ 2 := by nlinarith
  have hgeom := geom_sum_mul w N
  have hkey : (1 - ((1 - r₁ ^ 2 : ℝ) : ℂ) * ∑ k ∈ Finset.range N, w ^ k) * (1 - w) =
      ((r₁ ^ 2 : ℝ) : ℂ) - w + ((1 - r₁ ^ 2 : ℝ) : ℂ) * w ^ N := by
    push_cast
    linear_combination (1 - (r₁ : ℂ) ^ 2) * hgeom
  have hid : ‖((r₁ ^ 2 : ℝ) : ℂ) - w‖ ^ 2 =
      r₁ ^ 2 * ‖1 - w‖ ^ 2 - (1 - r₁ ^ 2) * (r₁ ^ 2 - ‖w‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
    ring
  have hw1 : ‖1 - w‖ ≤ 1 + r := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hw0 : 0 < ‖1 - w‖ := by
    have := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one] at this
    linarith
  set A := ‖((r₁ ^ 2 : ℝ) : ℂ) - w‖
  set B := r₁ * ‖1 - w‖
  have hA0 : 0 ≤ A := norm_nonneg _
  have hr10 : 0 < r₁ := by linarith
  have hB0 : 0 ≤ B := by positivity
  have hwr : ‖w‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hBA : A ^ 2 + (1 - r₁ ^ 2) * (r₁ ^ 2 - r ^ 2) ≤ B ^ 2 := by
    rw [hid]; simp only [B]; nlinarith
  have hAB : A ≤ B :=
    (pow_le_pow_iff_left₀ hA0 hB0 two_ne_zero).1 (by
      have : 0 ≤ (1 - r₁ ^ 2) * (r₁ ^ 2 - r ^ 2) := mul_nonneg hβ.le (by nlinarith)
      linarith)
  have hB2 : B ≤ 2 * r₁ := by simp only [B]; nlinarith
  have hwN : ‖w‖ ^ N ≤ r ^ N := pow_le_pow_left₀ (norm_nonneg _) hw N
  have hslack : (1 - r₁ ^ 2) * r ^ N ≤ B - A := by
    have h1 : (1 - r₁ ^ 2) * (4 * r₁ * r ^ N) ≤ (B - A) * (B + A) := by
      nlinarith [mul_le_mul_of_nonneg_left hN hβ.le]
    have h2 : (B - A) * (B + A) ≤ (B - A) * (4 * r₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have hnorm : ‖1 - ((1 - r₁ ^ 2 : ℝ) : ℂ) * ∑ k ∈ Finset.range N, w ^ k‖ * ‖1 - w‖ ≤
      r₁ * ‖1 - w‖ := by
    rw [← norm_mul, hkey]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hβ.le]
    have := mul_le_mul_of_nonneg_left hwN hβ.le
    linarith
  exact le_of_mul_le_mul_right hnorm hw0

/-- The value of the approximant on the disc `|1 - β x| ≤ r₁`. -/
theorem phi_value_bound {μ x : ℂ} {r r₁ : ℝ} {L : ℕ} (hμ : ‖μ‖ = r) (hr : 0 < r)
    (hr10 : 0 ≤ r₁) (hr1 : r₁ < 1) (hx : ‖1 - ((1 - r₁ ^ 2 : ℝ) : ℂ) * x‖ ≤ r₁) :
    r * ‖μ⁻¹ * (x - 1) * ∑ l ∈ Finset.range L,
        ((1 - r₁ ^ 2 : ℝ) : ℂ) * (1 - ((1 - r₁ ^ 2 : ℝ) : ℂ) * x) ^ l‖ ≤ r₁ * (1 + r₁ ^ L) := by
  set β : ℝ := 1 - r₁ ^ 2 with hβdef
  have hβ : 0 < β := by nlinarith
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp only [mul_zero, sub_zero, norm_one] at hx
    linarith
  set y : ℂ := 1 - (β : ℂ) * x with hy
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hgeom := geom_sum_mul y L
  have hsum : (β : ℂ) * x * ∑ l ∈ Finset.range L, y ^ l = 1 - y ^ L := by
    linear_combination (-1 : ℂ) * hgeom
  have hid : β * (‖x - 1‖ ^ 2 - r₁ ^ 2 * ‖x‖ ^ 2) = ‖y‖ ^ 2 - r₁ ^ 2 := by
    simp only [hy, hβdef, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im]
    ring
  have hy2 : ‖y‖ ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hx1 : ‖x - 1‖ ≤ r₁ * ‖x‖ := by
    have h : ‖x - 1‖ ^ 2 ≤ (r₁ * ‖x‖) ^ 2 := by
      have : β * (‖x - 1‖ ^ 2 - r₁ ^ 2 * ‖x‖ ^ 2) ≤ 0 := by rw [hid]; linarith
      have := nonpos_of_mul_nonpos_right this hβ
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h
  have hyL : ‖1 - y ^ L‖ ≤ 1 + r₁ ^ L := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow]
    gcongr
  have hfac : (∑ l ∈ Finset.range L, (β : ℂ) * y ^ l) = (β : ℂ) * ∑ l ∈ Finset.range L, y ^ l := by
    rw [Finset.mul_sum]
  rw [hfac]
  have hmain : r * ‖μ⁻¹ * (x - 1) * ((β : ℂ) * ∑ l ∈ Finset.range L, y ^ l)‖ * ‖x‖ =
      ‖x - 1‖ * ‖1 - y ^ L‖ := by
    rw [← hsum]
    simp only [norm_mul, norm_inv, hμ]
    field_simp
  have hle : r * ‖μ⁻¹ * (x - 1) * ((β : ℂ) * ∑ l ∈ Finset.range L, y ^ l)‖ * ‖x‖ ≤
      r₁ * (1 + r₁ ^ L) * ‖x‖ := by
    rw [hmain]
    calc ‖x - 1‖ * ‖1 - y ^ L‖ ≤ (r₁ * ‖x‖) * (1 + r₁ ^ L) :=
          mul_le_mul hx1 hyL (norm_nonneg _) (by positivity)
      _ = r₁ * (1 + r₁ ^ L) * ‖x‖ := by ring
  exact le_of_mul_le_mul_right hle hxpos

/-- **The approximant on `Γ₃`.** For `|μ| = r < r₁ < 1` and `4 r₁ r^N ≤ r₁² - r²`:
`r |phiPoly μ β N L| ≤ r₁ (1 + r₁^L)` at every point of `Γ₃`, `β = 1 - r₁²`. -/
theorem norm_phiPoly_le {μ : ℂ} {r r₁ : ℝ} (hμ : ‖μ‖ = r) (hr : 0 < r) (hrr : r < r₁)
    (hr1 : r₁ < 1) {N : ℕ} (L : ℕ) (hN : 4 * r₁ * r ^ N ≤ r₁ ^ 2 - r ^ 2) {s : Fin 3 → ℂ}
    (hs : s ∈ closedSymmetrizedTridisc) :
    r * ‖eval s (phiPoly μ ((1 - r₁ ^ 2 : ℝ) : ℂ) N L)‖ ≤ r₁ * (1 + r₁ ^ L) := by
  obtain ⟨z, hz, rfl⟩ := hs
  have hw : ∀ i, ‖μ * z i‖ ≤ r := fun i => by
    rw [norm_mul, hμ]
    exact mul_le_of_le_one_right hr.le (hz i)
  have hq : ∀ i, ‖1 - ((1 - r₁ ^ 2 : ℝ) : ℂ) * ∑ k ∈ Finset.range N, (μ * z i) ^ k‖ ≤ r₁ :=
    fun i => trunc_disc hr.le hrr hr1 (hw i) hN
  set β : ℂ := ((1 - r₁ ^ 2 : ℝ) : ℂ)
  set x := eval (symmetrize z) (upoly μ N) with hxdef
  have hx : ‖1 - β * x‖ ≤ r₁ := by
    rw [hxdef, eval_upoly]
    have e : 1 - β * ((∑ k ∈ Finset.range N, (μ * z 0) ^ k + ∑ k ∈ Finset.range N, (μ * z 1) ^ k +
        ∑ k ∈ Finset.range N, (μ * z 2) ^ k) / 3) =
        ((1 - β * ∑ k ∈ Finset.range N, (μ * z 0) ^ k) +
          (1 - β * ∑ k ∈ Finset.range N, (μ * z 1) ^ k) +
          (1 - β * ∑ k ∈ Finset.range N, (μ * z 2) ^ k)) / 3 := by ring
    rw [e, norm_div, Complex.norm_ofNat]
    have : ‖(1 - β * ∑ k ∈ Finset.range N, (μ * z 0) ^ k) +
        (1 - β * ∑ k ∈ Finset.range N, (μ * z 1) ^ k) +
        (1 - β * ∑ k ∈ Finset.range N, (μ * z 2) ^ k)‖ ≤
        ‖1 - β * ∑ k ∈ Finset.range N, (μ * z 0) ^ k‖ +
        ‖1 - β * ∑ k ∈ Finset.range N, (μ * z 1) ^ k‖ +
        ‖1 - β * ∑ k ∈ Finset.range N, (μ * z 2) ^ k‖ := norm_add₃_le
    have h0 := hq 0
    have h1 := hq 1
    have h2 := hq 2
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hev : eval (symmetrize z) (phiPoly μ β N L) =
      μ⁻¹ * (x - 1) * ∑ l ∈ Finset.range L, β * (1 - β * x) ^ l := by
    simp [phiPoly, rsum, hxdef, map_sum]
  rw [hev]
  exact phi_value_bound hμ hr (by linarith) hr1 hx

end TridiscTetrablockParrott.Tridisc

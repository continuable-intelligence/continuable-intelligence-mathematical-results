import TridiscTetrablockParrott.GammaN.Corner
import TridiscTetrablockParrott.GammaN.CubicMoment
import TridiscTetrablockParrott.GammaN.Main

/-!
# Pal's question for `Γ_n`, `3 ∤ n`: rational dilation fails with `3 × 3` matrices

S. Pal (arXiv:1712.05707v3, Example 5.11) asks whether every `Γ_n`-contraction consisting of
commuting matrices dilates to a `Γ_n`-unitary. Let `n = m + 3` with `3 ∤ n`,
`D_n = (n − 3)²/(2(n − 1))` and `κ = 1/(1 + D_n)` (`kappaN`). The row Parrott tuple
`T_j = [[0, a_j], [0, 0]]` on `ℂ¹ ⊕ ℂ²` with `a₁ = (n √(1 − κ²), 0)`,
`a₃ = (0, n κ / 3)` and `a_j = 0` otherwise (`rowA3`) is supported on `(s₁, s₃)`.

* Spectral (`specCorner`, every `n ≥ 3`): for a test with normal-form gradient `t`, put
  `x = n²|t₁|²`, `e = 1 − x`, `y = (n/3)|t₃|`; the corner bound gives `y ≤ 1 + D_n e`, so
  `(1 − κ²) x + κ² y² ≤ 1 − e + κ² e (1 + D_n)² = 1` (`real_spec3`).
* Not completely spectral (`ncomp3`): `P₃(s) = p₃/n − 2(s₁/n)(p₂/n) + (s₁/n)³` (`cubicPoly`) is
  the cubic moment `(1/n) ∑ zᵢ(zᵢ − m)²` at `s = π_n(z)` (`eval_cubicPoly`), so for `3 ∤ n` and
  `c > 1` of `exists_cubicRow_bound` the matrix `F = [[s₁/n, √c P₃(s)], [0, 0]]` (`fRow3`) is
  bounded by one on `Γ_n`, while `F(T)` maps a vector of norm `(x² + y²)^{1/2}` to one of norm
  `x² + y²`, `x = √(1 − κ²)`, `y = √c κ`, `x² + y² = 1 + (c − 1) κ² > 1`.
* No normal `bΓ_n`-dilation (`not_hasNormalDilation3`), through the block bound of a normal tuple.

Together with the odd case this answers the question negatively, with `3 × 3` matrices, for every
`n ≥ 3` not divisible by `6` (`gammaN_failure_of_not_six_dvd`); size `3` is then the least size of
a failure (`isLeast_gammaFailureSizes_of_not_six_dvd`).
-/

set_option autoImplicit false

open MvPolynomial
open scoped Matrix.Norms.L2Operator

namespace TridiscTetrablockParrott.GammaN

universe v

/-! ## The rows and the spectral certificate -/

/-- `κ = 1/(1 + D_n) = 2(m + 2)/(m² + 2m + 4)`, `n = m + 3`. -/
noncomputable def kappaN (m : ℕ) : ℝ := 2 * ((m : ℝ) + 2) / ((m : ℝ) ^ 2 + 2 * m + 4)

theorem kappaN_pos (m : ℕ) : 0 < kappaN m := by
  unfold kappaN
  positivity

theorem kappaN_le_one (m : ℕ) : kappaN m ≤ 1 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [kappaN, div_le_one (by positivity)]
  nlinarith

theorem kappaN_mul (m : ℕ) : kappaN m * (1 + (m : ℝ) ^ 2 / (2 * ((m : ℝ) + 2))) = 1 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have h2 : (0 : ℝ) < (m : ℝ) ^ 2 + 2 * m + 4 := by positivity
  rw [kappaN]
  field_simp
  ring

theorem one_sub_kappaN_sq (m : ℕ) : 0 ≤ 1 - kappaN m ^ 2 := by
  have h0 := (kappaN_pos m).le
  have h1 := kappaN_le_one m
  nlinarith

/-- `α = n √(1 − κ²)`. -/
noncomputable def alpha3 (m : ℕ) : ℝ := ((m : ℝ) + 3) * Real.sqrt (1 - kappaN m ^ 2)

/-- `β = n κ / 3`. -/
noncomputable def beta3 (m : ℕ) : ℝ := ((m : ℝ) + 3) * kappaN m / 3

theorem alpha3_sq (m : ℕ) : alpha3 m ^ 2 = ((m : ℝ) + 3) ^ 2 * (1 - kappaN m ^ 2) := by
  rw [alpha3, mul_pow, Real.sq_sqrt (one_sub_kappaN_sq m)]

/-- **The spectral certificate.** From `n²x² ≤ 1` and the corner bound: `α²x² + β²w² ≤ 1`. -/
theorem real_spec3 (m : ℕ) {x w : ℝ} (hw : 0 ≤ w) (h1 : ((m : ℝ) + 3) ^ 2 * x ^ 2 ≤ 1)
    (h2 : ((m : ℝ) + 3) / 3 * w ≤
      1 + (m : ℝ) ^ 2 / (2 * ((m : ℝ) + 2)) * (1 - ((m : ℝ) + 3) ^ 2 * x ^ 2)) :
    alpha3 m ^ 2 * x ^ 2 + beta3 m ^ 2 * w ^ 2 ≤ 1 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hκD := kappaN_mul m
  set D := (m : ℝ) ^ 2 / (2 * ((m : ℝ) + 2)) with hD
  have hD0 : 0 ≤ D := by positivity
  set κ := kappaN m with hκ
  set e := 1 - ((m : ℝ) + 3) ^ 2 * x ^ 2 with he
  have he0 : 0 ≤ e := by linarith
  have he1 : e ≤ 1 := by
    have := sq_nonneg (((m : ℝ) + 3) * x)
    nlinarith
  set y := ((m : ℝ) + 3) / 3 * w with hy
  have hy0 : 0 ≤ y := by positivity
  have hy2 : y ^ 2 ≤ (1 + D * e) ^ 2 := pow_le_pow_left₀ hy0 h2 2
  have eq : alpha3 m ^ 2 * x ^ 2 + beta3 m ^ 2 * w ^ 2 =
      (1 - κ ^ 2) * (1 - e) + κ ^ 2 * y ^ 2 := by
    rw [alpha3_sq, beta3, he, hy]
    ring
  rw [eq]
  have hee : e ^ 2 ≤ e := by nlinarith
  have hk2 : 0 ≤ κ ^ 2 := sq_nonneg κ
  have step : κ ^ 2 * y ^ 2 ≤ κ ^ 2 * (1 + D * e) ^ 2 := mul_le_mul_of_nonneg_left hy2 hk2
  have step2 : κ ^ 2 * (D ^ 2 * e ^ 2) ≤ κ ^ 2 * (D ^ 2 * e) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hee (sq_nonneg D)) hk2
  have key : e * (κ * (1 + D)) ^ 2 = e := by
    rw [hκD]
    ring
  nlinarith [step, step2, key]

/-- The rows `a₁ = (α, 0)`, `a₃ = (0, β)`, `a_j = 0` otherwise. -/
noncomputable def rowA3 (m : ℕ) : Fin (m + 3) → Matrix (Fin 1) (Fin 2) ℂ :=
  Matrix.vecCons !![(alpha3 m : ℂ), 0]
    (Matrix.vecCons 0 (Matrix.vecCons !![0, (beta3 m : ℂ)] 0))

/-- `∑ c_j a_j = (α c₁, β c₃)`. -/
theorem rowA3_combo (m : ℕ) (c : Fin (m + 3) → ℂ) :
    ∑ j, c j • rowA3 m j = !![(alpha3 m : ℂ) * c 0, (beta3 m : ℂ) * c 2] := by
  ext i k
  fin_cases i
  fin_cases k <;> simp [rowA3, Fin.sum_univ_succ] <;> ring

theorem norm_rowMap_rowA3_le (m : ℕ) {c : Fin (m + 3) → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (h : alpha3 m ^ 2 * ‖c 0‖ ^ 2 + beta3 m ^ 2 * ‖c 2‖ ^ 2 ≤ D ^ 2)
    (w : EuclideanSpace ℂ (Fin 2)) :
    ‖Tetra.rowMap (∑ j, c j • rowA3 m j) w‖ ≤ D * ‖w‖ := by
  refine Tetra.norm_rowMap_le_of_sq hD (fun w0 w1 => ?_) w
  rw [rowA3_combo]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  have hcs := Tetra.norm_sq_add_le ((alpha3 m : ℂ) * c 0) ((beta3 m : ℂ) * c 2) w0 w1
  have e0 : ‖(alpha3 m : ℂ) * c 0‖ ^ 2 = alpha3 m ^ 2 * ‖c 0‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have e1 : ‖(beta3 m : ℂ) * c 2‖ ^ 2 = beta3 m ^ 2 * ‖c 2‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [e0, e1] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right h (by positivity))

/-- `Γ_n`, `n = m + 3`, is a spectral set for the row Parrott tuple of `rowA3`. -/
theorem specCorner (m : ℕ) :
    IsRationalSpectralSet (closedSymmetrizedPolydisc (m + 3)) (rowParrottN (rowA3 m)) := by
  intro p q hq
  have h0mem := zero_mem_closedSymmetrizedPolydisc (m + 3)
  have hq0 := hq 0 h0mem
  have hu : IsUnit (polyEval (rowParrottN (rowA3 m)) q) := by
    rw [polyEval_rowParrottN]
    exact Tetra.isUnit_blkOp hq0 _
  refine ⟨hu, fun C hC => ?_⟩
  have hval : polyEval (rowParrottN (rowA3 m)) p *
      Ring.inverse (polyEval (rowParrottN (rowA3 m)) q) =
      Tetra.blkOp (eval 0 p / eval 0 q) (∑ j, quotDerivN j p q • rowA3 m j) := by
    have h : Tetra.blkOp (eval 0 p / eval 0 q) (∑ j, quotDerivN j p q • rowA3 m j) *
        polyEval (rowParrottN (rowA3 m)) q = polyEval (rowParrottN (rowA3 m)) p := by
      rw [polyEval_rowParrottN, polyEval_rowParrottN, Tetra.blkOp_mul]
      congr 1
      · field_simp
      · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, smul_smul, ← add_smul]
        congr 1
        simp only [quotDerivN]
        field_simp
        ring
    rw [← h, Ring.mul_inverse_cancel_right _ _ hu]
  rw [hval]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlt : ∀ z ∈ closedSymmetrizedPolydisc (m + 3), ‖eval z p / eval z q‖ < C + ε :=
    fun z hz => (hC z hz).trans_lt (lt_add_of_pos_right C hε)
  have hCε : 0 < C + ε := (norm_nonneg _).trans_lt (hlt 0 h0mem)
  have hc : ‖czN p q‖ < C + ε := hlt 0 h0mem
  obtain ⟨h9, hO⟩ := corner3N hq hlt
  simp only [tN_nf hq0 hc] at h9 hO
  have hδ : 0 < (C + ε) ^ 2 - ‖czN p q‖ ^ 2 := by
    nlinarith [norm_nonneg (czN p q)]
  set k := (C + ε) / ((C + ε) ^ 2 - ‖czN p q‖ ^ 2) with hkdef
  set D := ((C + ε) ^ 2 - ‖czN p q‖ ^ 2) / (C + ε) with hDdef
  have hk : 0 ≤ k := div_nonneg hCε.le hδ.le
  have hD0 : 0 ≤ D := div_nonneg hδ.le hCε.le
  have hkD : k * D = 1 := by
    rw [hkdef, hDdef]
    field_simp
  have hn : ∀ j, ‖((k : ℝ) : ℂ) * quotDerivN j p q‖ = k * ‖quotDerivN j p q‖ :=
    fun j => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk]
  rw [hn, hn] at hO
  rw [hn] at h9
  have hs := real_spec3 m (mul_nonneg hk (norm_nonneg _)) h9 hO
  have hrow : alpha3 m ^ 2 * ‖quotDerivN 0 p q‖ ^ 2 + beta3 m ^ 2 * ‖quotDerivN 2 p q‖ ^ 2 ≤
      D ^ 2 := by
    have e : D ^ 2 * (alpha3 m ^ 2 * (k * ‖quotDerivN 0 p q‖) ^ 2 +
        beta3 m ^ 2 * (k * ‖quotDerivN 2 p q‖) ^ 2) =
        (k * D) ^ 2 * (alpha3 m ^ 2 * ‖quotDerivN 0 p q‖ ^ 2 +
          beta3 m ^ 2 * ‖quotDerivN 2 p q‖ ^ 2) := by
      ring
    rw [hkD, one_pow, one_mul] at e
    rw [← e]
    calc D ^ 2 * (alpha3 m ^ 2 * (k * ‖quotDerivN 0 p q‖) ^ 2 +
          beta3 m ^ 2 * (k * ‖quotDerivN 2 p q‖) ^ 2) ≤ D ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hs (sq_nonneg D)
      _ = D ^ 2 := mul_one _
  refine Tetra.norm_blkOp_le hCε hD0 (norm_rowMap_rowA3_le m hD0 hrow) (le_of_eq ?_)
  rw [hDdef]
  simp only [czN]
  field_simp

/-! ## The cubic moment row -/

/-- `P₃(s) = p₃/n − 2(s₁/n)(p₂/n) + (s₁/n)³` with `p₂ = s₁² − 2s₂`, `p₃ = s₁³ − 3s₁s₂ + 3s₃`. -/
noncomputable def cubicPoly (m : ℕ) : MvPolynomial (Fin (m + 3)) ℂ :=
  MvPolynomial.C (1 / ((m + 3 : ℕ) : ℂ)) *
      (X 0 ^ 3 - MvPolynomial.C 3 * X 0 * X 1 + MvPolynomial.C 3 * X 2) -
    MvPolynomial.C (2 / ((m + 3 : ℕ) : ℂ) ^ 2) * X 0 * (X 0 ^ 2 - MvPolynomial.C 2 * X 1) +
    MvPolynomial.C (1 / ((m + 3 : ℕ) : ℂ) ^ 3) * X 0 ^ 3

/-- `P₃(π_n(z))` is the cubic moment of `z`. -/
theorem eval_cubicPoly {m : ℕ} (z : Fin (m + 3) → ℂ) :
    eval (symmetrizeN (m + 3) z) (cubicPoly m) = cubicMoment z := by
  have h0 := newton_one z
  have h1 := newton_two z
  have h2 := newton_three z
  have hN : ((m + 3 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
  have hsum : ∀ c : ℂ, ∑ i, z i * (z i - c) ^ 2 =
      ∑ i, z i ^ 3 - 2 * c * ∑ i, z i ^ 2 + c ^ 2 * ∑ i, z i := by
    intro c
    have : ∀ i, z i * (z i - c) ^ 2 = z i ^ 3 - 2 * c * z i ^ 2 + c ^ 2 * z i := fun i => by
      ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [cubicMoment, meanC, hsum]
  simp only [cubicPoly, map_add, map_sub, map_mul, map_pow, eval_C, eval_X]
  have e1 : symmetrizeN (m + 3) z 1 = ((∑ i, z i) ^ 2 - ∑ i, z i ^ 2) / 2 := by
    linear_combination h1 / 2
  have e2 : symmetrizeN (m + 3) z 2 = (∑ i, z i ^ 3 - (∑ i, z i) * ∑ i, z i ^ 2 +
      ((∑ i, z i) ^ 2 - ∑ i, z i ^ 2) / 2 * ∑ i, z i) / 3 := by
    rw [← e1]
    linear_combination h2 / 3
  rw [e2, e1, h0]
  field_simp
  ring

/-- `F = [[s₁/n, γ P₃(s)], [0, 0]]`. -/
noncomputable def fRow3 (m : ℕ) (γ : ℝ) : Fin 2 → Fin 2 → MvPolynomial (Fin (m + 3)) ℂ :=
  ![![MvPolynomial.C (1 / ((m + 3 : ℕ) : ℂ)) * X 0, MvPolynomial.C (γ : ℂ) * cubicPoly m],
    ![0, 0]]

/-- `‖F(s) v‖ ≤ ‖v‖` on `Γ_n` once `|m|² + γ² |P₃|² ≤ 1` on the closed polydisc. -/
theorem fRow3_form (m : ℕ) {c γ : ℝ} (hγ : γ ^ 2 = c)
    (hc : ∀ z : Fin (m + 3) → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ‖meanC z‖ ^ 2 + c * ‖cubicMoment z‖ ^ 2 ≤ 1)
    {s : Fin (m + 3) → ℂ} (hs : s ∈ closedSymmetrizedPolydisc (m + 3)) (v : Fin 2 → ℂ) :
    ‖eval s (fRow3 m γ 0 0) * v 0 + eval s (fRow3 m γ 0 1) * v 1‖ ^ 2 +
      ‖eval s (fRow3 m γ 1 0) * v 0 + eval s (fRow3 m γ 1 1) * v 1‖ ^ 2 ≤
        1 ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
  obtain ⟨z, hz, rfl⟩ := hs
  have e0 : eval (symmetrizeN (m + 3) z) (fRow3 m γ 0 0) * v 0 +
      eval (symmetrizeN (m + 3) z) (fRow3 m γ 0 1) * v 1 =
      meanC z * v 0 + ((γ : ℂ) * cubicMoment z) * v 1 := by
    simp only [fRow3, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, eval_C, eval_X]
    rw [eval_cubicPoly, newton_one, meanC]
    ring
  have e1 : eval (symmetrizeN (m + 3) z) (fRow3 m γ 1 0) * v 0 +
      eval (symmetrizeN (m + 3) z) (fRow3 m γ 1 1) * v 1 = 0 := by
    simp [fRow3]
  rw [e0, e1, norm_zero, zero_pow two_ne_zero, add_zero, one_pow, one_mul]
  have hcs := Tetra.norm_sq_add_le (meanC z) ((γ : ℂ) * cubicMoment z) (v 0) (v 1)
  have h2 : ‖(γ : ℂ) * cubicMoment z‖ ^ 2 = c * ‖cubicMoment z‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hγ]
  rw [h2] at hcs
  exact hcs.trans (mul_le_of_le_one_left (by positivity) (hc z hz))

/-- `sup_{Γ_n} ‖F‖ ≤ 1`. -/
theorem norm_fRow3_le (m : ℕ) {c γ : ℝ} (hγ : γ ^ 2 = c)
    (hc : ∀ z : Fin (m + 3) → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ‖meanC z‖ ^ 2 + c * ‖cubicMoment z‖ ^ 2 ≤ 1)
    {s : Fin (m + 3) → ℂ} (hs : s ∈ closedSymmetrizedPolydisc (m + 3)) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (Matrix.of fun i j => eval s (fRow3 m γ i j) /
        eval s (1 : MvPolynomial (Fin (m + 3)) ℂ))‖ ≤ 1 := by
  suffices h : ‖(Matrix.of fun i j => eval s (fRow3 m γ i j) /
      eval s (1 : MvPolynomial (Fin (m + 3)) ℂ))‖ ≤ 1 by
    rw [Matrix.l2_opNorm_def] at h
    exact h
  refine Tetra.norm_le_of_sq zero_le_one fun v => ?_
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using fRow3_form m hγ hc hs v

theorem fRow3_one (m : ℕ) (γ : ℝ) (j : Fin 2) : fRow3 m γ 1 j = 0 := by
  fin_cases j <;> simp [fRow3]

/-- `x = α/n = √(1 − κ²)`. -/
noncomputable def x3 (m : ℕ) : ℝ := alpha3 m / ((m : ℝ) + 3)

/-- `y = 3γβ/n = γ κ`. -/
noncomputable def y3 (m : ℕ) (γ : ℝ) : ℝ := beta3 m * (γ * (3 / ((m : ℝ) + 3)))

/-- The blocks `[[(x, 0), (0, y)], [0, 0]]`. -/
noncomputable def mrowG (x y : ℝ) : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 2) ℂ :=
  ![![!![(x : ℂ), 0], !![0, (y : ℂ)]], ![0, 0]]

theorem sum_pderiv_fRow3 (m : ℕ) (γ : ℝ) (i j : Fin 2) :
    ∑ k, eval 0 (pderiv k (fRow3 m γ i j)) • rowA3 m k = mrowG (x3 m) (y3 m γ) i j := by
  obtain ⟨n01, n02, n12⟩ := fin_three_ne m
  rw [rowA3_combo]
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [fRow3, cubicPoly, mrowG, x3, y3, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
      n02, n12, n01.symm, n02.symm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring

theorem eval_zero_fRow3 (m : ℕ) (γ : ℝ) (i j : Fin 2) : eval 0 (fRow3 m γ i j) = 0 := by
  fin_cases i <;> fin_cases j <;> simp [fRow3, cubicPoly]

theorem polyEval_fRow3 (m : ℕ) (γ : ℝ) (i j : Fin 2) :
    polyEval (rowParrottN (rowA3 m)) (fRow3 m γ i j) =
      Tetra.blkOp 0 (mrowG (x3 m) (y3 m γ) i j) := by
  rw [polyEval_rowParrottN, sum_pderiv_fRow3, eval_zero_fRow3]

/-- `F(T)` on the test vector, first row: `x · x + y · y`. -/
theorem blkOp_pair_zeroG (x y : ℝ) :
    Tetra.blkOp 0 (mrowG x y 0 0) ((x : ℂ) • EuclideanSpace.single (Sum.inr 0) (1 : ℂ)) +
        Tetra.blkOp 0 (mrowG x y 0 1) ((y : ℂ) • EuclideanSpace.single (Sum.inr 1) (1 : ℂ)) =
      ((x ^ 2 + y ^ 2 : ℝ) : ℂ) • EuclideanSpace.single (Sum.inl 0) (1 : ℂ) := by
  ext s
  rcases s with a | a
  all_goals fin_cases a
  all_goals simp [Tetra.blkOp, Tetra.blk, mrowG, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
    dotProduct, PiLp.single_apply]
  all_goals ring

/-- The second row of `F(T)` vanishes. -/
theorem blkOp_pair_oneG (x y : ℝ) (y0 y1 : EuclideanSpace ℂ (Fin 1 ⊕ Fin 2)) :
    Tetra.blkOp 0 (mrowG x y 1 0) y0 + Tetra.blkOp 0 (mrowG x y 1 1) y1 = 0 := by
  simp [mrowG, Tetra.blkOp_zero_right]

/-- The test vector `ξ = (x e₂, y e₃)` of `H ⊕ H`. -/
noncomputable def testVecG (x y : ℝ) :
    PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ (Fin 1 ⊕ Fin 2)) :=
  WithLp.toLp 2 ![(x : ℂ) • EuclideanSpace.single (Sum.inr 0) (1 : ℂ),
    (y : ℂ) • EuclideanSpace.single (Sum.inr 1) (1 : ℂ)]

theorem norm_sq_testVecG (x y : ℝ) : ‖testVecG x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [testVecG, Fin.sum_univ_two, norm_smul]

theorem blockOp_testVecG_zero (x y : ℝ) :
    (blockOp (fun i j => Tetra.blkOp 0 (mrowG x y i j)) (testVecG x y)).ofLp 0 =
      ((x ^ 2 + y ^ 2 : ℝ) : ℂ) • EuclideanSpace.single (Sum.inl 0) (1 : ℂ) := by
  rw [← blkOp_pair_zeroG]
  simp [blockOp, testVecG, Fin.sum_univ_two]

theorem blockOp_testVecG_one (x y : ℝ) :
    (blockOp (fun i j => Tetra.blkOp 0 (mrowG x y i j)) (testVecG x y)).ofLp 1 = 0 := by
  rw [← blkOp_pair_oneG x y ((x : ℂ) • EuclideanSpace.single (Sum.inr 0) (1 : ℂ))
    ((y : ℂ) • EuclideanSpace.single (Sum.inr 1) (1 : ℂ))]
  simp [blockOp, testVecG, Fin.sum_univ_two]

/-- `x² + y² = 1 + (γ² − 1) κ² > 1` for `γ > 1`. -/
theorem xy3_gt (m : ℕ) {γ : ℝ} (hγ : 1 < γ) : 1 < x3 m ^ 2 + y3 m γ ^ 2 := by
  have hn : ((m : ℝ) + 3) ≠ 0 := by positivity
  have hx : x3 m ^ 2 = 1 - kappaN m ^ 2 := by
    rw [x3, div_pow, alpha3_sq]
    field_simp
  have hy : y3 m γ = γ * kappaN m := by
    rw [y3, beta3]
    field_simp
  rw [hx, hy]
  have hk := kappaN_pos m
  have h := mul_pos (show 0 < γ ^ 2 - 1 by nlinarith) (pow_pos hk 2)
  nlinarith [h]

/-- For `3 ∤ n`, `n = m + 3`, `Γ_n` is not a complete spectral set for the row Parrott
tuple of `rowA3`. -/
theorem ncomp3 (m : ℕ) (h3 : ¬ 3 ∣ m + 3) :
    ¬ IsCompleteRationalSpectralSet (closedSymmetrizedPolydisc (m + 3))
      (rowParrottN (rowA3 m)) := by
  intro h
  obtain ⟨c, hc1, hc⟩ := exists_cubicRow_bound h3
  have hγ2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt (by linarith)
  have hγ1 : 1 < Real.sqrt c := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt zero_le_one hc1
  obtain ⟨-, hle⟩ := h 2 (fRow3 m (Real.sqrt c)) (fun _ _ => 1) (fun _ _ _ _ => by simp)
  have key := hle 1 (fun z hz => norm_fRow3_le m hγ2 hc hz)
  simp only [Tetra.polyEval_one, Ring.inverse_one, mul_one, polyEval_fRow3] at key
  set x := x3 m
  set y := y3 m (Real.sqrt c)
  have hy : ‖blockOp (fun i j => Tetra.blkOp 0 (mrowG x y i j)) (testVecG x y)‖ ^ 2 =
      (x ^ 2 + y ^ 2) ^ 2 := by
    have hnn : ‖((x ^ 2 + y ^ 2 : ℝ) : ℂ)‖ = x ^ 2 + y ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, blockOp_testVecG_zero, blockOp_testVecG_one,
      norm_smul, hnn]
    simp
  have h1 := (blockOp (fun i j => Tetra.blkOp 0 (mrowG x y i j))).le_opNorm (testVecG x y)
  have h2 := h1.trans (mul_le_mul_of_nonneg_right key (norm_nonneg _))
  have h3' := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [mul_pow, norm_sq_testVecG, hy, one_pow, one_mul] at h3'
  have hg := xy3_gt m hγ1
  nlinarith

/-- **No normal `bΓ_n`-dilation** for `3 ∤ n`, `n = m + 3`. -/
theorem not_hasNormalDilation3 (m : ℕ) (h3 : ¬ 3 ∣ m + 3) :
    ¬ HasNormalDilation.{0, v} (distinguishedBoundary (symmetrizedPolydisc (m + 3)))
      (rowParrottN (rowA3 m)) := by
  rintro ⟨K, i1, i2, i3, W, N, ⟨hc, hn, hs⟩, hd⟩
  obtain ⟨c, hc1, hcb⟩ := exists_cubicRow_bound h3
  have hγ2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt (by linarith)
  have hγ1 : 1 < Real.sqrt c := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt zero_le_one hc1
  have hN : IsNormalTupleIn (closedSymmetrizedPolydisc (m + 3)) N :=
    ⟨hc, hn, hs.trans (distinguishedBoundary_subset_closedSymmetrizedPolydisc _)⟩
  set x := x3 m
  set y := y3 m (Real.sqrt c)
  set x0 : EuclideanSpace ℂ (Fin 1 ⊕ Fin 2) :=
    (x : ℂ) • EuclideanSpace.single (Sum.inr 0) (1 : ℂ) with hx0
  set x1 : EuclideanSpace ℂ (Fin 1 ⊕ Fin 2) :=
    (y : ℂ) • EuclideanSpace.single (Sum.inr 1) (1 : ℂ) with hx1
  have hbb := Tridisc.block_bound hN (fRow3 m (Real.sqrt c)) (C := 1)
    (fun z hz v => fRow3_form m hγ2 hcb hz v) (W x0) (W x1)
  have hW : ∀ u : K, ‖ContinuousLinearMap.adjoint W.toContinuousLinearMap u‖ ≤ ‖u‖ := fun u => by
    refine ((ContinuousLinearMap.adjoint W.toContinuousLinearMap).le_opNorm u).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) W.norm_toContinuousLinearMap_le
  have e1 : ContinuousLinearMap.adjoint W.toContinuousLinearMap
      (polyEval N (fRow3 m (Real.sqrt c) 0 0) (W x0) +
        polyEval N (fRow3 m (Real.sqrt c) 0 1) (W x1)) =
      ((x ^ 2 + y ^ 2 : ℝ) : ℂ) • EuclideanSpace.single (Sum.inl 0) (1 : ℂ) := by
    rw [map_add, ← Tridisc.polyEval_of_dilates W hd, ← Tridisc.polyEval_of_dilates W hd,
      polyEval_fRow3, polyEval_fRow3, hx0, hx1, blkOp_pair_zeroG]
  have hr : ‖((x ^ 2 + y ^ 2 : ℝ) : ℂ) •
      EuclideanSpace.single (Sum.inl 0 : Fin 1 ⊕ Fin 2) (1 : ℂ)‖ ≤
        ‖polyEval N (fRow3 m (Real.sqrt c) 0 0) (W x0) +
          polyEval N (fRow3 m (Real.sqrt c) 0 1) (W x1)‖ := by
    rw [← e1]
    exact hW _
  have hnr : ‖((x ^ 2 + y ^ 2 : ℝ) : ℂ) •
      EuclideanSpace.single (Sum.inl 0 : Fin 1 ⊕ Fin 2) (1 : ℂ)‖ = x ^ 2 + y ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp
  have hx : ‖W x0‖ ^ 2 + ‖W x1‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [W.norm_map, W.norm_map, hx0, hx1]
    simp [norm_smul]
  rw [hx] at hbb
  rw [hnr] at hr
  have r0 := pow_le_pow_left₀ (by positivity) hr 2
  have hA1 := sq_nonneg ‖polyEval N (fRow3 m (Real.sqrt c) 1 0) (W x0) +
    polyEval N (fRow3 m (Real.sqrt c) 1 1) (W x1)‖
  have hg := xy3_gt m hγ1
  nlinarith

/-! ## The answer for `3 ∤ n` and for `6 ∤ n` -/

/-- **Rational dilation fails on `Γ_n` for every `n ≥ 3` with `3 ∤ n`, with `3 × 3` matrices.** -/
theorem gammaN_failure_of_not_three_dvd {n : ℕ} (h3 : ¬ 3 ∣ n) (hn : 3 ≤ n) :
    ∃ T : Fin n → (EuclideanSpace ℂ (Fin 1 ⊕ Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 1 ⊕ Fin 2)),
      (∀ i j, Commute (T i) (T j)) ∧ IsRationalSpectralSet (closedSymmetrizedPolydisc n) T ∧
        ¬ IsCompleteRationalSpectralSet (closedSymmetrizedPolydisc n) T ∧
        ¬ HasNormalDilation.{0, v} (distinguishedBoundary (symmetrizedPolydisc n)) T := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact ⟨rowParrottN (rowA3 m), rowParrottN_commute _, specCorner m, ncomp3 m h3,
    not_hasNormalDilation3.{v} m h3⟩

/-- **Rational dilation fails on `Γ_n` for every `n ≥ 3` not divisible by `6`, with `3 × 3`
matrices** (odd `n`: `gammaN_odd_failure`; even `n` with `3 ∤ n`: the cubic corner). -/
theorem gammaN_failure_of_not_six_dvd {n : ℕ} (h6 : ¬ 6 ∣ n) (hn : 3 ≤ n) :
    ∃ T : Fin n → (EuclideanSpace ℂ (Fin 1 ⊕ Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 1 ⊕ Fin 2)),
      (∀ i j, Commute (T i) (T j)) ∧ IsRationalSpectralSet (closedSymmetrizedPolydisc n) T ∧
        ¬ IsCompleteRationalSpectralSet (closedSymmetrizedPolydisc n) T ∧
        ¬ HasNormalDilation.{0, v} (distinguishedBoundary (symmetrizedPolydisc n)) T := by
  by_cases hodd : Odd n
  · exact gammaN_odd_failure.{v} hodd hn
  · have h2 : 2 ∣ n := even_iff_two_dvd.1 (Nat.not_odd_iff_even.1 hodd)
    have h3 : ¬ 3 ∣ n := fun h => h6 (by omega)
    exact gammaN_failure_of_not_three_dvd.{v} h3 hn

/-- **For `n ≥ 3` with `3 ∤ n` the least matrix size of a failure on `Γ_n` is `3`.** -/
theorem isLeast_gammaFailureSizes_of_not_three_dvd {n : ℕ} (h3 : ¬ 3 ∣ n) (hn : 3 ≤ n) :
    IsLeast (gammaFailureSizes n) 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  refine ⟨⟨Fin 1 ⊕ Fin 2, inferInstance, inferInstance, by simp,
    fun j => Matrix.fromBlocks 0 (rowA3 m j) 0 0, rowParrottN_commute _, specCorner m,
      ncomp3 m h3⟩, fun k hk => ?_⟩
  obtain ⟨ι, _, _, hcard, M, hc, hspec, hnot⟩ := hk
  by_contra hlt
  exact hnot (SizeTwo.isCompleteRationalSpectralSet_of_finrank_le_two
    (by rw [finrank_euclideanSpace]; omega) _ hc
    ⟨0, zero_mem_closedSymmetrizedPolydisc _⟩ hspec)

/-- **For every `n ≥ 3` not divisible by `6` the least matrix size of a failure on `Γ_n` is
`3`.** -/
theorem isLeast_gammaFailureSizes_of_not_six_dvd {n : ℕ} (h6 : ¬ 6 ∣ n) (hn : 3 ≤ n) :
    IsLeast (gammaFailureSizes n) 3 := by
  by_cases hodd : Odd n
  · exact isLeast_gammaFailureSizes hodd hn
  · have h2 : 2 ∣ n := even_iff_two_dvd.1 (Nat.not_odd_iff_even.1 hodd)
    have h3 : ¬ 3 ∣ n := fun h => h6 (by omega)
    exact isLeast_gammaFailureSizes_of_not_three_dvd h3 hn

end TridiscTetrablockParrott.GammaN

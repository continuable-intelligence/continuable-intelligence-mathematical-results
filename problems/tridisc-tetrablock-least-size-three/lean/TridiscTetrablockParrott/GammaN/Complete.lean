import TridiscTetrablockParrott.GammaN.Spectral
import TridiscTetrablockParrott.Tridisc.YesMain

/-!
# For odd `n` the row Parrott tuple is not completely spectral and has no normal
# `bΓ_n`-dilation

With `n = m + 2` odd, `c = 2n/(2n² − 1)` (`cN`; `c²(n² − 1) ≤ 1 < c²n²`) and `V(s)` the variance
polynomial (`varN`), the `2 × 2` polynomial matrix `F = [[s₁/n, c V(s)], [0, 0]]` (`fRowN`) has
`‖F(s)‖² = |s₁/n|² + c²|V(s)|² ≤ |s₁/n|² + (1 − |s₁/n|²) = 1` on `Γ_n` (`rowgN`). Its first jets are
`(1/n, 0, …)` and `(0, −2c, 0, …)` and `F(0) = 0`, so
`F(T) = [[blkOp 0 (α/n, 0), blkOp 0 (0, −2cβ)], [0, 0]]`; on `ξ = (x e₂, y e₃)` with `x = α/n`,
`y = −2cβ` it gives `F(T) ξ = ((x² + y²) e₁, 0)` and `‖ξ‖² = x² + y²`. Since
`α²/n² + 4β²/n² = 1` and `c > 1/n`, `x² + y² > 1` (`xy_gt`), so `‖F(T)‖ > 1 ≥ sup_{Γ_n} ‖F‖`
(`ncompN`). A normal dilation with joint spectrum in `bΓ_n ⊆ Γ_n` would give `‖F(T) ξ‖ ≤ ‖ξ‖`
through the block bound of the normal tuple (`not_hasNormalDilationN`).
-/

set_option autoImplicit false

open MvPolynomial
open scoped Matrix.Norms.L2Operator

namespace TridiscTetrablockParrott.GammaN

universe v

/-- `c = 2n/(2n² − 1)`, `n = m + 2`. -/
noncomputable def cN (m : ℕ) : ℝ := 2 * ((m : ℝ) + 2) / (2 * ((m : ℝ) + 2) ^ 2 - 1)

theorem cN_den_pos (m : ℕ) : 0 < 2 * ((m : ℝ) + 2) ^ 2 - 1 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- `c²(n² − 1) ≤ 1`. -/
theorem cN_sq_le (m : ℕ) : cN m ^ 2 * (((m : ℝ) + 2) ^ 2 - 1) ≤ 1 := by
  have hpos := cN_den_pos m
  rw [cN, div_pow, div_mul_eq_mul_div, div_le_one (pow_pos hpos 2)]
  have e : (2 * ((m : ℝ) + 2) ^ 2 - 1) ^ 2 - (2 * ((m : ℝ) + 2)) ^ 2 * (((m : ℝ) + 2) ^ 2 - 1) =
      1 := by
    ring
  linarith

/-- `1/n < c`. -/
theorem cN_gt (m : ℕ) : 1 / ((m : ℝ) + 2) < cN m := by
  have hpos := cN_den_pos m
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [cN, div_lt_div_iff₀ (by positivity) hpos]
  nlinarith

/-- `F = [[s₁/n, c V(s)], [0, 0]]`. -/
noncomputable def fRowN (m : ℕ) : Fin 2 → Fin 2 → MvPolynomial (Fin (m + 2)) ℂ :=
  ![![MvPolynomial.C (1 / ((m + 2 : ℕ) : ℂ)) * X 0,
      MvPolynomial.C (cN m : ℂ) * (MvPolynomial.C ((((m + 2 : ℕ) : ℂ) - 1) / ((m + 2 : ℕ) : ℂ)) *
        X 0 * X 0 - MvPolynomial.C 2 * X 1)],
    ![0, 0]]

/-- `‖F(s) v‖ ≤ ‖v‖` on `Γ_n`, in coordinates. -/
theorem fRowN_form (m : ℕ) (hodd : Odd (m + 2)) {s : Fin (m + 2) → ℂ}
    (hs : s ∈ closedSymmetrizedPolydisc (m + 2)) (v : Fin 2 → ℂ) :
    ‖eval s (fRowN m 0 0) * v 0 + eval s (fRowN m 0 1) * v 1‖ ^ 2 +
      ‖eval s (fRowN m 1 0) * v 0 + eval s (fRowN m 1 1) * v 1‖ ^ 2 ≤
        1 ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
  have hR := rowgN hodd hs
  have e0 : eval s (fRowN m 0 0) * v 0 + eval s (fRowN m 0 1) * v 1 =
      (s 0 / ((m + 2 : ℕ) : ℂ)) * v 0 + ((cN m : ℂ) * varN m s) * v 1 := by
    simp only [fRowN, varN, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_sub, eval_C,
      eval_X]
    ring
  have e1 : eval s (fRowN m 1 0) * v 0 + eval s (fRowN m 1 1) * v 1 = 0 := by simp [fRowN]
  rw [e0, e1, norm_zero, zero_pow two_ne_zero, add_zero, one_pow, one_mul]
  have hcs := Tetra.norm_sq_add_le (s 0 / ((m + 2 : ℕ) : ℂ)) ((cN m : ℂ) * varN m s) (v 0) (v 1)
  have h2 : ‖(cN m : ℂ) * varN m s‖ ^ 2 = cN m ^ 2 * ‖varN m s‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h2] at hcs
  have hc2 : cN m ^ 2 * (((m + 2 : ℕ) : ℝ) ^ 2 - 1) ≤ 1 := by
    push_cast
    exact cN_sq_le m
  have hNpos : 0 < ((m + 2 : ℕ) : ℝ) ^ 2 - 1 := by
    push_cast
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hV0 : 0 ≤ ‖varN m s‖ ^ 2 := sq_nonneg _
  have h1a : 0 ≤ 1 - ‖s 0 / ((m + 2 : ℕ) : ℂ)‖ ^ 2 := by
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left hR (sq_nonneg (cN m))
  have h4 := mul_le_mul_of_nonneg_right hc2 h1a
  have hc : ‖s 0 / ((m + 2 : ℕ) : ℂ)‖ ^ 2 + cN m ^ 2 * ‖varN m s‖ ^ 2 ≤ 1 := by
    nlinarith
  exact hcs.trans (mul_le_of_le_one_left (by positivity) hc)

/-- `sup_{Γ_n} ‖F‖ ≤ 1`. -/
theorem norm_fRowN_le (m : ℕ) (hodd : Odd (m + 2)) {s : Fin (m + 2) → ℂ}
    (hs : s ∈ closedSymmetrizedPolydisc (m + 2)) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (Matrix.of fun i j => eval s (fRowN m i j) /
        eval s (1 : MvPolynomial (Fin (m + 2)) ℂ))‖ ≤ 1 := by
  suffices h : ‖(Matrix.of fun i j => eval s (fRowN m i j) /
      eval s (1 : MvPolynomial (Fin (m + 2)) ℂ))‖ ≤ 1 by
    rw [Matrix.l2_opNorm_def] at h
    exact h
  refine Tetra.norm_le_of_sq zero_le_one fun v => ?_
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using fRowN_form m hodd hs v

/-- `x = α/n`. -/
noncomputable def xN (m : ℕ) : ℝ := alphaN m / ((m : ℝ) + 2)

/-- `y = −2cβ`. -/
noncomputable def yN (m : ℕ) : ℝ := -2 * cN m * betaN m

/-- The blocks of `F(T)`: `[[(x, 0), (0, y)], [0, 0]]`. -/
noncomputable def mrowN (m : ℕ) : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 2) ℂ :=
  ![![!![(xN m : ℂ), 0], !![0, (yN m : ℂ)]], ![0, 0]]

theorem sum_pderiv_fRowN (m : ℕ) (i j : Fin 2) :
    ∑ k, eval 0 (pderiv k (fRowN m i j)) • rowAN m k = mrowN m i j := by
  rw [rowAN_combo]
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [fRowN, mrowN, xN, yN, Derivation.leibniz, pderiv_X] <;> ring

theorem eval_zero_fRowN (m : ℕ) (i j : Fin 2) : eval 0 (fRowN m i j) = 0 := by
  fin_cases i <;> fin_cases j <;> simp [fRowN]

theorem polyEval_fRowN (m : ℕ) (i j : Fin 2) :
    polyEval (rowParrottN (rowAN m)) (fRowN m i j) = Tetra.blkOp 0 (mrowN m i j) := by
  rw [polyEval_rowParrottN, sum_pderiv_fRowN, eval_zero_fRowN]

/-- `F(T)` on the test vector, first row: `x · x + y · y`. -/
theorem blkOp_pair_zeroN (m : ℕ) :
    Tetra.blkOp 0 (mrowN m 0 0) ((xN m : ℂ) • EuclideanSpace.single (Sum.inr 0) (1 : ℂ)) +
        Tetra.blkOp 0 (mrowN m 0 1) ((yN m : ℂ) • EuclideanSpace.single (Sum.inr 1) (1 : ℂ)) =
      ((xN m ^ 2 + yN m ^ 2 : ℝ) : ℂ) • EuclideanSpace.single (Sum.inl 0) (1 : ℂ) := by
  ext s
  rcases s with a | a
  all_goals fin_cases a
  all_goals simp [Tetra.blkOp, Tetra.blk, mrowN, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
    dotProduct, PiLp.single_apply]
  all_goals ring

/-- The second row of `F(T)` vanishes. -/
theorem blkOp_pair_oneN (m : ℕ) (y0 y1 : EuclideanSpace ℂ (Fin 1 ⊕ Fin 2)) :
    Tetra.blkOp 0 (mrowN m 1 0) y0 + Tetra.blkOp 0 (mrowN m 1 1) y1 = 0 := by
  simp [mrowN, Tetra.blkOp_zero_right]

/-- The test vector `ξ = (x e₂, y e₃)` of `H ⊕ H`. -/
noncomputable def testVecN (m : ℕ) : PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ (Fin 1 ⊕ Fin 2)) :=
  WithLp.toLp 2 ![(xN m : ℂ) • EuclideanSpace.single (Sum.inr 0) (1 : ℂ),
    (yN m : ℂ) • EuclideanSpace.single (Sum.inr 1) (1 : ℂ)]

theorem norm_sq_testVecN (m : ℕ) : ‖testVecN m‖ ^ 2 = xN m ^ 2 + yN m ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [testVecN, Fin.sum_univ_two, norm_smul]

theorem blockOp_testVecN_zero (m : ℕ) :
    (blockOp (fun i j => Tetra.blkOp 0 (mrowN m i j)) (testVecN m)).ofLp 0 =
      ((xN m ^ 2 + yN m ^ 2 : ℝ) : ℂ) • EuclideanSpace.single (Sum.inl 0) (1 : ℂ) := by
  rw [← blkOp_pair_zeroN]
  simp [blockOp, testVecN, Fin.sum_univ_two]

theorem blockOp_testVecN_one (m : ℕ) :
    (blockOp (fun i j => Tetra.blkOp 0 (mrowN m i j)) (testVecN m)).ofLp 1 = 0 := by
  rw [← blkOp_pair_oneN m ((xN m : ℂ) • EuclideanSpace.single (Sum.inr 0) (1 : ℂ))
    ((yN m : ℂ) • EuclideanSpace.single (Sum.inr 1) (1 : ℂ))]
  simp [blockOp, testVecN, Fin.sum_univ_two]

/-- `x² + y² > 1`: `α²/n² + 4β²/n² = 1` and `c > 1/n`. -/
theorem xy_gt (m : ℕ) : 1 < xN m ^ 2 + yN m ^ 2 := by
  have hD := (denN_pos m).ne'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : ((m : ℝ) + 2) ≠ 0 := by positivity
  have hid : (alphaN m / ((m : ℝ) + 2)) ^ 2 + (2 * betaN m / ((m : ℝ) + 2)) ^ 2 = 1 := by
    unfold alphaN betaN
    field_simp
    unfold denN
    ring
  have hβ : 0 < betaN m := by
    unfold betaN
    exact div_pos (by positivity) (denN_pos m)
  have h0 : 0 < 2 * betaN m / ((m : ℝ) + 2) := div_pos (by linarith) (by positivity)
  have h1 : 2 * betaN m / ((m : ℝ) + 2) < 2 * cN m * betaN m := by
    have := mul_lt_mul_of_pos_left (cN_gt m) (show 0 < 2 * betaN m by linarith)
    calc 2 * betaN m / ((m : ℝ) + 2) = 2 * betaN m * (1 / ((m : ℝ) + 2)) := by ring
      _ < 2 * betaN m * cN m := this
      _ = 2 * cN m * betaN m := by ring
  have h2 := pow_lt_pow_left₀ h1 h0.le two_ne_zero
  unfold xN yN
  nlinarith [hid, h2]

/-- **Not completely spectral**: for odd `n = m + 2`, `Γ_n` is not a complete spectral set for the row Parrott
tuple of `rowAN`. -/
theorem ncompN (m : ℕ) (hodd : Odd (m + 2)) :
    ¬ IsCompleteRationalSpectralSet (closedSymmetrizedPolydisc (m + 2))
      (rowParrottN (rowAN m)) := by
  intro h
  obtain ⟨-, hle⟩ := h 2 (fRowN m) (fun _ _ => 1) (fun _ _ _ _ => by simp)
  have key := hle 1 (fun z hz => norm_fRowN_le m hodd hz)
  simp only [Tetra.polyEval_one, Ring.inverse_one, mul_one, polyEval_fRowN] at key
  have hy : ‖blockOp (fun i j => Tetra.blkOp 0 (mrowN m i j)) (testVecN m)‖ ^ 2 =
      (xN m ^ 2 + yN m ^ 2) ^ 2 := by
    have hnn : ‖((xN m ^ 2 + yN m ^ 2 : ℝ) : ℂ)‖ = xN m ^ 2 + yN m ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, blockOp_testVecN_zero, blockOp_testVecN_one,
      norm_smul, hnn]
    simp
  have h1 := (blockOp (fun i j => Tetra.blkOp 0 (mrowN m i j))).le_opNorm (testVecN m)
  have h2 := h1.trans (mul_le_mul_of_nonneg_right key (norm_nonneg _))
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [mul_pow, norm_sq_testVecN, hy, one_pow, one_mul] at h3
  have hg := xy_gt m
  nlinarith

/-- **No normal `bΓ_n`-dilation** for odd `n = m + 2`. -/
theorem not_hasNormalDilationN (m : ℕ) (hodd : Odd (m + 2)) :
    ¬ HasNormalDilation.{0, v} (distinguishedBoundary (symmetrizedPolydisc (m + 2)))
      (rowParrottN (rowAN m)) := by
  rintro ⟨K, i1, i2, i3, W, N, ⟨hc, hn, hs⟩, hd⟩
  have hN : IsNormalTupleIn (closedSymmetrizedPolydisc (m + 2)) N :=
    ⟨hc, hn, hs.trans (distinguishedBoundary_subset_closedSymmetrizedPolydisc _)⟩
  set x0 : EuclideanSpace ℂ (Fin 1 ⊕ Fin 2) :=
    (xN m : ℂ) • EuclideanSpace.single (Sum.inr 0) (1 : ℂ) with hx0
  set x1 : EuclideanSpace ℂ (Fin 1 ⊕ Fin 2) :=
    (yN m : ℂ) • EuclideanSpace.single (Sum.inr 1) (1 : ℂ) with hx1
  have hbb := Tridisc.block_bound hN (fRowN m) (C := 1)
    (fun z hz v => fRowN_form m hodd hz v) (W x0) (W x1)
  have hW : ∀ u : K, ‖ContinuousLinearMap.adjoint W.toContinuousLinearMap u‖ ≤ ‖u‖ := fun u => by
    refine ((ContinuousLinearMap.adjoint W.toContinuousLinearMap).le_opNorm u).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) W.norm_toContinuousLinearMap_le
  have e1 : ContinuousLinearMap.adjoint W.toContinuousLinearMap
      (polyEval N (fRowN m 0 0) (W x0) + polyEval N (fRowN m 0 1) (W x1)) =
      ((xN m ^ 2 + yN m ^ 2 : ℝ) : ℂ) • EuclideanSpace.single (Sum.inl 0) (1 : ℂ) := by
    rw [map_add, ← Tridisc.polyEval_of_dilates W hd, ← Tridisc.polyEval_of_dilates W hd,
      polyEval_fRowN, polyEval_fRowN, hx0, hx1, blkOp_pair_zeroN]
  have hr : ‖((xN m ^ 2 + yN m ^ 2 : ℝ) : ℂ) •
      EuclideanSpace.single (Sum.inl 0 : Fin 1 ⊕ Fin 2) (1 : ℂ)‖ ≤
        ‖polyEval N (fRowN m 0 0) (W x0) + polyEval N (fRowN m 0 1) (W x1)‖ := by
    rw [← e1]
    exact hW _
  have hnr : ‖((xN m ^ 2 + yN m ^ 2 : ℝ) : ℂ) •
      EuclideanSpace.single (Sum.inl 0 : Fin 1 ⊕ Fin 2) (1 : ℂ)‖ = xN m ^ 2 + yN m ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp
  have hx : ‖W x0‖ ^ 2 + ‖W x1‖ ^ 2 = xN m ^ 2 + yN m ^ 2 := by
    rw [W.norm_map, W.norm_map, hx0, hx1]
    simp [norm_smul]
  rw [hx] at hbb
  rw [hnr] at hr
  have r0 := pow_le_pow_left₀ (by positivity) hr 2
  have hA1 := sq_nonneg ‖polyEval N (fRowN m 1 0) (W x0) + polyEval N (fRowN m 1 1) (W x1)‖
  have hg := xy_gt m
  nlinarith

end TridiscTetrablockParrott.GammaN

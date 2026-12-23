import TridiscTetrablockParrott.RowThree.RowBound
import TridiscTetrablockParrott.RowThree.Spectral
import TridiscTetrablockParrott.Tetra.YesComplete

/-!
# The closed symmetrized tridisc is not a complete spectral set for the size-three triple

The `2 × 2` polynomial matrix
`F = [[s₁ / 3, (4/17) s₁² − (12/17) s₂], [0, 0]]` (`fRow3`) satisfies on `Γ₃`
`‖F(s) v‖² ≤ (|s₁|²/9 + (16/289) |s₁² − 3 s₂|²) ‖v‖² ≤ ‖v‖²` (Cauchy-Schwarz, `16/289 ≤ 1/18`
and `rowg`), so `sup_{Γ₃} ‖F‖ ≤ 1`. Its value at the row Parrott triple of `rowA` is
`[[blkOp 0 (3/5, 0), blkOp 0 (0, −72/85)], [0, 0]]` (first jets `(1/3, 0, 0)` and
`(0, −12/17, 0)`, `F(0) = 0`), and on `ξ = (51 e₂, −72 e₃)` of `H ⊕ H`, `H = ℂ¹ ⊕ ℂ²`, it gives
`F(T) ξ = ((1557/17) e₁, 0)` with `‖ξ‖² = 7785`; `(1557/17)² > 7785`, so `‖F(T)‖ > 1`.
-/

set_option autoImplicit false

open MvPolynomial
open scoped Matrix.Norms.L2Operator

namespace TridiscTetrablockParrott.RowThree

/-- `F = [[s₁ / 3, (4/17) s₁² − (12/17) s₂], [0, 0]]`. -/
noncomputable def fRow3 : Fin 2 → Fin 2 → MvPolynomial (Fin 3) ℂ :=
  ![![C (1 / 3) * X 0, C (4 / 17) * X 0 * X 0 - C (12 / 17) * X 1], ![0, 0]]

/-- `‖F(s) v‖ ≤ ‖v‖` on `Γ₃`, in coordinates. -/
theorem fRow3_form {s : Fin 3 → ℂ} (hs : s ∈ closedSymmetrizedTridisc) (v : Fin 2 → ℂ) :
    ‖eval s (fRow3 0 0) * v 0 + eval s (fRow3 0 1) * v 1‖ ^ 2 +
      ‖eval s (fRow3 1 0) * v 0 + eval s (fRow3 1 1) * v 1‖ ^ 2 ≤
        1 ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
  have hR := rowg hs
  have e0 : eval s (fRow3 0 0) * v 0 + eval s (fRow3 0 1) * v 1 =
      (1 / 3 * s 0) * v 0 + (4 / 17 * (s 0 ^ 2 - 3 * s 1)) * v 1 := by
    simp only [fRow3, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_sub, eval_C,
      eval_X]
    ring
  have e1 : eval s (fRow3 1 0) * v 0 + eval s (fRow3 1 1) * v 1 = 0 := by simp [fRow3]
  rw [e0, e1, norm_zero, zero_pow two_ne_zero, add_zero, one_pow, one_mul]
  have hcs := Tetra.norm_sq_add_le (1 / 3 * s 0) (4 / 17 * (s 0 ^ 2 - 3 * s 1)) (v 0) (v 1)
  have h1 : ‖(1 / 3 : ℂ) * s 0‖ ^ 2 = ‖s 0‖ ^ 2 / 9 := by
    rw [norm_mul, mul_pow, norm_div, norm_one, Complex.norm_ofNat]
    ring
  have h2 : ‖(4 / 17 : ℂ) * (s 0 ^ 2 - 3 * s 1)‖ ^ 2 = 16 / 289 * ‖s 0 ^ 2 - 3 * s 1‖ ^ 2 := by
    rw [norm_mul, mul_pow, norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
    norm_num
  rw [h1, h2] at hcs
  have hc : ‖s 0‖ ^ 2 / 9 + 16 / 289 * ‖s 0 ^ 2 - 3 * s 1‖ ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ‖s 0 ^ 2 - 3 * s 1‖]
  exact hcs.trans (mul_le_of_le_one_left (by positivity) hc)

/-- `sup_{Γ₃} ‖F‖ ≤ 1`. -/
theorem norm_fRow3_le {s : Fin 3 → ℂ} (hs : s ∈ closedSymmetrizedTridisc) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (Matrix.of fun i j => MvPolynomial.eval s (fRow3 i j) /
        MvPolynomial.eval s (1 : MvPolynomial (Fin 3) ℂ))‖ ≤ 1 := by
  suffices h : ‖(Matrix.of fun i j => MvPolynomial.eval s (fRow3 i j) /
      MvPolynomial.eval s (1 : MvPolynomial (Fin 3) ℂ))‖ ≤ 1 by
    rw [Matrix.l2_opNorm_def] at h; exact h
  refine Tetra.norm_le_of_sq zero_le_one fun v => ?_
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using fRow3_form hs v

/-- The blocks of `F(T)`: `[[(3/5, 0), (0, −72/85)], [0, 0]]`. -/
noncomputable def mrow3 : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 2) ℂ :=
  ![![!![3 / 5, 0], !![0, -72 / 85]], ![0, 0]]

theorem sum_pderiv_fRow3 (i j : Fin 2) :
    ∑ k, MvPolynomial.eval 0 (pderiv k (fRow3 i j)) • rowA k = mrow3 i j := by
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [fRow3, mrow3, rowA, Fin.sum_univ_three, Derivation.leibniz, pderiv_X,
      Pi.single_apply] <;> norm_num

theorem eval_zero_fRow3 (i j : Fin 2) : MvPolynomial.eval 0 (fRow3 i j) = 0 := by
  fin_cases i <;> fin_cases j <;> simp [fRow3]

theorem polyEval_fRow3 (i j : Fin 2) :
    polyEval (Tetra.rowParrottTriple rowA) (fRow3 i j) = Tetra.blkOp 0 (mrow3 i j) := by
  rw [Tetra.polyEval_rowParrottTriple, sum_pderiv_fRow3, eval_zero_fRow3]

/-- `F(T)` on the test vector, first row: `(3/5) · 51 + (−72/85)(−72) = 1557/17`. -/
theorem blkOp_pair_zero3 :
    Tetra.blkOp 0 (mrow3 0 0) ((51 : ℂ) • EuclideanSpace.single (Sum.inr 0) (1 : ℂ)) +
        Tetra.blkOp 0 (mrow3 0 1) ((-72 : ℂ) • EuclideanSpace.single (Sum.inr 1) (1 : ℂ)) =
      (1557 / 17 : ℂ) • EuclideanSpace.single (Sum.inl 0) (1 : ℂ) := by
  ext s
  rcases s with a | a
  all_goals fin_cases a
  all_goals simp [Tetra.blkOp, Tetra.blk, mrow3, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
    dotProduct, PiLp.single_apply]
  all_goals norm_num

/-- The second row of `F(T)` vanishes. -/
theorem blkOp_pair_one3 (y0 y1 : EuclideanSpace ℂ (Fin 1 ⊕ Fin 2)) :
    Tetra.blkOp 0 (mrow3 1 0) y0 + Tetra.blkOp 0 (mrow3 1 1) y1 = 0 := by
  simp [mrow3, Tetra.blkOp_zero_right]

/-- The test vector `ξ = (51 e₂, −72 e₃)` of `H ⊕ H`. -/
noncomputable def testVec3 : PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ (Fin 1 ⊕ Fin 2)) :=
  WithLp.toLp 2 ![(51 : ℂ) • EuclideanSpace.single (Sum.inr 0) (1 : ℂ),
    (-72 : ℂ) • EuclideanSpace.single (Sum.inr 1) (1 : ℂ)]

theorem norm_sq_testVec3 : ‖testVec3‖ ^ 2 = 7785 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [testVec3, Fin.sum_univ_two, norm_smul]
  norm_num

theorem blockOp_testVec3_zero :
    (blockOp (fun i j => Tetra.blkOp 0 (mrow3 i j)) testVec3).ofLp 0 =
      (1557 / 17 : ℂ) • EuclideanSpace.single (Sum.inl 0) (1 : ℂ) := by
  rw [← blkOp_pair_zero3]
  simp [blockOp, testVec3, Fin.sum_univ_two]

theorem blockOp_testVec3_one :
    (blockOp (fun i j => Tetra.blkOp 0 (mrow3 i j)) testVec3).ofLp 1 = 0 := by
  rw [← blkOp_pair_one3 ((51 : ℂ) • EuclideanSpace.single (Sum.inr 0) (1 : ℂ))
    ((-72 : ℂ) • EuclideanSpace.single (Sum.inr 1) (1 : ℂ))]
  simp [blockOp, testVec3, Fin.sum_univ_two]

/-- **No complete spectral set**: `Γ₃` is not a complete spectral set for the row Parrott triple of `rowA`:
`‖F(T)‖² ≥ (1557/17)² / 7785 = 7785/7225 > 1 ≥ sup_{Γ₃} ‖F‖²`. -/
theorem ncomp3 :
    ¬ IsCompleteRationalSpectralSet closedSymmetrizedTridisc (Tetra.rowParrottTriple rowA) := by
  intro h
  obtain ⟨-, hle⟩ := h 2 fRow3 (fun _ _ => 1) (fun _ _ _ _ => by simp)
  have key := hle 1 (fun z hz => norm_fRow3_le hz)
  simp only [Tetra.polyEval_one, Ring.inverse_one, mul_one, polyEval_fRow3] at key
  have hy : ‖blockOp (fun i j => Tetra.blkOp 0 (mrow3 i j)) testVec3‖ ^ 2 = (1557 / 17) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, blockOp_testVec3_zero, blockOp_testVec3_one]
    simp [norm_smul]
  have h1 := (blockOp (fun i j => Tetra.blkOp 0 (mrow3 i j))).le_opNorm testVec3
  have h2 := h1.trans (mul_le_mul_of_nonneg_right key (norm_nonneg _))
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [mul_pow, norm_sq_testVec3, hy] at h3
  norm_num at h3

end TridiscTetrablockParrott.RowThree

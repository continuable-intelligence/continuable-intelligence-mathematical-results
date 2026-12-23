import TridiscTetrablockParrott.Tetra.YesBound

/-!
# The closed tetrablock is not a complete spectral set for the row witness

With `t = 3/5`, `p = 4/5` (`p² = 1 - t²`), `D = 1 + t x₁`, `N = x₃ + t x₂ - p² x₁x₂` and the
geometric polynomial `S_n = ∑_{k < n} (-t x₁)^k` (`S_n D = 1 - (-t x₁)^n`), the `2 × 2` matrix
polynomial `P_n = [[p x₁ D S_n, N S_n], [0, 0]]` satisfies on the closed tetrablock `‖P_n(x) v‖² ≤
|S_n|² (p²|x₁|²|D|² + |N|²) ‖v‖² ≤ |S_n D|² ‖v‖² ≤ (1 + tⁿ)² ‖v‖²` (Cauchy-Schwarz and junction J,
`row_bound`). Its first jets at the origin are `DP₀₀(0) = (p, 0, 0)`, `DP₀₁(0) = (0, t, 1)`, so at
the row Parrott triple of the witness `P_n(T) = [[blkOp 0 (p a₁), blkOp 0 (t a₂ + a₃)], [0, 0]]`,
and on the test vector `ξ = (16 e₃, 21 e₂)` of `H ⊕ H`, `H = ℂ¹ ⊕ ℂ²`, it gives `P_n(T) ξ =
((697/25) e₁, 0)` with `‖ξ‖² = 697`: `‖P_n(T)‖² ≥ 697/625`. The order `n` comes from
`exists_pow_lt_of_lt_one` with `tⁿ < 1/20`, so that `(1 + tⁿ)² < (21/20)² < 697/625`.
-/

set_option autoImplicit false

open Set MvPolynomial
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace TridiscTetrablockParrott.Tetra

/-- `t = 3/5`. -/
noncomputable def tR : ℂ := ((3 / 5 : ℝ) : ℂ)

/-- `S_n = ∑_{k < n} (-t x₁)^k`. -/
noncomputable def sRow (n : ℕ) : MvPolynomial (Fin 3) ℂ :=
  ∑ k ∈ Finset.range n, (C (-tR) * X 0) ^ k

/-- `p x₁ D = (4/5) x₁ (1 + t x₁)`. -/
noncomputable def fRow : MvPolynomial (Fin 3) ℂ := C ((4 / 5 : ℝ) : ℂ) * X 0 * (1 + C tR * X 0)

/-- `N = x₃ + t x₂ - (1 - t²) x₁ x₂`. -/
noncomputable def nRow : MvPolynomial (Fin 3) ℂ :=
  X 2 + C tR * X 1 - C ((1 - (3 / 5) ^ 2 : ℝ) : ℂ) * X 0 * X 1

/-- `P_n = [[p x₁ D S_n, N S_n], [0, 0]]`. -/
noncomputable def pRow (n : ℕ) : Fin 2 → Fin 2 → MvPolynomial (Fin 3) ℂ :=
  ![![fRow * sRow n, nRow * sRow n], ![0, 0]]

/-- The bound `1 + tⁿ` of `P_n` on the closed tetrablock. -/
noncomputable def boundRow (n : ℕ) : ℝ := 1 + (3 / 5) ^ n

/-- `S_n D = 1 - (-t x₁)^n`. -/
theorem eval_sRow_mul (n : ℕ) (z : Fin 3 → ℂ) :
    eval z (sRow n) * (1 + ((3 / 5 : ℝ) : ℂ) * z 0) = 1 - (-((3 / 5 : ℝ) : ℂ) * z 0) ^ n := by
  have h := geom_sum_mul_neg (-((3 / 5 : ℝ) : ℂ) * z 0) n
  simp only [sRow, tR, map_sum, map_pow, map_mul, eval_C, eval_X]
  rw [← h]
  ring

/-- `‖P_n(x) v‖ ≤ (1 + tⁿ) ‖v‖` on the closed tetrablock, in coordinates. -/
theorem pRow_form (n : ℕ) {z : Fin 3 → ℂ} (hz : z ∈ closure tetrablock) (v : Fin 2 → ℂ) :
    ‖eval z (pRow n 0 0) * v 0 + eval z (pRow n 0 1) * v 1‖ ^ 2 +
      ‖eval z (pRow n 1 0) * v 0 + eval z (pRow n 1 1) * v 1‖ ^ 2 ≤
        boundRow n ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
  have hJ := row_bound hz (t := 3 / 5) (by norm_num) (by norm_num)
  have hS := eval_sRow_mul n z
  set S := eval z (sRow n) with hSdef
  set D : ℂ := 1 + ((3 / 5 : ℝ) : ℂ) * z 0 with hD
  set Nz : ℂ := z 2 + ((3 / 5 : ℝ) : ℂ) * z 1 - ((1 - (3 / 5) ^ 2 : ℝ) : ℂ) * z 0 * z 1 with hN
  have e0 : eval z (pRow n 0 0) * v 0 + eval z (pRow n 0 1) * v 1 =
      S * ((((4 / 5 : ℝ) : ℂ) * z 0 * D) * v 0 + Nz * v 1) := by
    simp only [pRow, fRow, nRow, tR, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_add,
      map_sub, map_one, eval_C, eval_X, hSdef, hD, hN]
    ring
  have e1 : eval z (pRow n 1 0) * v 0 + eval z (pRow n 1 1) * v 1 = 0 := by simp [pRow]
  rw [e0, e1, norm_zero, norm_mul, mul_pow]
  have hcs := norm_sq_add_le (((4 / 5 : ℝ) : ℂ) * z 0 * D) Nz (v 0) (v 1)
  have hf : ‖((4 / 5 : ℝ) : ℂ) * z 0 * D‖ ^ 2 = (1 - (3 / 5) ^ 2) * ‖z 0‖ ^ 2 * ‖D‖ ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    ring
  have h1 : ‖((4 / 5 : ℝ) : ℂ) * z 0 * D‖ ^ 2 + ‖Nz‖ ^ 2 ≤ ‖D‖ ^ 2 := by
    rw [hf]; exact hJ
  have hz0 : ‖z 0‖ ≤ 1 := (closure_bounds hz).2.1
  have hSD : ‖S‖ * ‖D‖ ≤ boundRow n := by
    rw [← norm_mul, hS]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5), boundRow]
    gcongr
    exact mul_le_of_le_one_right (by norm_num) hz0
  have h2 : ‖S‖ ^ 2 * ‖D‖ ^ 2 ≤ boundRow n ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hSD 2
  have hv : 0 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by positivity
  calc ‖S‖ ^ 2 * ‖((4 / 5 : ℝ) : ℂ) * z 0 * D * v 0 + Nz * v 1‖ ^ 2 + 0 ^ 2
      ≤ ‖S‖ ^ 2 * ((‖((4 / 5 : ℝ) : ℂ) * z 0 * D‖ ^ 2 + ‖Nz‖ ^ 2) *
          (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)) := by
        rw [zero_pow two_ne_zero, add_zero]
        exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ ≤ ‖S‖ ^ 2 * (‖D‖ ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)) := by gcongr
    _ = (‖S‖ ^ 2 * ‖D‖ ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by ring
    _ ≤ boundRow n ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by gcongr

/-- `sup_Ē ‖P_n‖ ≤ 1 + tⁿ`. -/
theorem norm_pRow_le (n : ℕ) {z : Fin 3 → ℂ} (hz : z ∈ closure tetrablock) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (Matrix.of fun i j => MvPolynomial.eval z (pRow n i j) /
        MvPolynomial.eval z (1 : MvPolynomial (Fin 3) ℂ))‖ ≤ boundRow n := by
  suffices h : ‖(Matrix.of fun i j => MvPolynomial.eval z (pRow n i j) /
      MvPolynomial.eval z (1 : MvPolynomial (Fin 3) ℂ))‖ ≤ boundRow n by
    rw [Matrix.l2_opNorm_def] at h; exact h
  have hB : 0 ≤ boundRow n := by unfold boundRow; positivity
  refine norm_le_of_sq hB fun v => ?_
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using pRow_form n hz v

theorem eval_pderiv_mul_zero (k : Fin 3) (a b : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.eval 0 (pderiv k (a * b)) =
      MvPolynomial.eval 0 (pderiv k a) * MvPolynomial.eval 0 b +
        MvPolynomial.eval 0 a * MvPolynomial.eval 0 (pderiv k b) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

theorem eval_zero_sRow {n : ℕ} (hn : n ≠ 0) : MvPolynomial.eval 0 (sRow n) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp [sRow, Finset.sum_range_succ']

theorem eval_zero_fRow : MvPolynomial.eval 0 fRow = 0 := by simp [fRow]

theorem eval_zero_nRow : MvPolynomial.eval 0 nRow = 0 := by simp [nRow]

/-- The blocks of `P_n(T)`: `[[p a₁, t a₂ + a₃], [0, 0]]`, i.e. `DP₀₀(0) = (p, 0, 0)` and
`DP₀₁(0) = (0, t, 1)`. -/
noncomputable def mrow : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 2) ℂ :=
  ![![((4 / 5 : ℝ) : ℂ) • witnessRow 0, tR • witnessRow 1 + witnessRow 2], ![0, 0]]

theorem sum_pderiv_pRow {n : ℕ} (hn : n ≠ 0) (i j : Fin 2) :
    ∑ k, MvPolynomial.eval 0 (pderiv k (pRow n i j)) • witnessRow k = mrow i j := by
  fin_cases i <;> fin_cases j
  · simp only [pRow, Fin.zero_eta, Matrix.cons_val_zero, eval_pderiv_mul_zero, eval_zero_fRow,
      eval_zero_sRow hn, mul_one, zero_mul, add_zero]
    simp [fRow, mrow, Fin.sum_univ_three, Derivation.leibniz, pderiv_X, Pi.single_apply]
  · simp only [pRow, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      eval_pderiv_mul_zero, eval_zero_nRow, eval_zero_sRow hn, mul_one, zero_mul, add_zero]
    simp [nRow, mrow, Fin.sum_univ_three, Derivation.leibniz, pderiv_X, Pi.single_apply]
  · simp [pRow, mrow]
  · simp [pRow, mrow]

theorem eval_zero_pRow (n : ℕ) (i j : Fin 2) : MvPolynomial.eval 0 (pRow n i j) = 0 := by
  fin_cases i <;> fin_cases j
  · simp only [pRow, Fin.zero_eta, Matrix.cons_val_zero, map_mul, eval_zero_fRow, zero_mul]
  · simp only [pRow, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul,
      eval_zero_nRow, zero_mul]
  · simp [pRow]
  · simp [pRow]

theorem polyEval_pRow {n : ℕ} (hn : n ≠ 0) (i j : Fin 2) :
    polyEval (rowParrottTriple witnessRow) (pRow n i j) = blkOp 0 (mrow i j) := by
  rw [polyEval_rowParrottTriple, sum_pderiv_pRow hn, eval_zero_pRow]

/-- `P_n(T)` on the test vector, first row: `p a₁ (16 e₃) + (t a₂ + a₃)(21 e₂) = (697/25) e₁`. -/
theorem blkOp_pair_zero :
    blkOp 0 (mrow 0 0) ((16 : ℂ) • EuclideanSpace.single (Sum.inr 1) (1 : ℂ)) +
        blkOp 0 (mrow 0 1) ((21 : ℂ) • EuclideanSpace.single (Sum.inr 0) (1 : ℂ)) =
      (697 / 25 : ℂ) • EuclideanSpace.single (Sum.inl 0) (1 : ℂ) := by
  ext s
  rcases s with a | a
  all_goals fin_cases a
  all_goals simp [blkOp, blk, mrow, witnessRow, tR, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
    dotProduct, PiLp.single_apply]
  all_goals norm_num

/-- The second row of `P_n(T)` vanishes. -/
theorem blkOp_pair_one (y0 y1 : EuclideanSpace ℂ (Fin 1 ⊕ Fin 2)) :
    blkOp 0 (mrow 1 0) y0 + blkOp 0 (mrow 1 1) y1 = 0 := by
  simp [mrow, blkOp_zero_right]

/-- The test vector `ξ = (16 e₃, 21 e₂)` of `H ⊕ H`. -/
noncomputable def testVec : PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ (Fin 1 ⊕ Fin 2)) :=
  WithLp.toLp 2 ![(16 : ℂ) • EuclideanSpace.single (Sum.inr 1) (1 : ℂ),
    (21 : ℂ) • EuclideanSpace.single (Sum.inr 0) (1 : ℂ)]

theorem norm_sq_testVec : ‖testVec‖ ^ 2 = 697 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [testVec, Fin.sum_univ_two, norm_smul]
  norm_num

theorem blockOp_testVec_zero :
    (blockOp (fun i j => blkOp 0 (mrow i j)) testVec).ofLp 0 =
      (697 / 25 : ℂ) • EuclideanSpace.single (Sum.inl 0) (1 : ℂ) := by
  rw [← blkOp_pair_zero]
  simp [blockOp, testVec, Fin.sum_univ_two]

theorem blockOp_testVec_one :
    (blockOp (fun i j => blkOp 0 (mrow i j)) testVec).ofLp 1 = 0 := by
  rw [← blkOp_pair_one ((16 : ℂ) • EuclideanSpace.single (Sum.inr 1) (1 : ℂ))
    ((21 : ℂ) • EuclideanSpace.single (Sum.inr 0) (1 : ℂ))]
  simp [blockOp, testVec, Fin.sum_univ_two]

/-- The order `n`, from `tⁿ → 0`: `n ≠ 0` and `1 + tⁿ < 21/20`. -/
theorem exists_order : ∃ n : ℕ, n ≠ 0 ∧ boundRow n < 21 / 20 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 20)
    (by norm_num : (3 / 5 : ℝ) < 1)
  refine ⟨n, ?_, ?_⟩
  · rintro rfl
    norm_num at hn
  · unfold boundRow
    linarith

/-- The contradiction: `(697/25)² ≤ B² · 697` is impossible for `0 ≤ B < 21/20`. -/
theorem not_test_le {B : ℝ} (hB0 : 0 ≤ B) (hB : B < 21 / 20) :
    ¬ (697 / 25 : ℝ) ^ 2 ≤ B ^ 2 * 697 := by
  intro h
  have h2 : B ^ 2 < (21 / 20) ^ 2 := pow_lt_pow_left₀ hB hB0 two_ne_zero
  nlinarith

/-- **The complete spectral clause fails** for the row witness:
`‖P_n(T)‖² ≥ 697/625 > (1 + tⁿ)² ≥ sup_Ē ‖P_n‖²`. -/
theorem not_isCompleteRationalSpectralSet_witness :
    ¬ IsCompleteRationalSpectralSet (closure tetrablock) (rowParrottTriple witnessRow) := by
  intro h
  obtain ⟨n, hn0, hlt⟩ := exists_order
  obtain ⟨-, hle⟩ := h 2 (pRow n) (fun _ _ => 1) (fun _ _ _ _ => by simp)
  have key := hle (boundRow n) (fun z hz => norm_pRow_le n hz)
  simp only [polyEval_one, Ring.inverse_one, mul_one, polyEval_pRow hn0] at key
  have hy : ‖blockOp (fun i j => blkOp 0 (mrow i j)) testVec‖ ^ 2 = (697 / 25) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, blockOp_testVec_zero, blockOp_testVec_one]
    simp [norm_smul]
  have h1 := (blockOp (fun i j => blkOp 0 (mrow i j))).le_opNorm testVec
  have h2 := h1.trans (mul_le_mul_of_nonneg_right key (norm_nonneg _))
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [mul_pow, norm_sq_testVec, hy] at h3
  have hB0 : 0 ≤ boundRow n := by unfold boundRow; positivity
  exact not_test_le hB0 hlt h3

end TridiscTetrablockParrott.Tetra

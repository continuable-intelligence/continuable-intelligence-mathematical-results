import TetrablockParrott.YesBound

/-!
# The closed tetrablock is not a complete spectral set for the witness

The `2 × 2` matrix polynomial `P = N S`, `N = (ρ x₃ + L)(I - ρ L)`, `S = 1 + y + y² + y³`,
`y = ρ² x₁ x₂`, `ρ = 3/4`, equals `F_ρ (1 - y⁴)`. On the closed tetrablock
`‖P(x) v‖² = |S|² ‖(ρ x₃ + L) u‖² ≤ |S|² ‖(I + ρ L) u‖² = |1 - y⁴|² ‖v‖²` with `u = (I - ρ L) v`, so
`sup_Ē ‖P‖ ≤ 1 + ρ⁸`. At the Parrott triple of the witness, `P(T)` has norm at least
`3/4 + ρ/2 = 9/8 > 1 + ρ⁸`, by the vector `(e₂ ⊕ ... )`: the second summands `e₁`, `e₂` of the two
copies of `ℂ² ⊕ ℂ²`.
-/

set_option autoImplicit false

open Set MvPolynomial
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace TetrablockParrott

/-- `ρ = 3/4`. -/
noncomputable def rho : ℂ := ((3 / 4 : ℝ) : ℂ)

/-- `y = ρ² x₁ x₂`. -/
noncomputable def yPoly : MvPolynomial (Fin 3) ℂ := C (rho ^ 2) * X 0 * X 1

/-- `S = 1 + y + y² + y³`. -/
noncomputable def sPoly : MvPolynomial (Fin 3) ℂ := 1 + yPoly + yPoly ^ 2 + yPoly ^ 3

/-- `N = (ρ x₃ I + L)(I - ρ L) = [[ρ(x₃ - x₁x₂), x₁(1 - ρ²x₃)], [x₂(1 - ρ²x₃), ρ(x₃ - x₁x₂)]]`. -/
noncomputable def nPoly : Fin 2 → Fin 2 → MvPolynomial (Fin 3) ℂ :=
  ![![C rho * (X 2 - X 0 * X 1), X 0 * (1 - C (rho ^ 2) * X 2)],
    ![X 1 * (1 - C (rho ^ 2) * X 2), C rho * (X 2 - X 0 * X 1)]]

/-- `P = N S`. -/
noncomputable def pPoly (i j : Fin 2) : MvPolynomial (Fin 3) ℂ := nPoly i j * sPoly

/-- The bound on the closed tetrablock. -/
noncomputable def boundP : ℝ := 1 + (9 / 16) ^ 4

/-- **Node F2.** `sup_Ē ‖P‖ ≤ 1 + ρ⁸`. -/
theorem norm_pPoly_le {z : Fin 3 → ℂ} (hz : z ∈ closure tetrablock) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (Matrix.of fun i j => MvPolynomial.eval z (pPoly i j) /
        MvPolynomial.eval z (1 : MvPolynomial (Fin 3) ℂ))‖ ≤ boundP := by
  suffices h : ‖(Matrix.of fun i j => MvPolynomial.eval z (pPoly i j) /
      MvPolynomial.eval z (1 : MvPolynomial (Fin 3) ℂ))‖ ≤ boundP by
    rw [Matrix.l2_opNorm_def] at h; exact h
  have hB : 0 ≤ boundP := by unfold boundP; positivity
  refine norm_le_of_sq hB fun v => ?_
  obtain ⟨hp, hq⟩ := norm_le_one_of_mem_closure hz
  set r : ℂ := ((3 / 4 : ℝ) : ℂ)
  set y : ℂ := r ^ 2 * z 0 * z 1
  set S : ℂ := 1 + y + y ^ 2 + y ^ 3
  set u0 : ℂ := v 0 - r * z 0 * v 1
  set u1 : ℂ := v 1 - r * z 1 * v 0
  have e0 : (Matrix.mulVec (Matrix.of fun i j => MvPolynomial.eval z (pPoly i j) /
      MvPolynomial.eval z (1 : MvPolynomial (Fin 3) ℂ)) v) 0 = S * (r * z 2 * u0 + z 0 * u1) := by
    simp [pPoly, nPoly, sPoly, yPoly, rho, Matrix.mulVec, dotProduct, Fin.sum_univ_two, S, y, u0,
      u1, r]
    ring
  have e1 : (Matrix.mulVec (Matrix.of fun i j => MvPolynomial.eval z (pPoly i j) /
      MvPolynomial.eval z (1 : MvPolynomial (Fin 3) ℂ)) v) 1 = S * (z 1 * u0 + r * z 2 * u1) := by
    simp [pPoly, nPoly, sPoly, yPoly, rho, Matrix.mulVec, dotProduct, Fin.sum_univ_two, S, y, u0,
      u1, r]
    ring
  rw [e0, e1, norm_mul, norm_mul, mul_pow, mul_pow]
  have g := gram_le hz u0 u1
  have d0 : u0 + r * z 0 * u1 = (1 - y) * v 0 := by simp only [u0, u1, y]; ring
  have d1 : r * z 1 * u0 + u1 = (1 - y) * v 1 := by simp only [u0, u1, y]; ring
  rw [d0, d1, norm_mul, norm_mul, mul_pow, mul_pow] at g
  have hSy : S * (1 - y) = 1 - y ^ 4 := by simp only [S]; ring
  have hy : ‖y‖ ≤ 9 / 16 := by
    simp only [y, r, norm_mul, norm_pow, Complex.norm_real]
    have : ‖(3 / 4 : ℝ)‖ = 3 / 4 := by norm_num
    rw [this]
    have := mul_le_one₀ hp (norm_nonneg _) hq
    nlinarith [norm_nonneg (z 0), norm_nonneg (z 1)]
  have h14 : ‖1 - y ^ 4‖ ≤ boundP := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow]
    unfold boundP
    gcongr
  have hS : ‖S‖ ^ 2 * ‖1 - y‖ ^ 2 ≤ boundP ^ 2 := by
    rw [← mul_pow, ← norm_mul, hSy]
    exact pow_le_pow_left₀ (norm_nonneg _) h14 2
  have hS0 : 0 ≤ ‖S‖ ^ 2 := sq_nonneg _
  calc ‖S‖ ^ 2 * ‖r * z 2 * u0 + z 0 * u1‖ ^ 2 + ‖S‖ ^ 2 * ‖z 1 * u0 + r * z 2 * u1‖ ^ 2
      ≤ ‖S‖ ^ 2 * (‖1 - y‖ ^ 2 * ‖v 0‖ ^ 2 + ‖1 - y‖ ^ 2 * ‖v 1‖ ^ 2) := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left g hS0
    _ = (‖S‖ ^ 2 * ‖1 - y‖ ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by ring
    _ ≤ boundP ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by gcongr

theorem eval_pderiv_mul_zero (k : Fin 3) (a b : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.eval 0 (pderiv k (a * b)) =
      MvPolynomial.eval 0 (pderiv k a) * MvPolynomial.eval 0 b +
        MvPolynomial.eval 0 a * MvPolynomial.eval 0 (pderiv k b) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

theorem eval_zero_nPoly (i j : Fin 2) : MvPolynomial.eval 0 (nPoly i j) = 0 := by
  fin_cases i <;> fin_cases j <;> simp [nPoly]

theorem eval_zero_sPoly : MvPolynomial.eval 0 sPoly = 1 := by simp [sPoly, yPoly]

/-- The blocks of `P(T)`: `[[ρ A₃, A₁], [A₂, ρ A₃]]`, i.e. `DP(0) = (B₁, B₂, ρ B₃)`. -/
noncomputable def mblk : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![![rho • witnessA 2, witnessA 0], ![witnessA 1, rho • witnessA 2]]

theorem sum_pderiv_pPoly (i j : Fin 2) :
    ∑ k, MvPolynomial.eval 0 (pderiv k (pPoly i j)) • witnessA k = mblk i j := by
  simp only [pPoly, eval_pderiv_mul_zero, eval_zero_nPoly, eval_zero_sPoly, mul_one, zero_mul,
    add_zero]
  fin_cases i <;> fin_cases j <;>
    simp [nPoly, mblk, Fin.sum_univ_three, Derivation.leibniz, pderiv_X, Pi.single_apply]

theorem polyEval_pPoly (i j : Fin 2) :
    polyEval (parrottTriple witnessA) (pPoly i j) *
        Ring.inverse (polyEval (parrottTriple witnessA) (1 : MvPolynomial (Fin 3) ℂ)) =
      blkOp 0 (mblk i j) := by
  rw [polyEval_one, Ring.inverse_one, mul_one, polyEval_parrottTriple, sum_pderiv_pPoly]
  congr 1
  rw [pPoly, map_mul, eval_zero_nPoly, zero_mul]

/-- The test vector: `e₁` and `e₂` of the second summand in the two copies of `ℂ² ⊕ ℂ²`. -/
noncomputable def testVec : PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)) :=
  WithLp.toLp 2 fun j => EuclideanSpace.single (Sum.inr j) (1 : ℂ)

theorem blockOp_testVec (i : Fin 2) :
    (blockOp (fun i j => blkOp 0 (mblk i j)) testVec).ofLp i =
      (9 / 8 : ℂ) • EuclideanSpace.single (Sum.inl i) (1 : ℂ) := by
  ext s
  fin_cases i <;> rcases s with a | a <;> fin_cases a <;>
    simp [blockOp, testVec, blkOp, blk, mblk, witnessA, rho, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, PiLp.single_apply] <;> norm_num

/-- **The complete spectral clause fails** for the witness: `‖P(T)‖ ≥ 9/8 > 1 + ρ⁸ ≥ sup_Ē ‖P‖`. -/
theorem not_isCompleteRationalSpectralSet_witness :
    ¬ IsCompleteRationalSpectralSet (closure tetrablock) (parrottTriple witnessA) := by
  intro h
  obtain ⟨-, hle⟩ := h 2 pPoly (fun _ _ => 1) (fun _ _ _ _ => by simp)
  have key := hle boundP (fun z hz => norm_pPoly_le hz)
  simp only [polyEval_pPoly] at key
  have hx : ‖testVec‖ ^ 2 = 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [testVec]
  have hy : ‖blockOp (fun i j => blkOp 0 (mblk i j)) testVec‖ ^ 2 = 2 * (9 / 8) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [blockOp_testVec, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Fin.sum_univ_two]
    norm_num
  have h1 := (blockOp (fun i j => blkOp 0 (mblk i j))).le_opNorm testVec
  have h2 : ‖blockOp (fun i j => blkOp 0 (mblk i j)) testVec‖ ≤ boundP * ‖testVec‖ :=
    h1.trans (mul_le_mul_of_nonneg_right key (norm_nonneg _))
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [mul_pow, hx, hy] at h3
  unfold boundP at h3
  norm_num at h3

end TetrablockParrott

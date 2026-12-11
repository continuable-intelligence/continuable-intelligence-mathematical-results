import TetrablockParrott.Sanity
import TetrablockParrott.YesCalculus
import TetrablockParrott.YesWitness

/-!
# The closed tetrablock is a spectral set for the Parrott triple of the witness

`schwarz_pick` and `hasDerivAt_eval` are copied from the package `pentablock-rational-dilation`. The
value of a rational
function at a Parrott triple sees only the value and the first derivatives at the origin
(`polyEval_parrottTriple`); the
Schwarz-Pick lemma along the bidisc slices `λ ↦ (uλ, vλ, uvλ²)` and the axis `λ ↦ (0, 0, λ)`
([MR], Proposition 2.1) bounds those derivatives in the ball of `ℓ¹₂ ⊕∞ ℂ` (`S1`); the witness is a
contraction on that ball (node C0, (a)); the block norm lemma closes the bound (`norm_blkOp_le`).
-/

set_option autoImplicit false

open Set Metric
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace TetrablockParrott

/-- The Schwarz-Pick inequality at the centre of the disc. -/
theorem schwarz_pick {g : ℂ → ℂ} {C : ℝ} {g' : ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hC : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ < C) (hd : HasDerivAt g g' 0) :
    C * ‖g'‖ ≤ C ^ 2 - ‖g 0‖ ^ 2 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hC0 : 0 < C := (norm_nonneg _).trans_lt (hC 0 h0)
  have hpos : 0 < C ^ 2 - ‖g 0‖ ^ 2 := by nlinarith [hC 0 h0, norm_nonneg (g 0)]
  have hden : ∀ z ∈ ball (0 : ℂ) 1, (C : ℂ) ^ 2 - conj (g 0) * g z ≠ 0 := by
    intro z hz h
    have h1 := congrArg norm (sub_eq_zero.1 h)
    rw [norm_pow, Complex.norm_real, norm_mul, Complex.norm_conj, Real.norm_eq_abs, sq_abs] at h1
    nlinarith [hC 0 h0, hC z hz, norm_nonneg (g 0), norm_nonneg (g z)]
  let h : ℂ → ℂ := fun z => (C : ℂ) * (g z - g 0) / ((C : ℂ) ^ 2 - conj (g 0) * g z)
  have hh0 : h 0 = 0 := by simp [h]
  have hdiff : DifferentiableOn ℂ h (ball 0 1) :=
    ((hg.sub_const _).const_mul _).div ((hg.const_mul _).const_sub _) hden
  have hmaps : MapsTo h (ball 0 1) (closedBall (h 0) 1) := by
    intro z hz
    rw [hh0, mem_closedBall_zero_iff]
    change ‖(C : ℂ) * (g z - g 0) / ((C : ℂ) ^ 2 - conj (g 0) * g z)‖ ≤ 1
    rw [norm_div, div_le_one (norm_pos_iff.2 (hden z hz))]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have e : ‖(C : ℂ) ^ 2 - conj (g 0) * g z‖ ^ 2 - ‖(C : ℂ) * (g z - g 0)‖ ^ 2 =
        (C ^ 2 - ‖g 0‖ ^ 2) * (C ^ 2 - ‖g z‖ ^ 2) := by
      simp only [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im]
      ring
    have : 0 ≤ (C ^ 2 - ‖g 0‖ ^ 2) * (C ^ 2 - ‖g z‖ ^ 2) :=
      mul_nonneg hpos.le (by nlinarith [hC z hz, norm_nonneg (g z)])
    linarith
  have hder := ((hd.sub_const (g 0)).const_mul (C : ℂ)).div
    ((hd.const_mul (conj (g 0))).const_sub ((C : ℂ) ^ 2)) (hden 0 h0)
  have hle := Complex.norm_deriv_le_one_of_mapsTo_ball hdiff hmaps one_pos
  have hval : deriv h 0 = (C : ℂ) * g' / ((C ^ 2 - ‖g 0‖ ^ 2 : ℝ) : ℂ) := by
    have hc : (C : ℂ) ^ 2 - conj (g 0) * g 0 = ((C ^ 2 - ‖g 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; ring
    have hne : ((C ^ 2 - ‖g 0‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
    have h2 : deriv h 0 = _ := hder.deriv
    rw [h2, hc, sub_self, mul_zero, zero_mul, sub_zero]
    field_simp
  rw [hval, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hC0.le,
    Real.norm_of_nonneg hpos.le, div_le_one hpos] at hle
  exact hle

/-- A polynomial along a curve, with the derivative written through the partial derivatives. -/
theorem hasDerivAt_eval {n : ℕ} {γ : ℂ → Fin n → ℂ} {γ' : Fin n → ℂ} {z : ℂ}
    (hγ : HasDerivAt γ γ' z) (p : MvPolynomial (Fin n) ℂ) :
    HasDerivAt (fun w => MvPolynomial.eval (γ w) p)
      (∑ i, γ' i * MvPolynomial.eval (γ z) (MvPolynomial.pderiv i p)) z := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const z c
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p k hp =>
    have h := hp.mul (hasDerivAt_pi.1 hγ k)
    simp only [map_mul, MvPolynomial.eval_X]
    refine h.congr_deriv ?_
    have e : ∀ i, MvPolynomial.eval (γ z) (MvPolynomial.pderiv i (p * MvPolynomial.X k)) =
        MvPolynomial.eval (γ z) (MvPolynomial.pderiv i p) * γ z k +
          if i = k then MvPolynomial.eval (γ z) p else 0 := by
      intro i
      rw [Derivation.leibniz]
      by_cases hi : i = k
      · subst hi; simp [mul_comm, add_comm]
      · simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hi), hi, mul_comm]
    simp only [e, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring

/-- The derivative at the origin of the rational function `p / q` in the coordinate `i`. -/
noncomputable def quotDeriv (i : Fin 3) (p q : MvPolynomial (Fin 3) ℂ) : ℂ :=
  (MvPolynomial.eval 0 (MvPolynomial.pderiv i p) * MvPolynomial.eval 0 q -
    MvPolynomial.eval 0 p * MvPolynomial.eval 0 (MvPolynomial.pderiv i q)) /
      MvPolynomial.eval 0 q ^ 2

/-! ## Schwarz-Pick along curves through the origin (node S1) -/

/-- The first derivatives at the origin of a rational function bounded on the closed tetrablock,
along a holomorphic curve through the origin inside the closed tetrablock. -/
theorem derivative_bound_curve {p q : MvPolynomial (Fin 3) ℂ} {C : ℝ}
    (hq : ∀ z ∈ closure tetrablock, MvPolynomial.eval z q ≠ 0)
    (hC : ∀ z ∈ closure tetrablock, ‖MvPolynomial.eval z p / MvPolynomial.eval z q‖ < C)
    {γ γ' : ℂ → Fin 3 → ℂ} (hγ : ∀ z, HasDerivAt γ (γ' z) z) (h0 : γ 0 = 0)
    (hmem : ∀ z ∈ ball (0 : ℂ) 1, γ z ∈ closure tetrablock) :
    C * ‖∑ i, γ' 0 i * quotDeriv i p q‖ ≤
      C ^ 2 - ‖MvPolynomial.eval 0 p / MvPolynomial.eval 0 q‖ ^ 2 := by
  have hb0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hP := fun z => hasDerivAt_eval (hγ z) p
  have hQ := fun z => hasDerivAt_eval (hγ z) q
  have hdiff : DifferentiableOn ℂ (fun z => MvPolynomial.eval (γ z) p /
      MvPolynomial.eval (γ z) q) (ball 0 1) := fun z hz =>
    ((hP z).div (hQ z) (hq _ (hmem z hz))).differentiableAt.differentiableWithinAt
  have hq0 := hq _ (hmem 0 hb0)
  have key := schwarz_pick hdiff (fun z hz => hC _ (hmem z hz)) ((hP 0).div (hQ 0) hq0)
  rw [h0] at key hq0
  convert key using 3
  simp only [quotDeriv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

/-- The bidisc slice `λ ↦ (uλ, vλ, uvλ²)` of `[MR]`, Proposition 2.1. -/
def slice (u v : ℂ) (l : ℂ) : Fin 3 → ℂ := ![u * l, v * l, u * v * l ^ 2]

/-- The axis `λ ↦ (0, 0, λ)`. -/
def axis (l : ℂ) : Fin 3 → ℂ := ![0, 0, l]

theorem hasDerivAt_slice (u v z : ℂ) : HasDerivAt (slice u v) ![u, v, u * v * (2 * z)] z := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [slice] using (hasDerivAt_id z).const_mul u
  · simpa [slice] using (hasDerivAt_id z).const_mul v
  · simpa [slice] using (hasDerivAt_pow 2 z).const_mul (u * v)

theorem hasDerivAt_axis (z : ℂ) : HasDerivAt axis ![0, 0, 1] z := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [axis] using hasDerivAt_const z (0 : ℂ)
  · simpa [axis] using hasDerivAt_const z (0 : ℂ)
  · simpa [axis] using hasDerivAt_id' z

/-- A unimodular number turning `a` to `‖a‖`. -/
theorem exists_rotate (a : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ u * a = (‖a‖ : ℂ) := by
  by_cases ha : a = 0
  · exact ⟨1, by simp, by simp [ha]⟩
  · have hn : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ha)
    refine ⟨conj a / ‖a‖, ?_, ?_⟩
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.2 ha)]
    · rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn]
      ring

/-- **Node S1.** The derivatives at the origin of a rational function bounded by `C` on the closed
tetrablock lie in `(C² - |f(0)|²) / C` times the ball of `ℓ¹₂ ⊕∞ ℂ`. -/
theorem derivative_bounds {p q : MvPolynomial (Fin 3) ℂ} {C : ℝ}
    (hq : ∀ z ∈ closure tetrablock, MvPolynomial.eval z q ≠ 0)
    (hC : ∀ z ∈ closure tetrablock, ‖MvPolynomial.eval z p / MvPolynomial.eval z q‖ < C) :
    C * (‖quotDeriv 0 p q‖ + ‖quotDeriv 1 p q‖) ≤
        C ^ 2 - ‖MvPolynomial.eval 0 p / MvPolynomial.eval 0 q‖ ^ 2 ∧
      C * ‖quotDeriv 2 p q‖ ≤ C ^ 2 - ‖MvPolynomial.eval 0 p / MvPolynomial.eval 0 q‖ ^ 2 := by
  constructor
  · obtain ⟨u, hu, hu'⟩ := exists_rotate (quotDeriv 0 p q)
    obtain ⟨v, hv, hv'⟩ := exists_rotate (quotDeriv 1 p q)
    have h := derivative_bound_curve hq hC (hasDerivAt_slice u v) (by
        funext i; fin_cases i <;> simp [slice]) (fun z hz => subset_closure
          (bidisc_mem_tetrablock (mem_ball_zero_iff.1 hz) hu.le hv.le))
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, zero_mul, add_zero, hu', hv'] at h
    rwa [← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at h
  · have h := derivative_bound_curve hq hC hasDerivAt_axis (by
        funext i; fin_cases i <;> simp [axis]) (fun z hz => subset_closure
          (third_axis_mem_tetrablock (mem_ball_zero_iff.1 hz)))
    simpa [Fin.sum_univ_three] using h

/-! ## The block operators `[[c, M], [0, c]]` -/

/-- The matrix `[[c I, M], [0, c I]]` on `ℂ² ⊕ ℂ²`. -/
noncomputable def blk (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (c • 1) M 0 (c • 1)

/-- Its operator. -/
noncomputable def blkOp (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2 ⊕ Fin 2) (𝕜 := ℂ) (blk c M)

theorem blk_mul (c c' : ℂ) (M M' : Matrix (Fin 2) (Fin 2) ℂ) :
    blk c M * blk c' M' = blk (c * c') (c • M' + c' • M) := by
  simp only [blk, Matrix.fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, smul_smul, smul_zero]
  congr 1 <;> rw [mul_comm c' c]

theorem blkOp_mul (c c' : ℂ) (M M' : Matrix (Fin 2) (Fin 2) ℂ) :
    blkOp c M * blkOp c' M' = blkOp (c * c') (c • M' + c' • M) := by
  rw [blkOp, blkOp, ← map_mul, blk_mul, blkOp]

theorem blkOp_add (c c' : ℂ) (M M' : Matrix (Fin 2) (Fin 2) ℂ) :
    blkOp c M + blkOp c' M' = blkOp (c + c') (M + M') := by
  rw [blkOp, blkOp, ← map_add, blkOp, blk, blk, blk, Matrix.fromBlocks_add, add_smul, add_zero]

theorem blk_zero_right (c : ℂ) : blk c 0 = c • 1 := by
  rw [blk, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]

theorem blkOp_zero_right (c : ℂ) : blkOp c 0 = c • 1 := by
  rw [blkOp, blk_zero_right, map_smul, map_one]

theorem parrottTriple_eq (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 3) :
    parrottTriple A j = blkOp 0 (A j) := by
  simp [parrottTriple, blkOp, blk]

/-- `p(T) = p(0) I + [[0, ∑ ∂_j p(0) A_j], [0, 0]]`. -/
theorem polyEval_parrottTriple (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (p : MvPolynomial (Fin 3) ℂ) :
    polyEval (parrottTriple A) p = blkOp (MvPolynomial.eval 0 p)
      (∑ j, MvPolynomial.eval 0 (MvPolynomial.pderiv j p) • A j) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [polyEval_C, blkOp_zero_right]
  | add p q hp hq =>
    rw [polyEval_add _ (parrottTriple_commute A), hp, hq, blkOp_add]
    simp only [map_add, add_smul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    rw [polyEval_mul _ (parrottTriple_commute A), hp, polyEval_X, parrottTriple_eq, blkOp_mul]
    congr 1
    · simp
    · simp [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, apply_ite, ite_smul,
        Finset.sum_ite_eq]

theorem isUnit_blkOp {c : ℂ} (hc : c ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    IsUnit (blkOp c M) := by
  have e1 : c • (-(c ^ 2)⁻¹ • M) + c⁻¹ • M = 0 := by
    rw [smul_smul, ← add_smul, show c * -(c ^ 2)⁻¹ + c⁻¹ = 0 by field_simp; ring, zero_smul]
  have e2 : c⁻¹ • M + c • (-(c ^ 2)⁻¹ • M) = 0 := by rw [add_comm, e1]
  refine ⟨⟨blkOp c M, blkOp c⁻¹ (-(c ^ 2)⁻¹ • M), ?_, ?_⟩, rfl⟩
  · change blkOp c M * blkOp c⁻¹ (-(c ^ 2)⁻¹ • M) = 1
    rw [blkOp_mul, mul_inv_cancel₀ hc, e1, blkOp_zero_right, one_smul]
  · change blkOp c⁻¹ (-(c ^ 2)⁻¹ • M) * blkOp c M = 1
    rw [blkOp_mul, inv_mul_cancel₀ hc, e2, blkOp_zero_right, one_smul]

/-- The real inequality behind the block norm lemma. -/
theorem real_block {C c a b n m : ℝ} (hC : 0 < C) (hn0 : 0 ≤ n) (hn : n ≤ c * a + m)
    (hm : C * m ≤ (C ^ 2 - c ^ 2) * b)
    (hK : 0 ≤ C ^ 2 - c ^ 2) : n ^ 2 + (c * b) ^ 2 ≤ C ^ 2 * (a ^ 2 + b ^ 2) := by
  have h1 : C * n ≤ C * (c * a) + (C ^ 2 - c ^ 2) * b := by
    have := mul_le_mul_of_nonneg_left hn hC.le
    rw [mul_add] at this
    linarith
  have h2 : (C * n) ^ 2 ≤ (C * (c * a) + (C ^ 2 - c ^ 2) * b) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h3 : 0 ≤ (C ^ 2 - c ^ 2) * (C * a - c * b) ^ 2 := mul_nonneg hK (sq_nonneg _)
  have h4 : C ^ 2 * n ^ 2 ≤ C ^ 2 * (C ^ 2 * a ^ 2 + (C ^ 2 - c ^ 2) * b ^ 2) := by nlinarith
  have h5 := le_of_mul_le_mul_left h4 (by positivity)
  nlinarith

/-- `‖[[c I, M], [0, c I]]‖ ≤ C` as soon as `C ‖M‖ ≤ C² - |c|²`. -/
theorem norm_blkOp_le {c : ℂ} {M : Matrix (Fin 2) (Fin 2) ℂ} {C : ℝ} (hC : 0 < C)
    (h : C * ‖M‖ ≤ C ^ 2 - ‖c‖ ^ 2) : ‖blkOp c M‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC.le fun v => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have hsplit : ∀ x : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2), ‖x‖ ^ 2 =
      ‖(WithLp.toLp 2 fun i => x.ofLp (Sum.inl i) : EuclideanSpace ℂ (Fin 2))‖ ^ 2 +
        ‖(WithLp.toLp 2 fun i => x.ofLp (Sum.inr i) : EuclideanSpace ℂ (Fin 2))‖ ^ 2 := by
    intro x
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  set w1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i => v.ofLp (Sum.inl i)
  set w2 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i => v.ofLp (Sum.inr i)
  have hinl : (WithLp.toLp 2 fun i => (blkOp c M v).ofLp (Sum.inl i) : EuclideanSpace ℂ (Fin 2)) =
      c • w1 + Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M w2 := by
    ext i
    fin_cases i <;>
      simp [w1, w2, blkOp, blk, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.one_apply]
  have hinr : (WithLp.toLp 2 fun i => (blkOp c M v).ofLp (Sum.inr i) : EuclideanSpace ℂ (Fin 2)) =
      c • w2 := by
    ext i
    simp [w2, blkOp, blk, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.one_apply]
  rw [mul_pow, hsplit (blkOp c M v), hsplit v, hinl, hinr, norm_smul]
  have hm : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M w2‖ ≤ ‖M‖ * ‖w2‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.le_opNorm _ _
  have hn := norm_add_le (c • w1) (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M w2)
  rw [norm_smul] at hn
  have hK : 0 ≤ C ^ 2 - ‖c‖ ^ 2 := (mul_nonneg hC.le (norm_nonneg _)).trans h
  have hm' : C * ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M w2‖ ≤ (C ^ 2 - ‖c‖ ^ 2) * ‖w2‖ :=
    (mul_le_mul_of_nonneg_left hm hC.le).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _))
  exact real_block hC (norm_nonneg _) hn hm' hK

/-! ## Node SP -/

/-- **Node SP.** The closed tetrablock is a spectral set for the Parrott triple of the witness. -/
theorem isRationalSpectralSet_witness :
    IsRationalSpectralSet (closure tetrablock) (parrottTriple witnessA) := by
  intro p q hq
  have h0mem : (0 : Fin 3 → ℂ) ∈ closure tetrablock := subset_closure zero_mem_tetrablock
  have hq0 := hq 0 h0mem
  have hu : IsUnit (polyEval (parrottTriple witnessA) q) := by
    rw [polyEval_parrottTriple]; exact isUnit_blkOp hq0 _
  refine ⟨hu, fun C hC => ?_⟩
  have hval : polyEval (parrottTriple witnessA) p *
      Ring.inverse (polyEval (parrottTriple witnessA) q) =
      blkOp (MvPolynomial.eval 0 p / MvPolynomial.eval 0 q)
        (∑ j, quotDeriv j p q • witnessA j) := by
    have h : blkOp (MvPolynomial.eval 0 p / MvPolynomial.eval 0 q)
        (∑ j, quotDeriv j p q • witnessA j) * polyEval (parrottTriple witnessA) q =
        polyEval (parrottTriple witnessA) p := by
      rw [polyEval_parrottTriple, polyEval_parrottTriple, blkOp_mul]
      congr 1
      · field_simp
      · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, smul_smul, ← add_smul]
        congr 1
        simp only [quotDeriv]
        field_simp
        ring
    rw [← h, Ring.mul_inverse_cancel_right _ _ hu]
  rw [hval]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlt : ∀ z ∈ closure tetrablock,
      ‖MvPolynomial.eval z p / MvPolynomial.eval z q‖ < C + ε := fun z hz =>
    (hC z hz).trans_lt (lt_add_of_pos_right C hε)
  have hCε : 0 < C + ε := (norm_nonneg _).trans_lt (hlt 0 h0mem)
  obtain ⟨h12, h3⟩ := derivative_bounds hq hlt
  refine norm_blkOp_le hCε ?_
  have hD := norm_witnessA_combo_le (c := fun j => quotDeriv j p q)
    (D := ((C + ε) ^ 2 - ‖MvPolynomial.eval 0 p / MvPolynomial.eval 0 q‖ ^ 2) / (C + ε))
    (by rw [le_div_iff₀ hCε, mul_comm]; exact h12) (by rw [le_div_iff₀ hCε, mul_comm]; exact h3)
  calc (C + ε) * ‖∑ j, quotDeriv j p q • witnessA j‖
      ≤ (C + ε) * (((C + ε) ^ 2 - ‖MvPolynomial.eval 0 p / MvPolynomial.eval 0 q‖ ^ 2) /
        (C + ε)) := mul_le_mul_of_nonneg_left hD hCε.le
    _ = (C + ε) ^ 2 - ‖MvPolynomial.eval 0 p / MvPolynomial.eval 0 q‖ ^ 2 := by
      field_simp

end TetrablockParrott

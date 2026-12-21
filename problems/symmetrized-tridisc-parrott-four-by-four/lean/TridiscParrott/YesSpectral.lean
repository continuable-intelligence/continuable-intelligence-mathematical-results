import TridiscParrott.YesCalculus
import TridiscParrott.YesNorm
import TridiscParrott.YesTaylor

/-!
# The closed symmetrized tridisc is a spectral set for the Parrott triple of the witness

The witness is `A = (5/6) witnessCore` (`witnessA`). For a rational function `p / q` bounded by
`C` on `Γ₃`, `p(T) q(T)⁻¹ = [[c₀, Σ ∂_j(p/q)(0) A_j], [0, c₀]]` (`polyEval_parrottTriple`, copied),
and the block norm lemma `norm_blkOp_le` (copied) reduces the spectral bound to
`C ‖Σ_j ∂_j(p/q)(0) A_j‖ ≤ C² − |c₀|²`.

The Möbius normal form `g = C (p − c₀ q) / (C² q − c̄₀ p)` (`nfP`, `nfQ`) is bounded by one on `Γ₃`
(`moebius_le_one`) and vanishes at the origin; its gradient is `t = C ∇(p/q)(0) / (C² − |c₀|²)`
(`slT_nf`). The slices of `g` through `π₃(1, 1, p)`, `p = 1, e, ē`, and through the axis point
`(0, 0, 1)` satisfy the Schur conditions (`slice_schurCoeff`), which give `CurveCond` at the three
points, `|t₃| ≤ 1` and `9|t₁|² ≤ 1` (`t_conditions`). Taking two constants `C + ε/2 < C + ε` makes
the last bound strict at `C + ε` (`key_bound`), and `norm_witness_le` gives
`‖Σ t_j witnessCore j‖ ≤ 6/5`.

`quotDeriv` and the block operator lemmas (`blk` to `norm_blkOp_le`) are copied verbatim from the
package `tetrablock-parrott-four-by-four` (`TetrablockParrott/YesSpectral.lean`).
-/

set_option autoImplicit false

open Set Metric
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace TridiscParrott

/-- The derivative at the origin of the rational function `p / q` in the coordinate `i`. -/
noncomputable def quotDeriv (i : Fin 3) (p q : MvPolynomial (Fin 3) ℂ) : ℂ :=
  (MvPolynomial.eval 0 (MvPolynomial.pderiv i p) * MvPolynomial.eval 0 q -
    MvPolynomial.eval 0 p * MvPolynomial.eval 0 (MvPolynomial.pderiv i q)) /
      MvPolynomial.eval 0 q ^ 2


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


/-! ## The witness and the Möbius normal form -/

/-- The witness `A = (5/6) witnessCore`. -/
noncomputable def witnessA : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun j => (5 / 6 : ℂ) • witnessCore j

/-- The value `c₀ = p(0) / q(0)`. -/
noncomputable def cz (p q : MvPolynomial (Fin 3) ℂ) : ℂ :=
  MvPolynomial.eval 0 p / MvPolynomial.eval 0 q

/-- The numerator `C (p − c₀ q)` of the normal form. -/
noncomputable def nfP (C : ℝ) (p q : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.C (C : ℂ) * (p - MvPolynomial.C (cz p q) * q)

/-- The denominator `C² q − c̄₀ p` of the normal form. -/
noncomputable def nfQ (C : ℝ) (p q : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.C ((C : ℂ) ^ 2) * q - MvPolynomial.C (conj (cz p q)) * p

theorem eval_zero_eq_cf (F : MvPolynomial (Fin 3) ℂ) : MvPolynomial.eval 0 F = cf F 0 0 0 := by
  rw [MvPolynomial.eval_zero, cf, show mi 0 0 0 = 0 by ext i; fin_cases i <;> rfl]
  rfl

theorem eval_zero_pderiv (F : MvPolynomial (Fin 3) ℂ) (j : Fin 3) :
    MvPolynomial.eval 0 (MvPolynomial.pderiv j F) = F.coeff (Finsupp.single j 1) := by
  rw [MvPolynomial.eval_zero]
  change MvPolynomial.coeff 0 _ = _
  rw [MvPolynomial.coeff_pderiv, zero_add]
  simp

theorem slT_eq (P Q : MvPolynomial (Fin 3) ℂ) (j : Fin 3) :
    slT P Q j = P.coeff (Finsupp.single j 1) / cf Q 0 0 0 := by
  have e0 : Finsupp.single (0 : Fin 3) 1 = mi 1 0 0 := by
    ext i; fin_cases i <;> simp [mi_apply]
  have e1 : Finsupp.single (1 : Fin 3) 1 = mi 0 1 0 := by
    ext i; fin_cases i <;> simp [mi_apply]
  have e2 : Finsupp.single (2 : Fin 3) 1 = mi 0 0 1 := by
    ext i; fin_cases i <;> simp [mi_apply]
  fin_cases j
  · simp [slT, cf, e0]
  · simp [slT, cf, e1]
  · simp [slT, cf, e2]

/-- `|C² − c̄₀ f|² − |C (f − c₀)|² = (C² − |c₀|²)(C² − |f|²)`. -/
theorem moebius_identity (C : ℝ) (c₀ f : ℂ) :
    ‖(C : ℂ) ^ 2 - conj c₀ * f‖ ^ 2 - ‖(C : ℂ) * (f - c₀)‖ ^ 2 =
      (C ^ 2 - ‖c₀‖ ^ 2) * (C ^ 2 - ‖f‖ ^ 2) := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj', map_sub, map_mul, map_pow, Complex.conj_ofReal,
    Complex.conj_conj]
  ring

/-- The Möbius map of the normal form is defined and bounded by one. -/
theorem moebius_le_one {C : ℝ} {c₀ f : ℂ} (hc : ‖c₀‖ < C) (hf : ‖f‖ < C) :
    (C : ℂ) ^ 2 - conj c₀ * f ≠ 0 ∧ ‖(C : ℂ) * (f - c₀) / ((C : ℂ) ^ 2 - conj c₀ * f)‖ ≤ 1 := by
  have hpos : 0 < (C ^ 2 - ‖c₀‖ ^ 2) * (C ^ 2 - ‖f‖ ^ 2) := by
    have h1 : 0 < C ^ 2 - ‖c₀‖ ^ 2 := by nlinarith [norm_nonneg c₀]
    have h2 : 0 < C ^ 2 - ‖f‖ ^ 2 := by nlinarith [norm_nonneg f]
    positivity
  have hid := moebius_identity C c₀ f
  have hne : (C : ℂ) ^ 2 - conj c₀ * f ≠ 0 := by
    intro h
    rw [h, norm_zero] at hid
    nlinarith [sq_nonneg ‖(C : ℂ) * (f - c₀)‖]
  refine ⟨hne, ?_⟩
  rw [norm_div, div_le_one (norm_pos_iff.2 hne)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

/-- On `Γ₃`, the normal form is defined and bounded by one. -/
theorem nf_bound {p q : MvPolynomial (Fin 3) ℂ} {C : ℝ}
    (hq : ∀ z ∈ closedSymmetrizedTridisc, MvPolynomial.eval z q ≠ 0)
    (hC : ∀ z ∈ closedSymmetrizedTridisc, ‖MvPolynomial.eval z p / MvPolynomial.eval z q‖ < C)
    {z : Fin 3 → ℂ} (hz : z ∈ closedSymmetrizedTridisc) :
    MvPolynomial.eval z (nfQ C p q) ≠ 0 ∧
      ‖MvPolynomial.eval z (nfP C p q) / MvPolynomial.eval z (nfQ C p q)‖ ≤ 1 := by
  have hqz := hq z hz
  have hc : ‖cz p q‖ < C := hC 0 zero_mem_closedSymmetrizedTridisc
  obtain ⟨hne, hle⟩ := moebius_le_one hc (hC z hz)
  set f := MvPolynomial.eval z p / MvPolynomial.eval z q with hf
  have eQ : MvPolynomial.eval z (nfQ C p q) =
      MvPolynomial.eval z q * ((C : ℂ) ^ 2 - conj (cz p q) * f) := by
    simp only [nfQ, map_sub, map_mul, MvPolynomial.eval_C, hf]
    field_simp
  have eP : MvPolynomial.eval z (nfP C p q) =
      MvPolynomial.eval z q * ((C : ℂ) * (f - cz p q)) := by
    simp only [nfP, map_sub, map_mul, MvPolynomial.eval_C, hf]
    field_simp
  refine ⟨by rw [eQ]; exact mul_ne_zero hqz hne, ?_⟩
  rw [eP, eQ, mul_div_mul_left _ _ hqz]
  exact hle

/-- The gradient of the normal form at the origin: `t = C ∇(p/q)(0) / (C² − |c₀|²)`. -/
theorem slT_nf {p q : MvPolynomial (Fin 3) ℂ} {C : ℝ} (hq0 : MvPolynomial.eval 0 q ≠ 0)
    (hc : ‖cz p q‖ < C) (j : Fin 3) :
    slT (nfP C p q) (nfQ C p q) j =
      ((C / (C ^ 2 - ‖cz p q‖ ^ 2) : ℝ) : ℂ) * quotDeriv j p q := by
  have hδ : (C : ℂ) ^ 2 - ((‖cz p q‖ : ℝ) : ℂ) ^ 2 ≠ 0 := by
    have : 0 < C ^ 2 - ‖cz p q‖ ^ 2 := by nlinarith [norm_nonneg (cz p q)]
    exact_mod_cast this.ne'
  have hQ0 : cf (nfQ C p q) 0 0 0 =
      MvPolynomial.eval 0 q * ((C : ℂ) ^ 2 - ((‖cz p q‖ : ℝ) : ℂ) ^ 2) := by
    rw [← eval_zero_eq_cf]
    simp only [nfQ, map_sub, map_mul, MvPolynomial.eval_C]
    rw [← Complex.mul_conj']
    simp only [cz]
    field_simp
  rw [slT_eq, hQ0, quotDeriv, eval_zero_pderiv, eval_zero_pderiv]
  simp only [nfP, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub, cz]
  push_cast
  field_simp

/-- The point `π₃(1, 1, p) = (2 + p, 1 + 2p, p)` of `Γ₃`. -/
theorem curvePt_mem {p : ℂ} (hp : ‖p‖ ≤ 1) :
    (![2 + p, 1 + 2 * p, p] : Fin 3 → ℂ) ∈ closedSymmetrizedTridisc := by
  refine ⟨![1, 1, p], fun i => ?_, ?_⟩
  · fin_cases i <;> simp [hp]
  · funext i
    fin_cases i <;> simp [symmetrize] <;> ring

/-- **The slice conditions of the normal form.** For `C` above `|p/q|` on `Γ₃`, the gradient
`t = slT` of the normal form satisfies `CurveCond` at every `π₃(1, 1, p)`, `|p| ≤ 1` (with the
common `b, c, d` of `slB`, `slC`, `slD`), `|t₃| ≤ 1` and `9|t₁|² ≤ 1`. -/
theorem t_conditions {p q : MvPolynomial (Fin 3) ℂ} {C : ℝ}
    (hq : ∀ z ∈ closedSymmetrizedTridisc, MvPolynomial.eval z q ≠ 0)
    (hC : ∀ z ∈ closedSymmetrizedTridisc, ‖MvPolynomial.eval z p / MvPolynomial.eval z q‖ < C) :
    (∀ w : ℂ, ‖w‖ ≤ 1 → CurveCond (slT (nfP C p q) (nfQ C p q) 0) (slT (nfP C p q) (nfQ C p q) 1)
      (slT (nfP C p q) (nfQ C p q) 2) (slB (nfP C p q) (nfQ C p q))
      (slC (nfP C p q) (nfQ C p q)) (slD (nfP C p q) (nfQ C p q)) w) ∧
      ‖slT (nfP C p q) (nfQ C p q) 2‖ ≤ 1 ∧ 9 * ‖slT (nfP C p q) (nfQ C p q) 0‖ ^ 2 ≤ 1 := by
  have h0 := zero_mem_closedSymmetrizedTridisc
  have hq0 := hq 0 h0
  have hc : ‖cz p q‖ < C := hC 0 h0
  have hP0 : cf (nfP C p q) 0 0 0 = 0 := by
    rw [← eval_zero_eq_cf]
    simp only [nfP, map_mul, map_sub, MvPolynomial.eval_C, cz]
    field_simp
    ring
  have hQ0 : cf (nfQ C p q) 0 0 0 ≠ 0 := by
    rw [← eval_zero_eq_cf]
    exact (nf_bound hq hC h0).1
  have hS : ∀ s ∈ closedSymmetrizedTridisc, SchurCoeff (slT (nfP C p q) (nfQ C p q) 0 * s 0)
      (slT (nfP C p q) (nfQ C p q) 1 * s 1 + slB (nfP C p q) (nfQ C p q) * s 0 ^ 2)
      (slT (nfP C p q) (nfQ C p q) 2 * s 2 + slC (nfP C p q) (nfQ C p q) * (s 0 * s 1) +
        slD (nfP C p q) (nfQ C p q) * s 0 ^ 3) := by
    intro s hs
    have hw : ∀ ζ ∈ ball (0 : ℂ) 1, wact ζ s ∈ closedSymmetrizedTridisc := fun ζ hζ =>
      wact_mem (mem_ball_zero_iff.1 hζ).le hs
    exact slice_schurCoeff hP0 hQ0 (fun ζ hζ => (nf_bound hq hC (hw ζ hζ)).1)
      (fun ζ hζ => (nf_bound hq hC (hw ζ hζ)).2)
  have hcurve : ∀ w : ℂ, ‖w‖ ≤ 1 → CurveCond (slT (nfP C p q) (nfQ C p q) 0)
      (slT (nfP C p q) (nfQ C p q) 1) (slT (nfP C p q) (nfQ C p q) 2)
      (slB (nfP C p q) (nfQ C p q)) (slC (nfP C p q) (nfQ C p q))
      (slD (nfP C p q) (nfQ C p q)) w := by
    intro w hw
    have := hS _ (curvePt_mem hw)
    simpa [CurveCond] using this
  refine ⟨hcurve, ?_, ?_⟩
  · have h := (hS _ (third_axis_mem (l := 1) (by simp))).2
    simpa using h
  · have h := (hcurve 1 (by simp)).1
    have e : ‖slT (nfP C p q) (nfQ C p q) 0 * (2 + 1)‖ ^ 2 =
        9 * ‖slT (nfP C p q) (nfQ C p q) 0‖ ^ 2 := by
      rw [norm_mul, mul_pow, show (2 + 1 : ℂ) = 3 by norm_num]
      norm_num
      ring
    rw [e] at h
    linarith [norm_nonneg (slT (nfP C p q) (nfQ C p q) 1 * (1 + 2 * 1) +
      slB (nfP C p q) (nfQ C p q) * (2 + 1) ^ 2)]

/-- **The bound of Proposition 10 of the note.** For `C₁ < C₂` both above `|p/q|` on `Γ₃`:
`C₂ ‖Σ_j ∂_j(p/q)(0) A_j‖ ≤ C₂² − |c₀|²`. -/
theorem key_bound {p q : MvPolynomial (Fin 3) ℂ} {C₁ C₂ : ℝ}
    (hq : ∀ z ∈ closedSymmetrizedTridisc, MvPolynomial.eval z q ≠ 0)
    (h1 : ∀ z ∈ closedSymmetrizedTridisc, ‖MvPolynomial.eval z p / MvPolynomial.eval z q‖ < C₁)
    (h2 : ∀ z ∈ closedSymmetrizedTridisc, ‖MvPolynomial.eval z p / MvPolynomial.eval z q‖ < C₂)
    (h12 : C₁ < C₂) :
    C₂ * ‖∑ j, quotDeriv j p q • witnessA j‖ ≤ C₂ ^ 2 - ‖cz p q‖ ^ 2 := by
  have h0 := zero_mem_closedSymmetrizedTridisc
  have hq0 := hq 0 h0
  have hc1 : ‖cz p q‖ < C₁ := h1 0 h0
  have hc2 : ‖cz p q‖ < C₂ := h2 0 h0
  set a := ‖cz p q‖ ^ 2 with ha
  have ha0 : 0 ≤ a := sq_nonneg _
  have hC1 : 0 < C₁ := (norm_nonneg _).trans_lt hc1
  have hδ1 : 0 < C₁ ^ 2 - a := by nlinarith [norm_nonneg (cz p q)]
  have hδ2 : 0 < C₂ ^ 2 - a := by nlinarith [norm_nonneg (cz p q)]
  obtain ⟨-, -, h9⟩ := t_conditions hq h1
  obtain ⟨hcur, h3, -⟩ := t_conditions hq h2
  rw [slT_nf hq0 hc1] at h9
  -- the bound at `C₁` in the form `3 |D₀| C₁ ≤ C₁² − a`
  set D0 := ‖quotDeriv 0 p q‖ with hD0
  have hk1 : 0 ≤ C₁ / (C₁ ^ 2 - a) := div_nonneg hC1.le hδ1.le
  have hn1 : ‖((C₁ / (C₁ ^ 2 - a) : ℝ) : ℂ) * quotDeriv 0 p q‖ = C₁ / (C₁ ^ 2 - a) * D0 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk1]
  rw [hn1] at h9
  have hb1 : 3 * D0 * C₁ ≤ C₁ ^ 2 - a := by
    have e : (C₁ / (C₁ ^ 2 - a) * D0) * (C₁ ^ 2 - a) = C₁ * D0 := by field_simp
    have hD0n : 0 ≤ D0 := norm_nonneg _
    have hk0 : 0 ≤ C₁ / (C₁ ^ 2 - a) * D0 := mul_nonneg hk1 hD0n
    have hle : 3 * (C₁ / (C₁ ^ 2 - a) * D0) ≤ 1 := by
      by_contra hlt
      rw [not_le] at hlt
      nlinarith
    have := mul_le_mul_of_nonneg_right hle hδ1.le
    nlinarith
  -- strict at `C₂`
  have hb2 : 3 * D0 * C₂ < C₂ ^ 2 - a := by
    have hD0n : 0 ≤ D0 := norm_nonneg _
    nlinarith [mul_pos (sub_pos.2 h12) (add_pos_of_pos_of_nonneg (mul_pos hC1 (hC1.trans h12)) ha0),
      mul_nonneg hD0n (sub_pos.2 h12).le]
  set t := slT (nfP C₂ p q) (nfQ C₂ p q) with ht
  have h9' : 9 * ‖t 0‖ ^ 2 < 1 := by
    rw [ht, slT_nf hq0 hc2, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (hC1.trans h12).le hδ2.le)]
    rw [← hD0]
    have hD0n : 0 ≤ D0 := norm_nonneg _
    have hC2 : 0 < C₂ := hC1.trans h12
    have hlt : 3 * (C₂ / (C₂ ^ 2 - a) * D0) < 1 := by
      rw [show 3 * (C₂ / (C₂ ^ 2 - a) * D0) = 3 * D0 * C₂ / (C₂ ^ 2 - a) by ring,
        div_lt_one hδ2]
      exact hb2
    have h0' : 0 ≤ 3 * (C₂ / (C₂ ^ 2 - a) * D0) :=
      mul_nonneg (by norm_num) (mul_nonneg (div_nonneg hC2.le hδ2.le) hD0n)
    nlinarith
  have hN := norm_witness_le h9' h3 (hcur 1 (by simp)) (hcur eS norm_eS.le)
    (hcur (conj eS) (by rw [Complex.norm_conj, norm_eS]))
  have hsum : ∑ j, quotDeriv j p q • witnessA j =
      (((5 / 6) * ((C₂ ^ 2 - a) / C₂) : ℝ) : ℂ) • ∑ j, t j • witnessCore j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ht, slT_nf hq0 hc2, witnessA, smul_smul, smul_smul]
    congr 1
    have hC2 : (C₂ : ℂ) ≠ 0 := by exact_mod_cast (hC1.trans h12).ne'
    have hδc : ((C₂ : ℂ) ^ 2 - (a : ℂ)) ≠ 0 := by exact_mod_cast hδ2.ne'
    have hac : ((‖cz p q‖ : ℝ) : ℂ) ^ 2 = (a : ℂ) := by rw [ha]; push_cast; rfl
    push_cast
    rw [hac]
    field_simp
  have hC2 : 0 < C₂ := hC1.trans h12
  rw [hsum, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (by norm_num) (div_nonneg hδ2.le hC2.le))]
  calc C₂ * (5 / 6 * ((C₂ ^ 2 - a) / C₂) * ‖∑ j, t j • witnessCore j‖)
      = 5 / 6 * (C₂ ^ 2 - a) * ‖∑ j, t j • witnessCore j‖ := by field_simp
    _ ≤ 5 / 6 * (C₂ ^ 2 - a) * (6 / 5) := by gcongr
    _ = C₂ ^ 2 - a := by ring

/-! ## The spectral set -/

/-- The closed symmetrized tridisc is a spectral set for the Parrott triple of the witness. -/
theorem isRationalSpectralSet_witness :
    IsRationalSpectralSet closedSymmetrizedTridisc (parrottTriple witnessA) := by
  intro p q hq
  have h0mem : (0 : Fin 3 → ℂ) ∈ closedSymmetrizedTridisc := zero_mem_closedSymmetrizedTridisc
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
  have hlt1 : ∀ z ∈ closedSymmetrizedTridisc,
      ‖MvPolynomial.eval z p / MvPolynomial.eval z q‖ < C + ε / 2 := fun z hz =>
    (hC z hz).trans_lt (by linarith)
  have hlt2 : ∀ z ∈ closedSymmetrizedTridisc,
      ‖MvPolynomial.eval z p / MvPolynomial.eval z q‖ < C + ε := fun z hz =>
    (hC z hz).trans_lt (by linarith)
  have hCε : 0 < C + ε := (norm_nonneg _).trans_lt (hlt2 0 h0mem)
  exact norm_blkOp_le hCε (key_bound hq hlt1 hlt2 (by linarith))

end TridiscParrott

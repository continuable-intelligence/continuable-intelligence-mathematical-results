import SinkhornUniform.Osc

set_option autoImplicit false

/-!
# The second singular value is at most the ergodic coefficient
-/

namespace SinkhornUniform

open Matrix

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}

/-- The matrix `Pᵀ P` without its constant part. -/
noncomputable def gram (P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Pᵀ * P - Matrix.of fun _ _ => (n : ℝ)⁻¹

theorem gram_mulVec (v : Fin n → ℝ) (i : Fin n) :
    (gram P).mulVec v i = Pᵀ.mulVec (P.mulVec v) i - (n : ℝ)⁻¹ * ∑ j, v j := by
  rw [gram, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_mulVec]
  congr 1
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum]

theorem sum_mulVec {Q : Matrix (Fin n) (Fin n) ℝ} (hcol : ∀ j, ∑ i, Q i j = 1) (v : Fin n → ℝ) :
    ∑ i, Q.mulVec v i = ∑ j, v j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, hcol]

theorem isHermitian_gram : (gram P).IsHermitian := by
  rw [Matrix.IsHermitian, gram, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
  rfl

/-- An eigenvalue of the matrix `gram P` is at most `t ^ 2`. -/
theorem eigenvalue_le [NeZero n] {t : ℝ} (hP : Contr P t) (hP' : Contr Pᵀ t)
    (hrow : ∀ i, ∑ j, P i j = 1) (hcol : ∀ j, ∑ i, P i j = 1) {x : Fin n → ℝ} (hx : x ≠ 0) {l : ℝ}
    (hl : (gram P).mulVec x = l • x) : l ≤ t ^ 2 := by
  by_contra hcon
  push Not at hcon
  have hl0 : 0 < l := lt_of_le_of_lt (sq_nonneg t) hcon
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hval : ∀ i, Pᵀ.mulVec (P.mulVec x) i - (n : ℝ)⁻¹ * ∑ j, x j = l * x i := fun i => by
    rw [← gram_mulVec, hl, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ j, x j = 0 := by
    have h1 : ∑ i, (Pᵀ.mulVec (P.mulVec x) i - (n : ℝ)⁻¹ * ∑ j, x j) = ∑ i, l * x i :=
      Finset.sum_congr rfl fun i _ => hval i
    rw [← Finset.mul_sum] at h1
    have hcolT : ∀ j, ∑ i, Pᵀ i j = 1 := fun j => by simpa using hrow j
    rw [Finset.sum_sub_distrib, sum_mulVec hcolT, sum_mulVec hcol, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn,
      one_mul, sub_self] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hl0.ne'
  have h2 : ∀ i j, l * x i - l * x j ≤ t ^ 2 * osc x := fun i j => by
    have e1 := hP'.mulVec_sub_le (fun i => hcol i) (P.mulVec x) i j
    have e2 : osc (P.mulVec x) ≤ t * osc x := osc_le (hP.mulVec_sub_le hrow x)
    have e3 := mul_le_mul_of_nonneg_left e2 hP.nonneg
    rw [← hval i, ← hval j]
    calc _ = Pᵀ.mulVec (P.mulVec x) i - Pᵀ.mulVec (P.mulVec x) j := by ring
      _ ≤ _ := e1.trans (by linarith)
  have h3 : l * osc x ≤ t ^ 2 * osc x := (osc_smul_le l x).trans (osc_le h2)
  have h4 : osc x ≤ 0 := by
    by_contra h
    push Not at h
    exact absurd (le_of_mul_le_mul_right h3 h) (not_le.2 hcon)
  refine hx (funext fun i => ?_)
  have h5 : ∀ j, x j = x i := fun j =>
    le_antisymm (by linarith [sub_le_osc x j i]) (by linarith [sub_le_osc x i j])
  rw [Finset.sum_congr rfl fun j _ => h5 j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  exact (mul_eq_zero.1 hsum).resolve_left hn

/-- The bound of the second singular value. -/
theorem norm_mulVec_le [NeZero n] {t : ℝ} (hP : Contr P t) (hP' : Contr Pᵀ t)
    (hrow : ∀ i, ∑ j, P i j = 1) (hcol : ∀ j, ∑ i, P i j = 1) (v : EuclideanSpace ℝ (Fin n))
    (hv : ∑ i, v i = 0) :
    ‖(WithLp.toLp 2 (P.mulVec v) : EuclideanSpace ℝ (Fin n))‖ ≤ t * ‖v‖ := by
  have hH : (t ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) - gram P).IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ isHermitian_gram
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]
  have hpsd : (t ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) - gram P).PosSemidef := by
    rw [hH.posSemidef_iff_eigenvalues_nonneg]
    intro i
    have h1 := hH.mulVec_eigenvectorBasis i
    have h2 : (gram P).mulVec (hH.eigenvectorBasis i) =
        (t ^ 2 - hH.eigenvalues i) • ⇑(hH.eigenvectorBasis i) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
      rw [sub_smul, ← h1]
      abel
    have h3 : ⇑(hH.eigenvectorBasis i) ≠ 0 := by
      intro h
      have h4 := hH.eigenvectorBasis.orthonormal.1 i
      have h5 : hH.eigenvectorBasis i = 0 := by
        ext k
        exact congrFun h k
      rw [h5, norm_zero] at h4
      exact zero_ne_one h4
    have h6 := eigenvalue_le hP hP' hrow hcol h3 h2
    simp only [Pi.zero_apply]
    linarith
  have h1 := hpsd.dotProduct_mulVec_nonneg (v : Fin n → ℝ)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, star_trivial, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h1
  have h2 : (v : Fin n → ℝ) ⬝ᵥ (gram P).mulVec v = P.mulVec v ⬝ᵥ P.mulVec v := by
    have h3 : (gram P).mulVec v = Pᵀ.mulVec (P.mulVec v) := by
      ext i
      rw [gram_mulVec, hv, mul_zero, sub_zero]
    rw [h3, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h2] at h1
  have e1 : ‖v‖ ^ 2 = (v : Fin n → ℝ) ⬝ᵥ v := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  have e2 : ‖(WithLp.toLp 2 (P.mulVec v) : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      P.mulVec v ⬝ᵥ P.mulVec v := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg hP.nonneg (norm_nonneg _))).2
  rw [mul_pow, e1, e2]
  linarith

theorem secondValue_le [NeZero n] {t : ℝ} (hP : Contr P t) (hP' : Contr Pᵀ t)
    (hrow : ∀ i, ∑ j, P i j = 1) (hcol : ∀ j, ∑ i, P i j = 1) : secondValue P ≤ t :=
  csInf_le ⟨0, fun _ hc => hc.1⟩ ⟨hP.nonneg, norm_mulVec_le hP hP' hrow hcol⟩

theorem le_secondValue [NeZero n] {t : ℝ} (hP : Contr P t) (hP' : Contr Pᵀ t)
    (hrow : ∀ i, ∑ j, P i j = 1) (hcol : ∀ j, ∑ i, P i j = 1) {v : Fin n → ℝ} (hv0 : v ≠ 0)
    (hv : ∑ i, v i = 0) (hval : P.mulVec v = t • v) : t ≤ secondValue P := by
  refine le_csInf ⟨t, hP.nonneg, norm_mulVec_le hP hP' hrow hcol⟩ ?_
  rintro c ⟨-, hc⟩
  have h1 := hc (WithLp.toLp 2 v) hv
  have h2 : (WithLp.toLp 2 (P.mulVec v) : EuclideanSpace ℝ (Fin n)) = t • WithLp.toLp 2 v := by
    rw [hval]
    rfl
  have h3 : 0 < ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ := by
    rw [norm_pos_iff]
    intro h
    exact hv0 (congrArg (fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) h)
  change ‖(WithLp.toLp 2 (P.mulVec v) : EuclideanSpace ℝ (Fin n))‖ ≤ _ at h1
  rw [h2, norm_smul, Real.norm_of_nonneg hP.nonneg] at h1
  exact le_of_mul_le_mul_right h1 h3

end SinkhornUniform

import LaplacianSignedForts.Statement

set_option autoImplicit false

/-!
# The eigenvector test for a symmetric matrix

For a symmetric `A`, the pair `(A, B)` is controllable if and only if `Bᵀ` kills no eigenvector
of `A`. The eigenvalues and the eigenvectors are real.
-/

namespace LaplacianSignedForts

open Matrix Polynomial

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Cayley–Hamilton: if `C A ^ k` kills `x` for all `k < n`, then it does for every `k`. -/
theorem mulVec_pow_eq_zero {p : Type*} {A : Matrix n n ℝ} {C : Matrix p n ℝ} {x : n → ℝ}
    (h : ∀ k < Fintype.card n, (C * A ^ k) *ᵥ x = 0) (k : ℕ) : (C * A ^ k) *ᵥ x = 0 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim x 0, mulVec_zero]
  have hdeg : (X ^ k %ₘ A.charpoly).natDegree < Fintype.card n := by
    rw [← A.charpoly_natDegree_eq_dim]
    refine natDegree_modByMonic_lt _ A.charpoly_monic fun h1 => ?_
    have := A.charpoly_natDegree_eq_dim
    rw [h1, natDegree_one] at this
    exact Fintype.card_ne_zero this.symm
  rw [Matrix.pow_eq_aeval_mod_charpoly, aeval_eq_sum_range' hdeg, Matrix.mul_sum,
    Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Matrix.mul_smul, smul_mulVec, h j (Finset.mem_range.1 hj), smul_zero]

/-- A nonzero subspace invariant under a symmetric matrix contains an eigenvector. -/
theorem exists_eigenvector_of_invariant {A : Matrix n n ℝ} (hA : A.IsSymm)
    (U : Submodule ℝ (EuclideanSpace ℝ n)) (hU : ∀ x ∈ U, A.toEuclideanLin x ∈ U) (hne : U ≠ ⊥) :
    ∃ x ∈ U, x ≠ 0 ∧ ∃ μ : ℝ, A.toEuclideanLin x = μ • x := by
  have hsymm : (A.toEuclideanLin).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.2
      ((conjTranspose_eq_transpose_of_trivial A).trans hA)
  by_contra hcon
  push Not at hcon
  have hbot := (hsymm.restrict_invariant hU).subsingleton_of_no_eigenvalue_finiteDimensional
    fun μ => by
      rw [Submodule.eq_bot_iff]
      intro y hy
      rw [Module.End.mem_eigenspace_iff] at hy
      by_contra h0
      exact hcon y y.2 (fun h => h0 (Subtype.ext h)) μ (by simpa using congrArg Subtype.val hy)
  exact hne (Submodule.subsingleton_iff_eq_bot.1 hbot)

/-- **The eigenvector test.** For a symmetric `A` the pair `(A, B)` is controllable if and only if
no eigenvector of `A` is killed by `Bᵀ`. -/
theorem controllable_iff [Fintype m] {A : Matrix n n ℝ} (hA : A.IsSymm) (B : Matrix n m ℝ) :
    Controllable A B ↔
      ∀ (μ : ℝ) (x : n → ℝ), A *ᵥ x = μ • x → Bᵀ *ᵥ x = 0 → x = 0 := by
  have hpow : ∀ k : ℕ, (A ^ k * B)ᵀ = Bᵀ * A ^ k := fun k => by
    rw [transpose_mul, transpose_pow, hA.eq]
  -- controllable exactly when the transposed Kalman matrix is injective
  have key : Controllable A B ↔
      ∀ x : n → ℝ, (∀ k < Fintype.card n, (Bᵀ * A ^ k) *ᵥ x = 0) → x = 0 := by
    rw [Controllable, ← Matrix.rank_transpose, Matrix.rank]
    set T := (Matrix.of fun (i : n) (j : Fin (Fintype.card n) × m) =>
      (A ^ (j.1 : ℕ) * B) i j.2)ᵀ.mulVecLin with hT
    have hker : ∀ x, T x = 0 ↔ ∀ k < Fintype.card n, (Bᵀ * A ^ k) *ᵥ x = 0 := fun x => by
      constructor
      · intro h k hk
        rw [← hpow]
        ext j
        exact congrFun h (⟨k, hk⟩, j)
      · intro h
        ext ⟨k, j⟩
        have := congrFun (h k k.2) j
        rw [← hpow] at this
        exact this
    simp only [← hker]
    rw [← LinearMap.ker_eq_bot', LinearMap.ker_eq_bot]
    have hrank := T.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card] at hrank
    constructor
    · intro h
      rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero (R := ℝ)]
      omega
    · intro h
      rw [LinearMap.finrank_range_of_inj h, Module.finrank_fintype_fun_eq_card]
  rw [key]
  constructor
  · intro h μ x hx hB
    have hk : ∀ k : ℕ, (A ^ k) *ᵥ x = μ ^ k • x := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mulVec_mulVec, hx, mulVec_smul, ih, smul_smul, pow_succ']
    refine h x fun k _ => ?_
    rw [← mulVec_mulVec, hk, mulVec_smul, hB, smul_zero]
  · intro h x hx
    let U : Submodule ℝ (EuclideanSpace ℝ n) := ⨅ k : ℕ,
      LinearMap.ker ((Bᵀ * A ^ k).mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap)
    have hU : ∀ y, y ∈ U ↔ ∀ k : ℕ, (Bᵀ * A ^ k) *ᵥ (WithLp.ofLp y) = 0 := fun y => by
      simp only [U, Submodule.mem_iInf, LinearMap.mem_ker]
      rfl
    have hinv : ∀ y ∈ U, A.toEuclideanLin y ∈ U := fun y hy => by
      rw [hU] at hy ⊢
      intro k
      have := hy (k + 1)
      rw [pow_succ, ← Matrix.mul_assoc, ← mulVec_mulVec] at this
      simpa using this
    have hbot : U = ⊥ := by
      by_contra hne
      obtain ⟨y, hyU, hy0, μ, hμ⟩ := exists_eigenvector_of_invariant hA U hinv hne
      refine hy0 ?_
      have h1 : A *ᵥ (WithLp.ofLp y) = μ • WithLp.ofLp y := by
        simpa using congrArg WithLp.ofLp hμ
      have h2 := h μ _ h1 (by simpa using (hU y).1 hyU 0)
      ext i
      simpa using congrFun h2 i
    have hmem : WithLp.toLp 2 x ∈ U := (hU _).2 fun k => mulVec_pow_eq_zero hx k
    rw [hbot, Submodule.mem_bot] at hmem
    simpa using congrArg WithLp.ofLp hmem

end LaplacianSignedForts

import OutputFeedbackGap.Sanity

set_option autoImplicit false

/-!
# The eigenvector test for observability and controllability

If `C` kills no complex eigenvector of `A`, then `(A, C)` is observable. The unobservable subspace
is invariant under `A`, so over `ℂ` it contains an eigenvector unless it is zero.
-/

namespace OutputFeedbackGap

open Matrix Polynomial

variable {n p : Type*} [Fintype n] [DecidableEq n]

/-- Cayley–Hamilton: if `C A ^ k` kills `v` for all `k < n`, then it does for every `k`. -/
theorem mulVec_pow_eq_zero {A : Matrix n n ℝ} {C : Matrix p n ℝ} {v : n → ℝ}
    (h : ∀ k < Fintype.card n, (C * A ^ k) *ᵥ v = 0) (k : ℕ) : (C * A ^ k) *ᵥ v = 0 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim v 0, mulVec_zero]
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

theorem toComplex_mul {l m r : Type*} [Fintype m] (M : Matrix l m ℝ) (N : Matrix m r ℝ) :
    toComplex (M * N) = toComplex M * toComplex N :=
  Matrix.map_mul (f := Complex.ofRealHom)

theorem toComplex_pow (A : Matrix n n ℝ) (k : ℕ) : toComplex (A ^ k) = toComplex A ^ k :=
  Matrix.map_pow (f := Complex.ofRealHom) A k

omit [DecidableEq n] in
theorem toComplex_mulVec {l : Type*} (M : Matrix l n ℝ) (v : n → ℝ) :
    toComplex M *ᵥ (fun i => (v i : ℂ)) = fun i => ((M *ᵥ v) i : ℂ) := by
  ext i
  simp [mulVec, dotProduct]

/-- The eigenvector test for observability. -/
theorem observable_of_eigenvector {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    (h : ∀ (z : ℂ) (v : n → ℂ), toComplex A *ᵥ v = z • v → toComplex C *ᵥ v = 0 → v = 0) :
    Observable A C := by
  let U : Submodule ℂ (n → ℂ) :=
    ⨅ k : ℕ, LinearMap.ker (toComplex (C * A ^ k)).mulVecLin
  have hU : ∀ v, v ∈ U ↔ ∀ k : ℕ, toComplex (C * A ^ k) *ᵥ v = 0 := fun v => by
    simp [U, Submodule.mem_iInf, LinearMap.mem_ker]
  have hinv : ∀ v ∈ U, (toComplex A).mulVecLin v ∈ U := fun v hv => by
    rw [hU] at hv ⊢
    intro k
    rw [mulVecLin_apply, mulVec_mulVec, ← toComplex_mul, Matrix.mul_assoc, ← pow_succ]
    exact hv (k + 1)
  have hbot : U = ⊥ := by
    by_contra hne
    have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 hne
    obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue ((toComplex A).mulVecLin.restrict hinv)
    obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
    have h1 := congrArg Subtype.val hv.apply_eq_smul
    have h2 : toComplex C *ᵥ (v : n → ℂ) = 0 := by simpa using (hU v).1 v.2 0
    exact hv.2 (Subtype.ext (h z v (by simpa using h1) h2))
  rw [Observable, Matrix.rank]
  refine (LinearMap.finrank_range_of_inj ?_).trans (Module.finrank_fintype_fun_eq_card ℝ)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h0 : ∀ k, (C * A ^ k) *ᵥ v = 0 := mulVec_pow_eq_zero fun k hk => by
    ext i
    exact congrFun hv (⟨k, hk⟩, i)
  have h1 : (fun i => (v i : ℂ)) ∈ U := (hU _).2 fun k => by
    rw [toComplex_mulVec, h0]
    ext i
    simp
  rw [hbot, Submodule.mem_bot] at h1
  ext i
  simpa using congrFun h1 i

/-- The eigenvector test for controllability. -/
theorem controllable_of_eigenvector [Fintype p] {A : Matrix n n ℝ} {B : Matrix n p ℝ}
    (h : ∀ (z : ℂ) (v : n → ℂ), toComplex Aᵀ *ᵥ v = z • v → toComplex Bᵀ *ᵥ v = 0 → v = 0) :
    Controllable A B := by
  have := (observable_iff_controllable_transpose Aᵀ Bᵀ).1 (observable_of_eigenvector h)
  rwa [transpose_transpose, transpose_transpose] at this

end OutputFeedbackGap

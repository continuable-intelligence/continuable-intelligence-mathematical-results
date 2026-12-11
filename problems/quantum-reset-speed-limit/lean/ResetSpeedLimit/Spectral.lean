import ResetSpeedLimit.Positivity

/-!
# Ordered eigenvalues

Monotonicity of the ordered eigenvalues under a comparison up to an isometry, and the converse
construction of the unitary from the eigenbases.
-/

set_option autoImplicit false
set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false

open Set
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

namespace ResetSpeedLimit

section Symmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- The quadratic form in the eigenbasis. -/
theorem re_inner_eq_sum {N : ℕ} {D : E →ₗ[𝕜] E} (hD : D.IsSymmetric)
    (hN : Module.finrank 𝕜 E = N) (x : E) :
    RCLike.re ⟪x, D x⟫_𝕜 =
      ∑ i, hD.eigenvalues hN i * ‖⟪hD.eigenvectorBasis hN i, x⟫_𝕜‖ ^ 2 := by
  rw [← (hD.eigenvectorBasis hN).sum_inner_mul_inner x (D x), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hD (hD.eigenvectorBasis hN i) x, hD.apply_eigenvectorBasis hN i, inner_smul_left,
    RCLike.conj_ofReal, mul_left_comm, ← inner_conj_symm x, RCLike.conj_mul,
    ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- Ordered eigenvalues are monotone, up to a positive factor and an isometry. -/
theorem mul_eigenvalues_le {N : ℕ} {D S : E →ₗ[𝕜] E} (hD : D.IsSymmetric) (hS : S.IsSymmetric)
    (hN : Module.finrank 𝕜 E = N) (J : E →ₗ[𝕜] E) (hJ : ∀ x, ‖J x‖ = ‖x‖) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ x, e * RCLike.re ⟪x, D x⟫_𝕜 ≤ RCLike.re ⟪J x, S (J x)⟫_𝕜) (k : Fin N) :
    e * hD.eigenvalues hN k ≤ hS.eigenvalues hN k := by
  let b := hD.eigenvectorBasis hN
  let c := hS.eigenvectorBasis hN
  let f : E →ₗ[𝕜] ({i : Fin N // i ≠ k} → 𝕜) := LinearMap.pi fun i =>
    if k < i.1 then (innerSL 𝕜 (b i.1)).toLinearMap
    else (innerSL 𝕜 (c i.1)).toLinearMap ∘ₗ J
  have dim : Module.finrank 𝕜 ({i : Fin N // i ≠ k} → 𝕜) < Module.finrank 𝕜 E := by
    rw [Module.finrank_fintype_fun_eq_card, hN]
    have := Fintype.card_subtype_lt (p := fun i : Fin N => i ≠ k) (x := k) (by simp)
    simpa using this
  obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := f) dim)
  have hb : ∀ i, k < i → ⟪b i, x⟫_𝕜 = 0 := fun i hi => by
    have := congrFun (LinearMap.mem_ker.1 hx) ⟨i, hi.ne'⟩
    simpa [f, hi] using this
  have hc : ∀ i, i < k → ⟪c i, J x⟫_𝕜 = 0 := fun i hi => by
    have := congrFun (LinearMap.mem_ker.1 hx) ⟨i, hi.ne⟩
    simpa [f, hi.not_gt] using this
  have low : hD.eigenvalues hN k * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D x⟫_𝕜 := by
    rw [re_inner_eq_sum hD hN, ← b.sum_sq_norm_inner_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases le_or_gt i k with hi | hi
    · exact mul_le_mul_of_nonneg_right (hD.eigenvalues_antitone hN hi) (sq_nonneg _)
    · simp [b, hb i hi]
  have upp : RCLike.re ⟪J x, S (J x)⟫_𝕜 ≤ hS.eigenvalues hN k * ‖x‖ ^ 2 := by
    rw [re_inner_eq_sum hS hN, ← hJ x, ← c.sum_sq_norm_inner_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases le_or_gt k i with hi | hi
    · exact mul_le_mul_of_nonneg_right (hS.eigenvalues_antitone hN hi) (sq_nonneg _)
    · simp [c, hc i hi]
  have n0 : 0 < ‖x‖ ^ 2 := by positivity
  have := (mul_le_mul_of_nonneg_left low he).trans ((h x).trans upp)
  rw [← mul_assoc] at this
  exact le_of_mul_le_mul_right this n0

end Symmetric

variable {n : Type} [Fintype n] [DecidableEq n]

theorem re_inner_toEuclideanLin (A : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    (⟪x, Matrix.toEuclideanLin A x⟫_ℂ).re = quad x.ofLp A := by
  rw [quad_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

theorem sqNorm_eq (x : EuclideanSpace ℂ n) : sqNorm x.ofLp = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, sqNorm]

theorem quad_conj (U X : Matrix n n ℂ) (v : n → ℂ) :
    quad v (U.conjTranspose * X * U) = quad (U.mulVec v) X := by
  rw [quad_apply, quad_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.star_mulVec, Matrix.dotProduct_mulVec _ U.conjTranspose]

/-- Monotonicity of the ordered eigenvalues of matrices under unitary conjugation. -/
theorem mul_eigenvalues₀_le {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    {U : Matrix n n ℂ} (hU : U.conjTranspose * U = 1) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ v, e * quad v ρ ≤ quad v (U.conjTranspose * σ * U)) (i : Fin (Fintype.card n)) :
    e * hρ.eigenvalues₀ i ≤ hσ.eigenvalues₀ i := by
  refine mul_eigenvalues_le (𝕜 := ℂ) (Matrix.isSymmetric_toEuclideanLin_iff.mpr hρ)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hσ) finrank_euclideanSpace
    (Matrix.toEuclideanLin U) (fun x => ?_) he (fun x => ?_) i
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← sqNorm_eq, ← sqNorm_eq, ← quad_one, ← quad_one]
    have := quad_conj U 1 x.ofLp
    rw [mul_one, hU] at this
    exact this.symm
  · have a := h x.ofLp
    rw [quad_conj] at a
    change e * (⟪x, Matrix.toEuclideanLin ρ x⟫_ℂ).re ≤
      (⟪Matrix.toEuclideanLin U x, Matrix.toEuclideanLin σ (Matrix.toEuclideanLin U x)⟫_ℂ).re
    rw [re_inner_toEuclideanLin, re_inner_toEuclideanLin]
    exact a

/-- The unitary that aligns the eigenbases. -/
theorem exists_unitary {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) {e : ℝ}
    (h : ∀ i, e * hρ.eigenvalues₀ i ≤ hσ.eigenvalues₀ i) :
    ∃ W : Matrix n n ℂ, W ∈ unitary (Matrix n n ℂ) ∧ e • ρ ≤ W.conjTranspose * σ * W := by
  let P : Matrix n n ℂ := hρ.eigenvectorUnitary
  let Q : Matrix n n ℂ := hσ.eigenvectorUnitary
  have hP : P ∈ unitary (Matrix n n ℂ) := hρ.eigenvectorUnitary.2
  have hQ : Q ∈ unitary (Matrix n n ℂ) := hσ.eigenvectorUnitary.2
  have sρ : ρ = P * Matrix.diagonal (fun j => (hρ.eigenvalues j : ℂ)) * star P :=
    hρ.spectral_theorem
  have sσ : σ = Q * Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ)) * star Q :=
    hσ.spectral_theorem
  refine ⟨Q * star P, mul_mem hQ (Unitary.star_mem hP), ?_⟩
  have c : (Q * star P).conjTranspose * σ * (Q * star P) =
      P * Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ)) * star P := by
    conv_lhs => rw [sσ]
    rw [← Matrix.star_eq_conjTranspose, star_mul, star_star]
    have q : star Q * Q = 1 := (Unitary.mem_iff.1 hQ).1
    calc _ = P * (star Q * Q) * Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ)) *
          (star Q * Q) * star P := by simp only [mul_assoc]
      _ = _ := by rw [q, mul_one, mul_one]
  rw [c]
  have d : P * Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ)) * star P - e • ρ =
      P * Matrix.diagonal (fun j => ((hσ.eigenvalues j - e * hρ.eigenvalues j : ℝ) : ℂ)) *
        P.conjTranspose := by
    conv_lhs => rw [sρ]
    rw [← Matrix.star_eq_conjTranspose, ← Matrix.smul_mul, ← Matrix.mul_smul, ← sub_mul,
      ← mul_sub, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
    congr 3
    ext j
    simp
  rw [Matrix.le_iff, d]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same (Matrix.PosSemidef.diagonal fun j => ?_) P
  have := h ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j)
  have : e * hρ.eigenvalues j ≤ hσ.eigenvalues j := this
  exact Complex.zero_le_real.2 (sub_nonneg.2 this)

end ResetSpeedLimit

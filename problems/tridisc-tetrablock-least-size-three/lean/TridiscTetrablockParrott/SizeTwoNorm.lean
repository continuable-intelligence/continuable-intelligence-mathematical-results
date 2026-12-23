import TridiscTetrablockParrott.SizeTwoCalc
import TridiscTetrablockParrott.SizeTwoEig

/-!
# Size at most two: positivity of `P ⊗ 1` and coefficient bounds

`τ = Matrix.toEuclideanCLM` identifies `k × k` matrices with operators on `ℂᵏ`; `sc A` is the
block matrix with blocks `A i j • 1` on `H`, so that `blockOp (sc A) = A ⊗ 1` on `Hᵏ`.
A positive operator on `ℂᵏ` is `Lᴴ L` (through `CFC.sqrt`); then the form of `Lᴴ L ⊗ 1` is
`‖(L ⊗ 1) η‖²`, and it dominates the form of `Lᴴ L` at the vector `(⟪s, η j⟫)_j` up to `‖s‖²`.
-/

set_option autoImplicit false

open scoped ComplexConjugate InnerProductSpace Matrix

namespace TridiscTetrablockParrott.SizeTwo

section Euclid

variable {k : ℕ}

/-- `τ`, the operator of a matrix on `ℂᵏ`. -/
noncomputable abbrev tau (M : Matrix (Fin k) (Fin k) ℂ) :
    EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k) :=
  Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) M

theorem inner_tau (M : Matrix (Fin k) (Fin k) ℂ) (w u : EuclideanSpace ℂ (Fin k)) :
    ⟪w, tau M u⟫_ℂ = ∑ i, ∑ j, conj (w i) * M i j * u j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (tau M u) i = ∑ j, M i j * u j := rfl
  rw [h, RCLike.inner_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

end Euclid

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An operator bounded by `c` on all matrix coefficients has norm at most `c`. -/
theorem norm_le_of_inner {L : E →L[ℂ] E} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u w : E, ‖⟪w, L u⟫_ℂ‖ ≤ c * ‖u‖ * ‖w‖) : ‖L‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun u => ?_
  have h1 := h u (L u)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h1
  by_cases h0 : ‖L u‖ = 0
  · rw [h0]; positivity
  have hpos : 0 < ‖L u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  nlinarith

/-- **A positive operator is `L⋆ L`.** -/
theorem exists_eq_star_mul_self [CompleteSpace E] {P : E →L[ℂ] E} (hP : star P = P)
    (hpos : ∀ x, 0 ≤ RCLike.re ⟪x, P x⟫_ℂ) : ∃ L : E →L[ℂ] E, P = star L * L := by
  have hP0 : 0 ≤ P := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨hP, fun x => ?_⟩
    have := hpos x
    rwa [← inner_conj_symm, RCLike.conj_re] at this
  refine ⟨CFC.sqrt P, ?_⟩
  rw [(CFC.sqrt_nonneg P).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self P hP0]

end Hilbert

section Tensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {k : ℕ}

/-- The block matrix `(A i j • 1)`. -/
noncomputable def sc (A : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin k) (Fin k) (H →L[ℂ] H) :=
  A.map (algebraMap ℂ (H →L[ℂ] H))

theorem sc_mul (M N : Matrix (Fin k) (Fin k) ℂ) : (sc (M * N) : Matrix _ _ (H →L[ℂ] H)) =
    sc M * sc N :=
  Matrix.map_mul

theorem sc_one : (sc (1 : Matrix (Fin k) (Fin k) ℂ) : Matrix _ _ (H →L[ℂ] H)) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem sc_sub (M N : Matrix (Fin k) (Fin k) ℂ) : (sc (M - N) : Matrix _ _ (H →L[ℂ] H)) =
    sc M - sc N :=
  Matrix.map_sub _ (map_sub _) _ _

theorem sc_conjTranspose [CompleteSpace H] (A : Matrix (Fin k) (Fin k) ℂ) :
    (sc A : Matrix _ _ (H →L[ℂ] H))ᴴ = sc Aᴴ := by
  ext i j : 1
  simp only [sc, Matrix.conjTranspose_apply, Matrix.map_apply]
  rw [← algebraMap_star_comm]

theorem blockOp_sc_apply (A : Matrix (Fin k) (Fin k) ℂ) (x : PiLp 2 (fun _ : Fin k => H))
    (i : Fin k) : blockOp (sc A) x i = ∑ j, A i j • x j := by
  rw [blockOp_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [sc, Algebra.algebraMap_eq_smul_one]

theorem star_blockOp_sc [CompleteSpace H] (A : Matrix (Fin k) (Fin k) ℂ) :
    star (blockOp (sc A : Matrix _ _ (H →L[ℂ] H))) = blockOp (sc Aᴴ) := by
  rw [star_blockOp, sc_conjTranspose]

/-- The form of `Lᴴ L ⊗ 1` is `‖(L ⊗ 1) η‖²`. -/
theorem re_inner_blockOp_sc_mul [CompleteSpace H] (L : Matrix (Fin k) (Fin k) ℂ)
    (η : PiLp 2 (fun _ : Fin k => H)) :
    RCLike.re ⟪η, blockOp (sc (Lᴴ * L) : Matrix _ _ (H →L[ℂ] H)) η⟫_ℂ =
      ‖blockOp (sc L : Matrix _ _ (H →L[ℂ] H)) η‖ ^ 2 := by
  rw [sc_mul, blockOp_mul, ← star_blockOp_sc, clm_mul_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq]

theorem re_inner_tau_mul (L : Matrix (Fin k) (Fin k) ℂ) (u : EuclideanSpace ℂ (Fin k)) :
    RCLike.re ⟪u, tau (Lᴴ * L) u⟫_ℂ = ‖tau L u‖ ^ 2 := by
  have h : tau (Lᴴ * L) = star (tau L) * tau L := by
    simp only [tau, map_mul, ← Matrix.star_eq_conjTranspose, map_star]
  rw [h, clm_mul_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq]

/-- **Positivity of `P ⊗ 1` against a covector.** For `P = Lᴴ L` and `u j = ⟪s, η j⟫`,
the form of `P` at `u` is at most `‖s‖²` times the form of `P ⊗ 1` at `η`. -/
theorem re_inner_le_tensor [CompleteSpace H] (L : Matrix (Fin k) (Fin k) ℂ) (s : H)
    (η : PiLp 2 (fun _ : Fin k => H)) :
    RCLike.re ⟪(WithLp.toLp 2 (fun j => ⟪s, η j⟫_ℂ) : EuclideanSpace ℂ (Fin k)),
        tau (Lᴴ * L) (WithLp.toLp 2 (fun j => ⟪s, η j⟫_ℂ))⟫_ℂ ≤
      ‖s‖ ^ 2 * RCLike.re ⟪η, blockOp (sc (Lᴴ * L) : Matrix _ _ (H →L[ℂ] H)) η⟫_ℂ := by
  rw [re_inner_tau_mul, re_inner_blockOp_sc_mul, EuclideanSpace.norm_sq_eq,
    PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  have hm : (tau L (WithLp.toLp 2 (fun j => ⟪s, η j⟫_ℂ))) m =
      ⟪s, blockOp (sc L : Matrix _ _ (H →L[ℂ] H)) η m⟫_ℂ := by
    rw [blockOp_sc_apply, inner_sum]
    change ∑ j, L m j * ⟪s, η j⟫_ℂ = _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right]
  rw [hm]
  have := norm_inner_le_norm (𝕜 := ℂ) s (blockOp (sc L : Matrix _ _ (H →L[ℂ] H)) η m)
  have h0 := norm_nonneg ⟪s, blockOp (sc L : Matrix _ _ (H →L[ℂ] H)) η m⟫_ℂ
  rw [← mul_pow]
  exact pow_le_pow_left₀ h0 this 2

/-- If `1 − Aᴴ A = Kᴴ K` then `A ⊗ 1` is a contraction. -/
theorem norm_blockOp_sc_le_one [CompleteSpace H] {A K : Matrix (Fin k) (Fin k) ℂ}
    (hK : 1 - Aᴴ * A = Kᴴ * K) :
    ‖blockOp (sc A : Matrix _ _ (H →L[ℂ] H))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have h := re_inner_blockOp_sc_mul (H := H) K x
  rw [← hK, sc_sub, sc_one, sc_mul, blockOp_sub, blockOp_one, blockOp_mul,
    ← star_blockOp_sc,
    sub_apply, one_apply_eq_self, inner_sub_right, map_sub, clm_mul_apply,
    ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h
  have h2 : ‖blockOp (sc A : Matrix _ _ (H →L[ℂ] H)) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg ‖blockOp (sc K : Matrix _ _ (H →L[ℂ] H)) x‖]
  nlinarith [norm_nonneg (blockOp (sc A : Matrix _ _ (H →L[ℂ] H)) x), norm_nonneg x]

end Tensor

end TridiscTetrablockParrott.SizeTwo

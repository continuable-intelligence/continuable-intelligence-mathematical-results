import Mathlib

set_option autoImplicit false

/-!
# Bounds for singular values from subspaces, and perturbation
-/

namespace ToeplitzSplitting

open Module LinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- `‖T x‖² = ∑ σ_j² |x_j|²` in the basis of right singular vectors. -/
theorem norm_sq_eq_sum (T : E →ₗ[ℂ] F) (x : E) :
    ‖T x‖ ^ 2 = ∑ j : Fin (finrank ℂ E), T.singularValues j ^ 2 *
      ‖(T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).repr x j‖ ^ 2 := by
  set hT := T.isSymmetric_adjoint_comp_self
  set b := hT.eigenvectorBasis rfl
  have h1 : (‖T x‖ ^ 2 : ℝ) = RCLike.re (inner ℂ x ((adjoint T ∘ₗ T) x)) := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
  rw [h1, ← b.repr.inner_map_map, PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hT.eigenvectorBasis_apply_self_apply rfl x j, T.sq_singularValues_fin rfl j]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), show (RCLike.ofReal (hT.eigenvalues rfl j) : ℂ) *
    (b.repr x).ofLp j = (RCLike.ofReal (hT.eigenvalues rfl j) : ℂ) • (b.repr x).ofLp j from rfl,
    inner_smul_right]
  exact RCLike.re_ofReal_mul _ _

theorem norm_sq_eq_sum_repr (T : E →ₗ[ℂ] F) (x : E) :
    ‖x‖ ^ 2 = ∑ j : Fin (finrank ℂ E),
      ‖(T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).repr x j‖ ^ 2 := by
  rw [← (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).repr.norm_map x,
    EuclideanSpace.norm_sq_eq]

/-- A subspace of dimension larger than the number of linear conditions contains a solution. -/
theorem exists_mem_of_card_lt {m : ℕ} (V : Submodule ℂ E) (S : Finset (Fin m))
    (f : E →ₗ[ℂ] (Fin m → ℂ)) (h : S.card < finrank ℂ V) :
    ∃ x ∈ V, x ≠ 0 ∧ ∀ j ∈ S, f x j = 0 := by
  let g : V →ₗ[ℂ] (S → ℂ) := LinearMap.pi fun j => (LinearMap.proj (j : Fin m)) ∘ₗ f ∘ₗ V.subtype
  have hlt : finrank ℂ (S → ℂ) < finrank ℂ V := by simpa using h
  obtain ⟨x, hx, hx0⟩ :=
    (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := g) hlt)
  refine ⟨x, x.2, by simpa using hx0, fun j hj => ?_⟩
  exact congrFun (LinearMap.mem_ker.1 hx) ⟨j, hj⟩

/-- If `‖T x‖ ≥ d ‖x‖` on a subspace of dimension larger than `i`, then `σ_i ≥ d`. -/
theorem le_singularValues (T : E →ₗ[ℂ] F) (V : Submodule ℂ E) {d : ℝ} {i : ℕ}
    (hV : i < finrank ℂ V) (h : ∀ x ∈ V, d * ‖x‖ ≤ ‖T x‖) : d ≤ T.singularValues i := by
  by_contra! hd
  have hd0 : 0 < d := (T.singularValues_nonneg i).trans_lt hd
  have hiE : i < finrank ℂ E := hV.trans_le V.finrank_le
  let f : E →ₗ[ℂ] (Fin (finrank ℂ E) → ℂ) :=
    (WithLp.linearEquiv 2 ℂ (Fin (finrank ℂ E) → ℂ)).toLinearMap ∘ₗ
      (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).repr.toLinearEquiv.toLinearMap
  obtain ⟨x, hxV, hx0, hx⟩ := exists_mem_of_card_lt V (Finset.Iio ⟨i, hiE⟩) f (by simpa using hV)
  have h2 : ‖T x‖ ^ 2 ≤ T.singularValues i ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum T x, norm_sq_eq_sum_repr T x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : (j : ℕ) < i
    · have : (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).repr x j = 0 :=
        hx j (by simpa [Fin.lt_def] using hj)
      simp [this]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (T.singularValues_nonneg _)
        (T.singularValues_antitone (not_lt.1 hj)) 2) (by positivity)
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have h3 : ‖T x‖ ≤ T.singularValues i * ‖x‖ := by
    rw [← mul_pow] at h2
    exact le_of_sq_le_sq h2 (mul_nonneg (T.singularValues_nonneg _) hxn.le)
  nlinarith [h x hxV]

/-- If `‖T x‖ ≤ τ ‖x‖` on a subspace of dimension at least `dim E - i`, then `σ_i ≤ τ`. -/
theorem singularValues_le (T : E →ₗ[ℂ] F) (V : Submodule ℂ E) {τ : ℝ} (hτ : 0 ≤ τ) {i : ℕ}
    (hV : finrank ℂ E ≤ i + finrank ℂ V) (h : ∀ x ∈ V, ‖T x‖ ≤ τ * ‖x‖) :
    T.singularValues i ≤ τ := by
  rcases le_or_gt (finrank ℂ E) i with hi | hiE
  · rwa [T.singularValues_of_finrank_le hi]
  by_contra! hd
  let f : E →ₗ[ℂ] (Fin (finrank ℂ E) → ℂ) :=
    (WithLp.linearEquiv 2 ℂ (Fin (finrank ℂ E) → ℂ)).toLinearMap ∘ₗ
      (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).repr.toLinearEquiv.toLinearMap
  obtain ⟨x, hxV, hx0, hx⟩ := exists_mem_of_card_lt V (Finset.Ioi ⟨i, hiE⟩) f (by
    simp only [Fin.card_Ioi]; omega)
  have h2 : T.singularValues i ^ 2 * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
    rw [norm_sq_eq_sum T x, norm_sq_eq_sum_repr T x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : i < (j : ℕ)
    · have : (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).repr x j = 0 :=
        hx j (by simpa [Fin.lt_def] using hj)
      simp [this]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (T.singularValues_nonneg _)
        (T.singularValues_antitone (not_lt.1 hj)) 2) (by positivity)
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have h3 : T.singularValues i * ‖x‖ ≤ ‖T x‖ := by
    rw [← mul_pow] at h2
    exact le_of_sq_le_sq h2 (norm_nonneg _)
  nlinarith [h x hxV]

/-- There is a subspace of dimension at least `dim E - i` on which `‖T x‖ ≤ σ_i ‖x‖`. -/
theorem exists_subspace_le (T : E →ₗ[ℂ] F) (i : ℕ) :
    ∃ V : Submodule ℂ E, finrank ℂ E ≤ i + finrank ℂ V ∧
      ∀ x ∈ V, ‖T x‖ ≤ T.singularValues i * ‖x‖ := by
  rcases le_or_gt (finrank ℂ E) i with hi | hiE
  · exact ⟨⊥, by omega, by simp⟩
  let f : E →ₗ[ℂ] (Fin i → ℂ) := LinearMap.pi fun j =>
    (LinearMap.proj (⟨j, j.2.trans hiE⟩ : Fin (finrank ℂ E))) ∘ₗ
    (WithLp.linearEquiv 2 ℂ (Fin (finrank ℂ E) → ℂ)).toLinearMap ∘ₗ
      (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).repr.toLinearEquiv.toLinearMap
  refine ⟨LinearMap.ker f, ?_, fun x hx => ?_⟩
  · have h1 := f.finrank_range_add_finrank_ker
    have h2 : finrank ℂ (LinearMap.range f) ≤ i := by
      simpa using (LinearMap.range f).finrank_le
    omega
  · have h2 : ‖T x‖ ^ 2 ≤ T.singularValues i ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_sq_eq_sum T x, norm_sq_eq_sum_repr T x, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : (j : ℕ) < i
      · have : (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl).repr x j = 0 :=
          congrFun (LinearMap.mem_ker.1 hx) ⟨j, hj⟩
        simp [this]
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (T.singularValues_nonneg _)
          (T.singularValues_antitone (not_lt.1 hj)) 2) (by positivity)
    rw [← mul_pow] at h2
    exact le_of_sq_le_sq h2 (mul_nonneg (T.singularValues_nonneg _) (norm_nonneg _))

/-- Weyl's inequality: `σ_i(S) ≤ σ_i(T) + ε` if `‖S x‖ ≤ ‖T (P x)‖ + ε ‖x‖` for an isometry `P`. -/
theorem singularValues_le_add (S T : E →ₗ[ℂ] F) (P : E ≃ₗᵢ[ℂ] E) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x, ‖S x‖ ≤ ‖T (P x)‖ + ε * ‖x‖) (i : ℕ) :
    S.singularValues i ≤ T.singularValues i + ε := by
  obtain ⟨V, hV, hVT⟩ := exists_subspace_le T i
  refine singularValues_le S (V.map P.symm.toLinearEquiv.toLinearMap)
    (add_nonneg (T.singularValues_nonneg _) hε) ?_ ?_
  · rwa [LinearEquiv.finrank_map_eq]
  · rintro _ ⟨y, hy, rfl⟩
    have h1 := h (P.symm y)
    rw [P.apply_symm_apply, P.symm.norm_map] at h1
    have h2 := hVT y hy
    change ‖S (P.symm y)‖ ≤ _ * ‖P.symm y‖
    rw [P.symm.norm_map]
    nlinarith

end ToeplitzSplitting

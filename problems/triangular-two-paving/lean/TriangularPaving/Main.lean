import TriangularPaving.Coloring
import TriangularPaving.Statement

set_option autoImplicit false

/-!
# The main theorem
-/

namespace TriangularPaving

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem compress_smul (z : ℂ) (A : Matrix ι ι ℂ) (S : Finset ι) :
    compress (z • A) S = z • compress A S := rfl

omit [Fintype ι] in
theorem norm_compress_conjTranspose (A : Matrix ι ι ℂ) (S : Finset ι) :
    ‖compress Aᴴ S‖ = ‖compress A S‖ := by
  rw [← l2_opNorm_conjTranspose (compress A S)]
  rfl

/-- The norm of a matrix is attained. -/
theorem exists_attain {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] (B : Matrix κ κ ℂ) :
    ∃ x : EuclideanSpace ℂ κ, ‖x‖ = 1 ∧ ‖B‖ ≤ ‖toEuclideanCLM (𝕜 := ℂ) B x‖ := by
  have hne : (Metric.sphere (0 : EuclideanSpace ℂ κ) 1).Nonempty :=
    ⟨EuclideanSpace.single (Classical.arbitrary κ) 1, by simp⟩
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ κ) 1).exists_isMaxOn hne
    (toEuclideanCLM (𝕜 := ℂ) B).continuous.norm.continuousOn
  refine ⟨x, by simpa using hx, ?_⟩
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    have h1 : ((‖y‖⁻¹ : ℝ) : ℂ) • y ∈ Metric.sphere (0 : EuclideanSpace ℂ κ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ hy0.ne']
    have h2 : ‖toEuclideanCLM (𝕜 := ℂ) B (((‖y‖⁻¹ : ℝ) : ℂ) • y)‖ ≤
        ‖toEuclideanCLM (𝕜 := ℂ) B x‖ := hmax h1
    rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_le_iff₀ hy0] at h2
    linarith

/-- If the norm is attained at `X`, then `X` is in the kernel of `‖A‖² - A* A`. -/
theorem adjoint_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (a : E →L[ℂ] E) {X : E} (h : ‖a X‖ = ‖a‖ * ‖X‖) :
    ContinuousLinearMap.adjoint a (a X) = ((‖a‖ ^ 2 : ℝ) : ℂ) • X := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
  refine le_antisymm ?_ (sq_nonneg _)
  have h1 : RCLike.re (inner ℂ (ContinuousLinearMap.adjoint a (a X))
      (((‖a‖ ^ 2 : ℝ) : ℂ) • X)) = ‖a‖ ^ 2 * ‖a X‖ ^ 2 := by
    rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    have : ((‖a‖ ^ 2 : ℝ) : ℂ) * ((‖a X‖ : ℂ)) ^ 2 = ((‖a‖ ^ 2 * ‖a X‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    exact (congrArg RCLike.re this).trans (RCLike.ofReal_re (K := ℂ) _)
  have h2 : ‖ContinuousLinearMap.adjoint a (a X)‖ ≤ ‖a‖ * ‖a X‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
    rw [LinearIsometryEquiv.norm_map]
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [norm_sub_sq (𝕜 := ℂ), h1, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    h]
  rw [h] at h3
  nlinarith

theorem toCLM_apply (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) (i : ι) :
    toEuclideanCLM (𝕜 := ℂ) A x i = (A *ᵥ x.ofLp) i := rfl

/-- The compression has smaller norm if no extremal vector lives in its coordinates. -/
theorem norm_compress_lt {A : Matrix ι ι ℂ} (h0 : A ≠ 0) (S : Finset ι)
    (hS : ∀ x : ι → ℂ, (Aᴴ * A) *ᵥ x = ((‖A‖ ^ 2 : ℝ) : ℂ) • x →
      (∀ i, i ∉ S → x i = 0 ∧ (A *ᵥ x) i = 0) → x = 0) : ‖compress A S‖ < ‖A‖ := by
  have hpos : 0 < ‖A‖ := norm_pos_iff.2 h0
  by_contra hcon
  push Not at hcon
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have : compress A ∅ = 0 := by
      ext i
      exact absurd i.2 (Finset.notMem_empty _)
    rw [this, norm_zero] at hcon
    linarith
  have : Nonempty S := hne.to_subtype
  obtain ⟨x, hx1, hx⟩ := exists_attain (compress A S)
  set X : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => if h : i ∈ S then x ⟨i, h⟩ else 0 with hX
  set a := toEuclideanCLM (𝕜 := ℂ) A with ha
  have hout : ∀ i, i ∉ S → X i = 0 := fun i hi => dif_neg hi
  have hin : ∀ i : S, X i = x i := fun i => dif_pos i.2
  have hsum : ∀ f : ι → ℝ, ∑ i, f i = ∑ i : S, f i + ∑ i ∈ Sᶜ, f i := fun f => by
    rw [← Finset.sum_add_sum_compl S f, ← Finset.sum_coe_sort S f]
  have hXn : ‖X‖ = 1 := by
    have h1 : ‖X‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hsum,
        Finset.sum_eq_zero (s := Sᶜ) fun i hi => by
          rw [hout i (Finset.mem_compl.1 hi), norm_zero, zero_pow two_ne_zero], add_zero]
      exact Finset.sum_congr rfl fun i _ => by rw [hin]
    rw [hx1] at h1
    nlinarith [norm_nonneg X]
  have hblock : ∀ i : S, a X i = toEuclideanCLM (𝕜 := ℂ) (compress A S) x i := fun i => by
    rw [ha, toCLM_apply, toCLM_apply, mulVec, mulVec, dotProduct, dotProduct,
      ← Finset.sum_add_sum_compl S, Finset.sum_eq_zero (s := Sᶜ) fun j hj => by
        rw [hout j (Finset.mem_compl.1 hj), mul_zero], add_zero, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun j _ => by rw [hin]; rfl
  have hle : ‖a X‖ ≤ ‖A‖ := by
    have := a.le_opNorm X
    rwa [hXn, mul_one] at this
  have hsq : ‖a X‖ ^ 2 = ‖toEuclideanCLM (𝕜 := ℂ) (compress A S) x‖ ^ 2 +
      ∑ i ∈ Sᶜ, ‖a X i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hsum]
    exact congrArg₂ _ (Finset.sum_congr rfl fun i _ => by rw [hblock]) rfl
  have hge : ‖A‖ ^ 2 ≤ ‖toEuclideanCLM (𝕜 := ℂ) (compress A S) x‖ ^ 2 :=
    pow_le_pow_left₀ hpos.le (hcon.trans hx) 2
  have hle2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hnn : 0 ≤ ∑ i ∈ Sᶜ, ‖a X i‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hrest : ∑ i ∈ Sᶜ, ‖a X i‖ ^ 2 = 0 := by linarith
  have hnorm : ‖a X‖ = ‖a‖ * ‖X‖ := by
    rw [hXn, mul_one]
    refine le_antisymm hle ?_
    exact le_of_sq_le_sq (by rw [hsq]; change ‖A‖ ^ 2 ≤ _; linarith) (norm_nonneg _)
  have hzero : ∀ i, i ∉ S → a X i = 0 := fun i hi => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 hrest i
      (Finset.mem_compl.2 hi)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have hker := adjoint_eq a hnorm
  have hadj : ContinuousLinearMap.adjoint a = toEuclideanCLM (𝕜 := ℂ) Aᴴ :=
    (map_star (toEuclideanCLM (𝕜 := ℂ) (n := ι)) A).symm
  have hker' : (Aᴴ * A) *ᵥ X.ofLp = ((‖A‖ ^ 2 : ℝ) : ℂ) • X.ofLp := by
    rw [hadj, ha] at hker
    have := congrArg WithLp.ofLp hker
    rw [← mulVec_mulVec]
    exact this
  have hX0 : X.ofLp = 0 := hS X.ofLp hker' fun i hi => ⟨hout i hi, hzero i hi⟩
  have : X = 0 := by
    ext i
    exact congrFun hX0 i
  rw [this, norm_zero] at hXn
  exact zero_ne_one hXn

/-- Two-paving of strictly lower triangular matrices, over any linearly ordered set of indices. -/
theorem exists_paving_lower {ι : Type*} [Fintype ι] [LinearOrder ι] {A : Matrix ι ι ℂ}
    (hA : ∀ i j, i ≤ j → A i j = 0) (h0 : A ≠ 0) :
    ∃ S : Finset ι, ‖compress A S‖ < ‖A‖ ∧ ‖compress A Sᶜ‖ < ‖A‖ := by
  have hpos : 0 < ‖A‖ := norm_pos_iff.2 h0
  have hne : ((‖A‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hpos 2).ne'
  let V : Submodule ℂ (ι → ℂ) :=
    LinearMap.ker (Matrix.mulVecLin (Aᴴ * A) - ((‖A‖ ^ 2 : ℝ) : ℂ) • LinearMap.id)
  have hmem : ∀ x, x ∈ V ↔ (Aᴴ * A) *ᵥ x = ((‖A‖ ^ 2 : ℝ) : ℂ) • x := fun x => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Matrix.mulVecLin_apply, sub_eq_zero]
  obtain ⟨S, hS⟩ := exists_coloring A hA V fun x hx hAx => by
    have h1 := (hmem x).1 hx
    rw [← mulVec_mulVec, hAx, mulVec_zero] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left hne
  refine ⟨S, norm_compress_lt h0 S fun x hx h => (hS x ((hmem x).2 hx)).1 h,
    norm_compress_lt h0 Sᶜ fun x hx h => (hS x ((hmem x).2 hx)).2 fun i hi => h i ?_⟩
  simpa using hi

variable {n : ℕ}

theorem exists_paving {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsZeroDiagTriangular A) (h0 : A ≠ 0) :
    ∃ S : Finset (Fin n), ‖compress A S‖ < ‖A‖ ∧ ‖compress A Sᶜ‖ < ‖A‖ := by
  rcases hA with hA | hA
  · obtain ⟨S, h1, h2⟩ := exists_paving_lower (A := Aᴴ)
      (fun i j hij => by rw [conjTranspose_apply, hA j i hij, star_zero])
      fun h => h0 (conjTranspose_eq_zero.1 h)
    rw [norm_compress_conjTranspose, l2_opNorm_conjTranspose] at h1 h2
    exact ⟨S, h1, h2⟩
  · exact exists_paving_lower hA h0

/-! ## The number `β₂` -/

theorem beta₂_lt_one {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsZeroDiagTriangular A) (h0 : A ≠ 0) :
    beta₂ A < 1 := by
  obtain ⟨S, hS, hS'⟩ := exists_paving hA h0
  rw [beta₂, div_lt_one (norm_pos_iff.mpr h0)]
  exact (Finset.inf'_lt_iff _).mpr ⟨S, Finset.mem_univ S, max_lt hS hS'⟩

theorem beta₂_smul {z : ℂ} (hz : z ≠ 0) (A : Matrix (Fin n) (Fin n) ℂ) :
    beta₂ (z • A) = beta₂ A := by
  have h1 : ∀ S : Finset (Fin n), max ‖compress (z • A) S‖ ‖compress (z • A) Sᶜ‖ =
      ‖z‖ * max ‖compress A S‖ ‖compress A Sᶜ‖ := by
    intro S
    rw [compress_smul, compress_smul, norm_smul, norm_smul, mul_max_of_nonneg _ _ (norm_nonneg z)]
  have h2 : Finset.univ.inf' Finset.univ_nonempty
      (fun S : Finset (Fin n) => max ‖compress (z • A) S‖ ‖compress (z • A) Sᶜ‖) =
      ‖z‖ * Finset.univ.inf' Finset.univ_nonempty
        (fun S : Finset (Fin n) => max ‖compress A S‖ ‖compress A Sᶜ‖) := by
    simp only [h1]
    exact (Finset.apply_inf'_eq_inf'_comp Finset.univ_nonempty (fun x : ℝ => ‖z‖ * x)
      fun x y => mul_min_of_nonneg x y (norm_nonneg z)).symm
  rw [beta₂, h2, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hz), beta₂]

/-- The triangular matrices with zero diagonal and norm one. -/
def unitMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | IsZeroDiagTriangular A ∧ ‖A‖ = 1}

theorem isCompact_unitMatrices (n : ℕ) : IsCompact (unitMatrices n) := by
  have : ProperSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.proper ℂ _
  have hz : ∀ i j : Fin n, IsClosed {A : Matrix (Fin n) (Fin n) ℂ | A i j = 0} := fun i j =>
    isClosed_eq (continuous_id.matrix_elem i j) continuous_const
  have h1 : IsClosed {A : Matrix (Fin n) (Fin n) ℂ | IsZeroDiagTriangular A} := by
    have e : {A : Matrix (Fin n) (Fin n) ℂ | IsZeroDiagTriangular A} =
        (⋂ i, ⋂ j, ⋂ _ : j ≤ i, {A : Matrix (Fin n) (Fin n) ℂ | A i j = 0}) ∪
        ⋂ i, ⋂ j, ⋂ _ : i ≤ j, {A : Matrix (Fin n) (Fin n) ℂ | A i j = 0} := by
      ext A
      simp [IsZeroDiagTriangular]
    rw [e]
    exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => hz i j).union
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => hz i j)
  have h2 := (isCompact_sphere (0 : Matrix (Fin n) (Fin n) ℂ) 1).inter_left h1
  have h3 : unitMatrices n =
      {A : Matrix (Fin n) (Fin n) ℂ | IsZeroDiagTriangular A} ∩ Metric.sphere 0 1 := by
    ext A
    rw [unitMatrices, Set.mem_inter_iff, mem_sphere_zero_iff_norm]
    rfl
  rw [h3]
  exact h2

theorem continuousOn_beta₂ (n : ℕ) : ContinuousOn beta₂ (unitMatrices n) := by
  refine ContinuousOn.div ?_ continuous_norm.continuousOn fun A hA => ?_
  · refine Continuous.continuousOn (Continuous.finset_inf'_apply _ fun S _ => ?_)
    exact (continuous_norm.comp (continuous_id.matrix_submatrix _ _)).max
      (continuous_norm.comp (continuous_id.matrix_submatrix _ _))
  · rw [hA.2]
    exact one_ne_zero

/-- For every order the numbers `β₂` are bounded away from one. -/
theorem exists_bound (n : ℕ) : ∃ c : ℝ, c < 1 ∧ ∀ A : Matrix (Fin n) (Fin n) ℂ,
    IsZeroDiagTriangular A → A ≠ 0 → beta₂ A ≤ c := by
  obtain ⟨c, hc, hmax⟩ : ∃ c : ℝ, c < 1 ∧ ∀ A ∈ unitMatrices n, beta₂ A ≤ c := by
    rcases (unitMatrices n).eq_empty_or_nonempty with h | h
    · exact ⟨0, zero_lt_one, fun A hA => by simp [h] at hA⟩
    · obtain ⟨A₀, hA₀, hmax⟩ := (isCompact_unitMatrices n).exists_isMaxOn h (continuousOn_beta₂ n)
      refine ⟨beta₂ A₀, beta₂_lt_one hA₀.1 ?_, fun A hA => hmax hA⟩
      intro h0
      have h1 := hA₀.2
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
  refine ⟨c, hc, fun A hA h0 => ?_⟩
  have hpos : 0 < ‖A‖ := norm_pos_iff.mpr h0
  have hz : ((‖A‖⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hpos.ne')
  rw [← beta₂_smul hz A]
  refine hmax _ ⟨?_, ?_⟩
  · exact hA.imp (fun h i j hij => by rw [Matrix.smul_apply, h i j hij, smul_zero])
      fun h i j hij => by rw [Matrix.smul_apply, h i j hij, smul_zero]
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']

/-- The main theorem. -/
theorem main : Statement :=
  ⟨fun _ _ hA h0 => exists_paving hA h0, fun ⟨_, _, hA, h0, h⟩ => (beta₂_lt_one hA h0).ne h,
    exists_bound⟩

end TriangularPaving

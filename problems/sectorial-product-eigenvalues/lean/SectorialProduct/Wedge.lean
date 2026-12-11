import Mathlib

set_option autoImplicit false

/-!
# Compound matrices

For a matrix `M` over a commutative ring, `wedgeMatrix j M` is the matrix of the linear map
`⋀^j (toLin' M)` in the exterior-power bases of the standard bases. Its entries are the `j × j`
minors of `M`, it is multiplicative, and over `ℝ` or `ℂ` its operator norm is the product of the `j`
largest singular values of `M`.
-/

namespace SectorialProduct

open Matrix Set
open scoped Matrix.Norms.L2Operator

noncomputable section

section Algebra


variable {R : Type*} [CommRing R] {l m n : Type*}
  [Fintype l] [LinearOrder l] [Fintype m] [LinearOrder m] [Fintype n] [LinearOrder n]

/-- The `j`-th compound matrix `∧^j M`: the matrix of `⋀^j M` in the exterior-power bases of the
standard bases, indexed by the `j`-element subsets of rows and columns. -/
def wedgeMatrix (j : ℕ) (M : Matrix m n R) : Matrix (powersetCard m j) (powersetCard n j) R :=
  LinearMap.toMatrix ((Pi.basisFun R n).exteriorPower j) ((Pi.basisFun R m).exteriorPower j)
    (exteriorPower.map j (Matrix.toLin' M))

/-- The entries of `∧^j M` are the `j × j` minors of `M`. -/
theorem wedgeMatrix_apply (j : ℕ) (M : Matrix m n R) (s : powersetCard m j)
    (t : powersetCard n j) :
    wedgeMatrix j M s t =
      (M.submatrix (powersetCard.ofFinEmbEquiv.symm s)
        (powersetCard.ofFinEmbEquiv.symm t)).det := by
  rw [wedgeMatrix, LinearMap.toMatrix_apply, exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family, exteriorPower.basis_repr_apply,
    exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti, ← det_transpose]
  congr 1
  ext a b
  simp [Matrix.toLin'_apply, Matrix.mulVec_single]

/-- **Cauchy–Binet**: `∧^j (A B) = ∧^j A ∧^j B`. -/
theorem wedgeMatrix_mul (j : ℕ) (A : Matrix l m R) (B : Matrix m n R) :
    wedgeMatrix j (A * B) = wedgeMatrix j A * wedgeMatrix j B := by
  rw [wedgeMatrix, Matrix.toLin'_mul, exteriorPower.map_comp, LinearMap.toMatrix_comp _
    ((Pi.basisFun R m).exteriorPower j)]
  rfl

theorem wedgeMatrix_one (j : ℕ) : wedgeMatrix j (1 : Matrix n n R) = 1 := by
  rw [wedgeMatrix, Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id]

theorem wedgeMatrix_conjTranspose [StarRing R] (j : ℕ) (M : Matrix m n R) :
    wedgeMatrix j Mᴴ = (wedgeMatrix j M)ᴴ := by
  ext s t
  rw [wedgeMatrix_apply, conjTranspose_apply, wedgeMatrix_apply, ← det_conjTranspose,
    conjTranspose_submatrix]

omit [Fintype n] in
theorem prod_ofFinEmbEquiv_symm {M : Type*} [CommMonoid M] {j : ℕ} (s : powersetCard n j)
    (d : n → M) : ∏ k, d (powersetCard.ofFinEmbEquiv.symm s k) = ∏ i ∈ s.val, d i := by
  rw [powersetCard.ofFinEmbEquiv_symm_apply, ← Finset.prod_coe_sort s.val]
  exact Fintype.prod_equiv (s.val.orderIsoOfFin s.prop).toEquiv _ _ fun k => rfl

/-- `∧^j` of a diagonal matrix is diagonal, with the products over `j`-subsets. -/
theorem wedgeMatrix_diagonal (j : ℕ) (d : n → R) :
    wedgeMatrix j (Matrix.diagonal d) =
      Matrix.diagonal fun s : powersetCard n j => ∏ i ∈ s.val, d i := by
  ext s t
  rw [wedgeMatrix_apply]
  by_cases hst : s = t
  · subst hst
    rw [diagonal_apply_eq, submatrix_diagonal _ _ (powersetCard.ofFinEmbEquiv.symm s).injective,
      det_diagonal]
    exact prod_ofFinEmbEquiv_symm s d
  · rw [diagonal_apply_ne _ hst]
    obtain ⟨i, his, hit⟩ := (powersetCard.exists_mem_notMem_iff_ne s t).mp hst
    obtain ⟨k, hk⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mpr his
    refine det_eq_zero_of_row_eq_zero k fun l => ?_
    rw [submatrix_apply, diagonal_apply_ne]
    intro h
    apply hit
    rw [hk] at h
    rw [h, ← powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
    exact ⟨l, rfl⟩

end Algebra


section Combinatorics

theorem le_of_strictMono_fin {j : ℕ} {g : Fin j → ℕ} (hg : StrictMono g) (i : Fin j) :
    (i : ℕ) ≤ g i := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h1 := ih (Nat.lt_of_succ_lt hi)
    have h2 : g ⟨k, Nat.lt_of_succ_lt hi⟩ < g ⟨k + 1, hi⟩ :=
      hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    simp only at h1 ⊢
    omega

/-- For an antitone nonnegative sequence, the product over any `j`-element set is at most the
product of the first `j` terms. -/
theorem prod_le_prod_range {μ : ℕ → ℝ} (hμ : Antitone μ) (h0 : ∀ k, 0 ≤ μ k) (T : Finset ℕ) :
    ∏ k ∈ T, μ k ≤ ∏ k ∈ Finset.range T.card, μ k := by
  rw [← Finset.prod_coe_sort T, ← Fintype.prod_equiv (T.orderIsoOfFin rfl).toEquiv
    (fun i => μ (T.orderEmbOfFin rfl i)) (fun x => μ x) (fun i => rfl),
    Finset.prod_range fun k => μ k]
  refine Finset.prod_le_prod (fun i _ => h0 _) fun i _ => hμ ?_
  exact le_of_strictMono_fin (T.orderEmbOfFin rfl).strictMono i

end Combinatorics

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [LinearOrder m]
  [Fintype n] [LinearOrder n]

theorem norm_one_le {N : Type*} [Fintype N] [DecidableEq N] :
    ‖(1 : Matrix N N 𝕜)‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (1 : Matrix N N 𝕜)
  rw [conjTranspose_one, Matrix.one_mul] at h
  nlinarith [norm_nonneg (1 : Matrix N N 𝕜)]

/-- Conjugation by an isometric matrix (`V^* V = 1`) preserves the `ℓ²` operator norm. -/
theorem norm_unitary_conj {N : Type*} [Fintype N] [DecidableEq N] {V X : Matrix N N 𝕜}
    (h1 : Vᴴ * V = 1) :
    ‖V * X * Vᴴ‖ = ‖X‖ := by
  have hV : ‖V‖ ≤ 1 := by
    have h := l2_opNorm_conjTranspose_mul_self V
    rw [h1] at h
    nlinarith [norm_one_le (𝕜 := 𝕜) (N := N), norm_nonneg V]
  have hV' : ‖Vᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  apply le_antisymm
  · calc ‖V * X * Vᴴ‖ ≤ ‖V * X‖ * ‖Vᴴ‖ := l2_opNorm_mul _ _
      _ ≤ ‖V‖ * ‖X‖ * ‖Vᴴ‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ 1 * ‖X‖ * 1 := by gcongr
      _ = ‖X‖ := by ring
  · have hX : X = Vᴴ * (V * X * Vᴴ) * V := by
      rw [show Vᴴ * (V * X * Vᴴ) * V = (Vᴴ * V) * X * (Vᴴ * V) by simp only [Matrix.mul_assoc],
        h1, Matrix.one_mul, Matrix.mul_one]
    calc ‖X‖ = ‖Vᴴ * (V * X * Vᴴ) * V‖ := by rw [← hX]
      _ ≤ ‖Vᴴ‖ * ‖V * X * Vᴴ‖ * ‖V‖ := by
          refine (l2_opNorm_mul _ _).trans ?_
          gcongr
          exact l2_opNorm_mul _ _
      _ ≤ 1 * ‖V * X * Vᴴ‖ * 1 := by gcongr
      _ = ‖V * X * Vᴴ‖ := by ring

theorem eigenvalues_eq_of_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {T₁ T₂ : E →ₗ[𝕜] E} (h : T₁ = T₂) (h₁ : T₁.IsSymmetric)
    (h₂ : T₂.IsSymmetric) {k : ℕ} (hk₁ : Module.finrank 𝕜 E = k) (hk₂ : Module.finrank 𝕜 E = k) :
    h₁.eigenvalues hk₁ = h₂.eigenvalues hk₂ := by
  subst h
  rfl

/-- The eigenvalues of `M^* M` are the squared singular values of `M`. -/
theorem eigenvalues_conjTranspose_mul_self (M : Matrix m n 𝕜) (i : n) :
    (isHermitian_conjTranspose_mul_self M).eigenvalues i =
      (toEuclideanLin M).singularValues
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i : ℕ) ^ 2 := by
  have hT : toEuclideanLin (Mᴴ * M) = (toEuclideanLin M).adjoint ∘ₗ toEuclideanLin M := by
    rw [Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [(toEuclideanLin M).sq_singularValues_fin finrank_euclideanSpace]
  exact congrFun (eigenvalues_eq_of_eq hT _ _ _ _) _

/-- `‖∧^j M‖ = σ₁(M) ⋯ σⱼ(M)` for the `ℓ²` operator norm. -/
theorem norm_wedgeMatrix (j : ℕ) (M : Matrix m n 𝕜) :
    ‖wedgeMatrix j M‖ = ∏ ℓ ∈ Finset.range j, (toEuclideanLin M).singularValues ℓ := by
  set σ := (toEuclideanLin M).singularValues
  set e : n ≃ Fin (Fintype.card n) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  have hA := isHermitian_conjTranspose_mul_self M
  have hlam : ∀ i, hA.eigenvalues i = σ (e i) ^ 2 := eigenvalues_conjTranspose_mul_self M
  set U : Matrix n n 𝕜 := (hA.eigenvectorUnitary : Matrix n n 𝕜)
  have hU1 : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.prop
  have hspec : Mᴴ * M = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  have hW1 : (wedgeMatrix j U)ᴴ * wedgeMatrix j U = 1 := by
    rw [← wedgeMatrix_conjTranspose, ← wedgeMatrix_mul, hU1, wedgeMatrix_one]
  -- `‖∧^j M‖² = ‖∧^j Λ‖`
  have hsq : ‖wedgeMatrix j M‖ * ‖wedgeMatrix j M‖ =
      ‖(fun s : powersetCard n j =>
        ∏ i ∈ s.val, ((RCLike.ofReal : ℝ → 𝕜) ∘ hA.eigenvalues) i)‖ := by
    have h0 : (wedgeMatrix j M)ᴴ * wedgeMatrix j M =
        wedgeMatrix j (U * Matrix.diagonal ((RCLike.ofReal : ℝ → 𝕜) ∘ hA.eigenvalues) * Uᴴ) := by
      rw [← wedgeMatrix_conjTranspose, ← wedgeMatrix_mul]
      exact congrArg _ hspec
    have h1 : wedgeMatrix j (U * Matrix.diagonal ((RCLike.ofReal : ℝ → 𝕜) ∘ hA.eigenvalues) * Uᴴ) =
        wedgeMatrix j U * Matrix.diagonal (fun s : powersetCard n j =>
          ∏ i ∈ s.val, ((RCLike.ofReal : ℝ → 𝕜) ∘ hA.eigenvalues) i) * (wedgeMatrix j U)ᴴ := by
      rw [wedgeMatrix_mul, wedgeMatrix_mul, wedgeMatrix_conjTranspose, wedgeMatrix_diagonal]
    rw [← l2_opNorm_conjTranspose_mul_self, h0, h1, norm_unitary_conj hW1, l2_opNorm_diagonal]
  -- the largest product over `j`-subsets
  set μ : ℕ → ℝ := fun k => σ k ^ 2
  have hμ : Antitone μ := fun a b hab =>
    pow_le_pow_left₀ ((toEuclideanLin M).singularValues_nonneg _)
      ((toEuclideanLin M).singularValues_antitone hab) 2
  have hμ0 : ∀ k, 0 ≤ μ k := fun k => sq_nonneg _
  have hterm : ∀ s : powersetCard n j,
      ‖∏ i ∈ s.val, ((RCLike.ofReal : ℝ → 𝕜) ∘ hA.eigenvalues) i‖ =
        ∏ k ∈ s.val.map (e.toEmbedding.trans Fin.valEmbedding), μ k := by
    intro s
    simp only [Function.comp_apply]
    rw [← RCLike.ofReal_prod, RCLike.norm_ofReal, Finset.prod_map,
      abs_of_nonneg (Finset.prod_nonneg fun i _ => by rw [hlam]; exact sq_nonneg _)]
    exact Finset.prod_congr rfl fun i _ => hlam i
  have hcard : ∀ s : powersetCard n j,
      (s.val.map (e.toEmbedding.trans Fin.valEmbedding)).card = j := fun s => by
    rw [Finset.card_map]; exact s.prop
  have hP0 : 0 ≤ ∏ ℓ ∈ Finset.range j, μ ℓ := Finset.prod_nonneg fun k _ => hμ0 k
  have hnorm : ‖(fun s : powersetCard n j =>
      ∏ i ∈ s.val, ((RCLike.ofReal : ℝ → 𝕜) ∘ hA.eigenvalues) i)‖ =
      ∏ ℓ ∈ Finset.range j, μ ℓ := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg hP0).mpr fun s => ?_
      rw [hterm]
      exact (prod_le_prod_range hμ hμ0 _).trans_eq (by rw [hcard s])
    · by_cases hj : j ≤ Fintype.card n
      · let s0 : Finset n := Finset.univ.filter fun i => (e i : ℕ) < j
        have hs0 : s0.map (e.toEmbedding.trans Fin.valEmbedding) = Finset.range j := by
          ext k
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range, s0, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
            Fin.valEmbedding_apply]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact hi
          · intro hk
            exact ⟨e.symm ⟨k, by omega⟩, by simpa using hk, by simp⟩
        have hs0card : s0.card = j := by
          rw [← Finset.card_map (e.toEmbedding.trans Fin.valEmbedding), hs0, Finset.card_range]
        have h := norm_le_pi_norm (fun s : powersetCard n j =>
          ∏ i ∈ s.val, ((RCLike.ofReal : ℝ → 𝕜) ∘ hA.eigenvalues) i) ⟨s0, hs0card⟩
        rw [hterm] at h
        simp only at h
        rwa [hs0] at h
      · have hz : μ (Fintype.card n) = 0 := by
          simp only [μ, σ]
          rw [(toEuclideanLin M).singularValues_of_finrank_le (by simp), sq, mul_zero]
        rw [Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) hz]
        exact norm_nonneg _
  rw [hnorm] at hsq
  have hP : ∏ ℓ ∈ Finset.range j, μ ℓ = (∏ ℓ ∈ Finset.range j, σ ℓ) ^ 2 := by
    rw [← Finset.prod_pow]
  rw [hP, ← sq] at hsq
  exact (pow_left_inj₀ (norm_nonneg _)
    (Finset.prod_nonneg fun k _ => (toEuclideanLin M).singularValues_nonneg k) two_ne_zero).mp hsq

end

end SectorialProduct

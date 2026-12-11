import QutritSuperactivation.Main

/-! Checks of the definitions. -/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace QutritSuperactivation

section

variable {κ μ α β γ δ ξ : Type*} [Fintype κ] [Fintype μ] [Fintype α] [Fintype β] [Fintype γ]
  [Fintype δ] [Fintype ξ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
  [DecidableEq ξ]

omit [DecidableEq β] in
/-- A trace preserving Kraus family preserves the trace. -/
theorem trace_krausMap {K : κ → Matrix β α ℂ} (hK : IsTracePreserving K) (ρ : Matrix α α ℂ) :
    (krausMap K ρ).trace = ρ.trace := by
  have h : ∀ k, (K k * ρ * (K k)ᴴ).trace = ((K k)ᴴ * K k * ρ).trace := fun k =>
    trace_mul_cycle _ _ _
  rw [krausMap, trace_sum]
  simp only [h]
  rw [← trace_sum, ← Finset.sum_mul, hK, one_mul]

omit [DecidableEq α] [DecidableEq β] [Fintype β] in
/-- Positive operators have positive images. -/
theorem posSemidef_krausMap [Finite β] (K : κ → Matrix β α ℂ) {ρ : Matrix α α ℂ}
    (hρ : ρ.PosSemidef) : (krausMap K ρ).PosSemidef :=
  posSemidef_sum _ fun k _ => hρ.mul_mul_conjTranspose_same (K k)

omit [DecidableEq β] in
/-- The complementary map preserves the trace. -/
theorem trace_complement {K : κ → Matrix β α ℂ} (hK : IsTracePreserving K) (ρ : Matrix α α ℂ) :
    (complement K ρ).trace = ρ.trace := by
  rw [← trace_krausMap hK, krausMap, trace_sum]
  rfl

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] [Fintype β] [Fintype δ] in
/-- The tensor product of Kraus families acts as the tensor product of the maps. -/
theorem krausMap_tensor (K : κ → Matrix β α ℂ) (L : μ → Matrix δ γ ℂ) (ρ : Matrix α α ℂ)
    (σ : Matrix γ γ ℂ) :
    krausMap (tensor K L) (ρ ⊗ₖ σ) = krausMap K ρ ⊗ₖ krausMap L σ := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [krausMap, tensor, conjTranspose_kronecker, ← mul_kronecker_mul, Matrix.sum_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- The identity family is the identity. -/
theorem krausMap_id (ρ : Matrix ξ ξ ℂ) : krausMap (idKraus (ξ := ξ)) ρ = ρ := by
  simp [krausMap, idKraus]

omit [DecidableEq α] [DecidableEq ξ] [Fintype α] in
/-- The partial trace of a product. -/
theorem traceLeft_kronecker (ρ : Matrix ξ ξ ℂ) (σ : Matrix α α ℂ) :
    traceLeft (ρ ⊗ₖ σ) = ρ.trace • σ := by
  ext i j
  simp [traceLeft, trace, Finset.sum_mul]

/-- The entropy of the maximally mixed state is `log` of the dimension. -/
theorem entropy_maximallyMixed [Nonempty α] :
    entropy (diagonal fun _ : α => (((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ)) =
      Real.log (Fintype.card α) := by
  have h : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [entropy_diagonal]
  simp [Real.negMulLog, h]

/-- The entropy of a pure state is zero. -/
theorem entropy_pure (φ : α → ℂ) (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) : entropy (pure φ) = 0 := by
  have e : pure φ = replicateCol Unit φ * (replicateCol Unit φ)ᴴ := by
    ext i j
    simp [pure, vecMulVec_apply, mul_apply]
  have h : (replicateCol Unit φ)ᴴ * replicateCol Unit φ = diagonal fun _ => ((1 : ℝ) : ℂ) := by
    ext ⟨⟩ ⟨⟩
    simp only [mul_apply, conjTranspose_apply, replicateCol_apply, diagonal_apply_eq]
    rw [← hφ, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  rw [e, entropy_mul_conjTranspose _ _ h]
  simp

end

/-- The two tables are the joint distributions of the reference with the output and with the
environment; their total is `1143`. -/
theorem tables_total : ∑ x, ∑ y, tableXB x y = 1143 ∧ ∑ x, ∑ y, tableXE x y = 1143 ∧
    ∑ a, ∑ b, table a b = 381 := by
  decide

/-- The weights of the input are a probability distribution. -/
theorem weight_sum : ∑ c, weight c = 1 := by
  simp [weight, Fin.sum_univ_four]
  norm_num

end QutritSuperactivation

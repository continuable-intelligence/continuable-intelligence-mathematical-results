import DivisibleIntrinsicTime.Lindblad

/-!
# Sanity: objects of the definitions
-/

set_option autoImplicit false

open Filter Topology Matrix
open scoped ComplexOrder

namespace DivisibleIntrinsicTime

/-- The Choi matrix of the identity is the rank one matrix on `∑ eᵢ ⊗ eᵢ`. -/
theorem choi_one_eq (d : ℕ) :
    choi (1 : Superop d) = vecMulVec (omegaVec d) (star (omegaVec d)) := by
  ext p q
  simp only [choi_one_apply, vecMulVec_apply, omegaVec, Pi.star_apply]
  split_ifs <;> simp_all

/-- The identity map is CPTP. -/
theorem isCPTP_one (d : ℕ) : IsCPTP (1 : Superop d) :=
  ⟨by rw [choi_one_eq]; exact posSemidef_vecMulVec_self_star _, fun _ => rfl⟩

/-- The zero map is GKSL. -/
theorem isGKSL_zero (d : ℕ) : IsGKSL (0 : Superop d) := by
  simpa using isGKSL_sub_one (isCPTP_one d)

/-- The transpose map of `M₂(ℂ)`. -/
def transposeMap : Superop 2 := (transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ).toLinearMap

/-- The antisymmetric vector `e₀ ⊗ e₁ - e₁ ⊗ e₀`. -/
def antisym : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0

theorem antisym_diag : ∑ i, antisym (i, i) = 0 := by
  simp [antisym, Fin.sum_univ_two]

theorem antisym_value : star antisym ⬝ᵥ (choi (transposeMap - 1) *ᵥ antisym) = -2 := by
  simp [antisym, choi, transposeMap, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    single_apply]
  norm_num

/-- For the transpose `T` of `M₂(ℂ)` (positive and trace preserving, not completely positive),
`T - 1` is not GKSL: the condition on the Choi matrix is not vacuous. -/
theorem not_isGKSL_transpose_sub_one : ¬ IsGKSL (transposeMap - 1) := by
  intro h
  have := h.2.2 antisym antisym_diag
  rw [antisym_value, Complex.nonneg_iff] at this
  norm_num at this

/-- Satisfiability of the hypotheses of `Statement`: for Part A the constant family `Φ = 1`
with `ℓ = 0` on `ℝ`, for Part B (at `d = 2`) the identity map, the zero map and a constant
family. -/
theorem statement_witness :
    (∃ (Ω X : Type) (_ : LinearOrder Ω) (_ : TopologicalSpace Ω) (_ : OrderTopology Ω)
      (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (Φ : Ω → Ω → (X →L[ℂ] X))
      (ℓ : Ω → Ω → ℝ) (_ : ∀ u v w, u ≤ v → v ≤ w → Φ u w = Φ u v * Φ v w)
      (_ : ∀ u v, u ≤ v → ‖Φ u v‖ ≤ 1) (_ : ∀ u v w, u ≤ v → v ≤ w → ℓ u v + ℓ v w ≤ ℓ u w)
      (_ : ContinuousOn (fun p : Ω × Ω => ℓ p.1 p.2) {p | p.1 ≤ p.2})
      (_ : ∀ u v, u ≤ v → ‖Φ u v - 1‖ ≤ ℓ u v), True) ∧
    ∃ d : ℕ,
      (∃ (T : Superop d) (_ : IsCPTP T), (∃ _ρ : Mat d, True) ∧ (∃ _ρ : Mat d, True) ∧
        ∃ (x : Fin d × Fin d → ℂ) (_ : ∑ i, x (i, i) = 0), True) ∧
      (∃ (L M : Superop d) (_ : IsGKSL L) (_ : IsGKSL M), (∃ _ρ : Mat d, True) ∧
        (∃ _ρ : Mat d, True) ∧ ∃ (x : Fin d × Fin d → ℂ) (_ : ∑ i, x (i, i) = 0), True) ∧
      (∃ (c : ℝ) (L : Superop d) (_ : 0 ≤ c) (_ : IsGKSL L), (∃ _ρ : Mat d, True) ∧
        (∃ _ρ : Mat d, True) ∧ ∃ (x : Fin d × Fin d → ℂ) (_ : ∑ i, x (i, i) = 0), True) ∧
      ∃ (ι : Type) (F : Filter ι) (_ : F.NeBot) (Ls : ι → Superop d) (L : Superop d)
        (_ : ∀ i, IsGKSL (Ls i)) (_ : ∀ ρ : Mat d, Tendsto (fun i => Ls i ρ) F (𝓝 (L ρ))),
        (∃ _ρ : Mat d, True) ∧ (∃ _ρ : Mat d, True) ∧
          ∃ (x : Fin d × Fin d → ℂ) (_ : ∑ i, x (i, i) = 0), True := by
  have tri : (∃ _ρ : Mat 2, True) ∧ (∃ _ρ : Mat 2, True) ∧
      ∃ (x : Fin 2 × Fin 2 → ℂ) (_ : ∑ i, x (i, i) = 0), True :=
    ⟨⟨0, trivial⟩, ⟨0, trivial⟩, 0, by simp, trivial⟩
  refine ⟨⟨ℝ, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ _ => 1, fun _ _ => 0, fun _ _ _ _ _ => (one_mul 1).symm,
    fun _ _ _ => ContinuousLinearMap.norm_id_le, fun _ _ _ _ _ => by norm_num, continuousOn_const,
    fun _ _ _ => by simp, trivial⟩, 2, ⟨1, isCPTP_one 2, tri⟩,
    ⟨0, 0, isGKSL_zero 2, isGKSL_zero 2, tri⟩, ⟨1, 0, zero_le_one, isGKSL_zero 2, tri⟩,
    ⟨Unit, ⊤, inferInstance, fun _ => 0, 0, fun _ => isGKSL_zero 2,
      fun _ => tendsto_const_nhds, tri⟩⟩

end DivisibleIntrinsicTime

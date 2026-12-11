import DivisibleIntrinsicTime.Statement

/-!
# Part B: the GKSL cone

All three conditions of `IsGKSL` are linear in `L` and closed under pointwise limits, so the GKSL
maps form a closed convex cone. For a CPTP map `T`, the Choi matrix of the identity is the rank one
matrix on `∑ eᵢ ⊗ eᵢ`, so it vanishes against every `x` with `∑ x (i, i) = 0`, and the quadratic
form of `T - 1` on such `x` is that of `T`, nonnegative by complete positivity.
-/

set_option autoImplicit false

open Filter Topology Matrix
open scoped ComplexOrder

namespace DivisibleIntrinsicTime

variable {d : ℕ}

theorem choi_add (L M : Superop d) : choi (L + M) = choi L + choi M := by
  ext p q; simp [choi]

theorem choi_sub (L M : Superop d) : choi (L - M) = choi L - choi M := by
  ext p q; simp [choi]

theorem choi_smul (c : ℂ) (L : Superop d) : choi (c • L) = c • choi L := by
  ext p q; simp [choi]

theorem choi_one_apply (p q : Fin d × Fin d) :
    choi (1 : Superop d) p q = if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0 := by
  simp only [choi, of_apply, Module.End.one_apply, single_apply]

/-- The Choi matrix of the identity vanishes on vectors orthogonal to `∑ eᵢ ⊗ eᵢ`. -/
theorem choi_one_mulVec {x : Fin d × Fin d → ℂ} (hx : ∑ i, x (i, i) = 0) :
    choi (1 : Superop d) *ᵥ x = 0 := by
  ext p
  simp only [mulVec, dotProduct, choi_one_apply, Pi.zero_apply]
  rw [Fintype.sum_prod_type]
  by_cases hp : p.1 = p.2
  · simp only [hp, true_and, ite_mul, one_mul, zero_mul]
    trans ∑ i, x (i, i)
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq]
      simp
    · exact hx
  · simp [hp]

/-- A Hermitian Choi matrix makes the map commute with the adjoint. -/
theorem conjTranspose_map_of_isHermitian {T : Superop d} (hT : (choi T).IsHermitian)
    (ρ : Mat d) : T ρᴴ = (T ρ)ᴴ := by
  have hbasis : ∀ i j : Fin d, T (single j i 1) = (T (single i j 1))ᴴ := by
    intro i j
    ext k l
    have := hT.apply (j, k) (i, l)
    simp only [choi, of_apply] at this
    simp only [conjTranspose_apply]
    exact this.symm
  have hρ : ρ = ∑ i, ∑ j, ρ i j • single i j (1 : ℂ) := by
    conv_lhs => rw [matrix_eq_sum_single ρ]
    simp [smul_single]
  rw [hρ]
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_single, star_one, map_sum,
    map_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hbasis]

theorem isGKSL_add {L M : Superop d} (hL : IsGKSL L) (hM : IsGKSL M) : IsGKSL (L + M) := by
  refine ⟨fun ρ => ?_, fun ρ => ?_, fun x hx => ?_⟩
  · simp [trace_add, hL.1 ρ, hM.1 ρ]
  · simp [hL.2.1 ρ, hM.2.1 ρ, conjTranspose_add]
  · rw [choi_add, add_mulVec, dotProduct_add]
    exact add_nonneg (hL.2.2 x hx) (hM.2.2 x hx)

theorem isGKSL_smul {c : ℝ} (hc : 0 ≤ c) {L : Superop d} (hL : IsGKSL L) :
    IsGKSL ((c : ℂ) • L) := by
  refine ⟨fun ρ => ?_, fun ρ => ?_, fun x hx => ?_⟩
  · simp [trace_smul, hL.1 ρ]
  · simp [hL.2.1 ρ, conjTranspose_smul]
  · rw [choi_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (Complex.zero_le_real.mpr hc) (hL.2.2 x hx)

theorem isGKSL_sub_one {T : Superop d} (hT : IsCPTP T) : IsGKSL (T - 1) := by
  refine ⟨fun ρ => ?_, fun ρ => ?_, fun x hx => ?_⟩
  · simp [trace_sub, hT.2 ρ]
  · simp [conjTranspose_map_of_isHermitian hT.1.1 ρ, conjTranspose_sub]
  · rw [choi_sub, sub_mulVec, choi_one_mulVec hx, sub_zero]
    exact hT.1.dotProduct_mulVec_nonneg x

theorem isGKSL_of_tendsto {ι : Type} {F : Filter ι} [F.NeBot] {Ls : ι → Superop d}
    {L : Superop d} (hLs : ∀ i, IsGKSL (Ls i))
    (hlim : ∀ ρ, Tendsto (fun i => Ls i ρ) F (𝓝 (L ρ))) : IsGKSL L := by
  refine ⟨fun ρ => ?_, fun ρ => ?_, fun x hx => ?_⟩
  · have h1 : Tendsto (fun i => (Ls i ρ).trace) F (𝓝 (L ρ).trace) :=
      (continuous_id.matrix_trace.tendsto _).comp (hlim ρ)
    have e : (fun i => (Ls i ρ).trace) = fun _ => (0 : ℂ) := funext fun i => (hLs i).1 ρ
    rw [e] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  · have h1 := hlim ρᴴ
    have h2 : Tendsto (fun i => (Ls i ρ)ᴴ) F (𝓝 (L ρ)ᴴ) :=
      (continuous_id.matrix_conjTranspose.tendsto _).comp (hlim ρ)
    have e : (fun i => Ls i ρᴴ) = fun i => (Ls i ρ)ᴴ := funext fun i => (hLs i).2.1 ρ
    rw [e] at h1
    exact tendsto_nhds_unique h1 h2
  · have hc : Tendsto (fun i => choi (Ls i)) F (𝓝 (choi L)) := by
      refine tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => ?_
      exact ((continuous_apply q.2).comp (continuous_apply p.2)).tendsto _ |>.comp
        (hlim (single p.1 q.1 1))
    have hq : Continuous fun C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ =>
        star x ⬝ᵥ (C *ᵥ x) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    exact ge_of_tendsto ((hq.tendsto _).comp hc) (Eventually.of_forall fun i => (hLs i).2.2 x hx)

theorem gkslCone : GKSLCone := fun _ =>
  ⟨fun _ hT => isGKSL_sub_one hT, fun _ _ hL hM => isGKSL_add hL hM,
    fun _ _ hc hL => isGKSL_smul hc hL, fun _ _ _ _ _ hLs hlim => isGKSL_of_tendsto hLs hlim⟩

end DivisibleIntrinsicTime

import Mathlib

set_option autoImplicit false

/-!
# Nets in subspaces

For every dimension `J` there is a number `n` such that every subspace of dimension `J` contains at
most `n` vectors of norm at most one which detect half of the norm of every vector.
-/

namespace TriangularLimit

open Finset

theorem exists_net (J : ℕ) : ∃ n : ℕ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (N : Submodule ℂ E) [FiniteDimensional ℂ N], Module.finrank ℂ N = J →
    ∃ F : Finset E, F.card ≤ n ∧ (∀ ν ∈ F, ν ∈ N ∧ ‖ν‖ ≤ 1) ∧
      ∀ w ∈ N, ∃ ν ∈ F, ‖w‖ / 2 ≤ ‖(inner ℂ ν w : ℂ)‖ := by
  classical
  obtain ⟨t, hts, htf, htc⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℂ (Fin J)) 1).finite_cover_balls (e := 1 / 2)
      (by norm_num)
  refine ⟨(insert 0 htf.toFinset).card, fun E _ _ N _ hN => ?_⟩
  let φ : EuclideanSpace ℂ (Fin J) ≃ₗᵢ[ℂ] N :=
    ((stdOrthonormalBasis ℂ N).reindex (finCongr hN)).repr.symm
  refine ⟨(insert 0 htf.toFinset).image fun x => ((φ x : N) : E), card_image_le, ?_, ?_⟩
  · intro ν hν
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hν
    refine ⟨(φ x).2, ?_⟩
    have h1 : ‖((φ x : N) : E)‖ = ‖x‖ := φ.norm_map x
    rw [h1]
    rcases mem_insert.1 hx with rfl | hx
    · simp
    · have := hts (htf.mem_toFinset.1 hx)
      rw [mem_sphere_zero_iff_norm] at this
      exact this.le
  · intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · exact ⟨0, mem_image.2 ⟨0, mem_insert_self _ _, by simp⟩, by simp⟩
    · have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
      set x : EuclideanSpace ℂ (Fin J) := φ.symm ⟨w, hw⟩ with hx
      have hxn : ‖x‖ = ‖w‖ := φ.symm.norm_map _
      set y : EuclideanSpace ℂ (Fin J) := ((‖w‖⁻¹ : ℝ) : ℂ) • x with hy
      have hyn : ‖y‖ = 1 := by
        rw [hy, norm_smul, Complex.norm_real, norm_inv, norm_norm, hxn, inv_mul_cancel₀ hpos.ne']
      obtain ⟨c, hc, hdist⟩ := Set.mem_iUnion₂.1 (htc (mem_sphere_zero_iff_norm.2 hyn))
      refine ⟨_, mem_image.2 ⟨c, mem_insert_of_mem (htf.mem_toFinset.2 hc), rfl⟩, ?_⟩
      have h1 : (inner ℂ ((φ c : N) : E) w : ℂ) = inner ℂ c x := by
        have h2 : φ x = ⟨w, hw⟩ := φ.apply_symm_apply _
        have h3 : (inner ℂ (φ c) (φ x) : ℂ) = inner ℂ c x := φ.inner_map_map c x
        rw [h2] at h3
        exact h3
      have h2 : x = ((‖w‖ : ℝ) : ℂ) • y := by
        rw [hy, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one,
          one_smul]
      rw [h1, h2, inner_smul_right, norm_mul, Complex.norm_real, norm_norm]
      have h3 : 1 / 2 ≤ ‖(inner ℂ c y : ℂ)‖ := by
        have h4 : (inner ℂ c y : ℂ) = inner ℂ y y - inner ℂ (y - c) y := by
          rw [inner_sub_left]; ring
        have h5 : ‖(inner ℂ (y - c) y : ℂ)‖ ≤ 1 / 2 := by
          refine (norm_inner_le_norm _ _).trans ?_
          rw [hyn, mul_one, ← dist_eq_norm]
          exact (Metric.mem_ball.1 hdist).le
        have h6 : ‖(inner ℂ y y : ℂ)‖ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hyn]; simp
        have h7 := norm_sub_norm_le (inner ℂ y y : ℂ) (inner ℂ (y - c) y)
        rw [h4]
        linarith
      nlinarith

end TriangularLimit

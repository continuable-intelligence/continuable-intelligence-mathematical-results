import GaussianRidge.Distance

set_option autoImplicit false

/-!
# The ridge inequality
-/

namespace GaussianRidge

open MeasureTheory Filter Topology

variable {d : ℕ} {φ : ℝ → ℝ}

/-- Every ridge function has a unit direction. -/
theorem exists_unit_ridge (hd : 1 ≤ d) (w : Space d) (g : ℝ → ℝ) :
    ∃ (v : Space d) (g' : ℝ → ℝ), ‖v‖ = 1 ∧ ∀ x, g (inner ℝ w x) = g' (inner ℝ v x) := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact ⟨EuclideanSpace.single ⟨0, hd⟩ 1, fun _ => g 0, by simp, by simp⟩
  · have h0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    refine ⟨‖w‖⁻¹ • w, fun s => g (‖w‖ * s), ?_, fun x => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
    · beta_reduce
      rw [real_inner_smul_left, mul_inv_cancel_left₀ h0]

/-- The ridge inequality, chaos by chaos. -/
theorem chaos_sum_le (hd : 1 ≤ d) (hφ : MemLp (fun x : Space d => φ ‖x‖) 2 (gauss d)) {r : ℕ}
    (w : Fin r → Space d) (g : Fin r → ℝ → ℝ)
    (hg : ∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (gauss d)) (s : Finset ℕ) :
    ∑ m ∈ s, max 0 (1 - r * sphereMoment d m) *
        (polyDist (fun x : Space d => φ ‖x‖) (2 * m) -
          polyDist (fun x : Space d => φ ‖x‖) (2 * m + 2)) ≤
      ∫ x, (φ ‖x‖ - ∑ j, g j (inner ℝ (w j) x)) ^ 2 ∂gauss d := by
  choose v g' hv hgv using fun j => exists_unit_ridge hd (w j) (g j)
  simp only [hgv] at hg ⊢
  refine (Finset.sum_le_sum fun m _ => ?_).trans (energy_le hd hφ hv hg s)
  exact mul_le_mul_of_nonneg_left (polyDist_sub_le hd hφ m) (le_max_left _ _)

theorem chaos_main : ChaosStatement := by
  intro d r hd φ hφ w g hg
  have h0 : ∀ m : ℕ, 0 ≤ max 0 (1 - r * sphereMoment d m) *
      (polyDist (fun x : Space d => φ ‖x‖) (2 * m) -
        polyDist (fun x : Space d => φ ‖x‖) (2 * m + 2)) := fun m =>
    mul_nonneg (le_max_left _ _) (sub_nonneg.2 (polyDist_antitone _ (by omega)))
  exact ⟨summable_of_sum_le h0 (chaos_sum_le hd hφ w g hg),
    Real.tsum_le_of_sum_le h0 (chaos_sum_le hd hφ w g hg)⟩

theorem main : Statement := by
  intro d m r hd φ hφ w g hg
  have hE : 0 ≤ ∫ x, (φ ‖x‖ - ∑ j, g j (inner ℝ (w j) x)) ^ 2 ∂gauss d :=
    integral_nonneg fun _ => sq_nonneg _
  set D : ℕ → ℝ := polyDist (fun x : Space d => φ ‖x‖) with hD
  set θ : ℝ := 1 - r * sphereMoment d m with hθd
  rcases le_or_gt θ 0 with hθ | hθ
  · exact (mul_nonpos_of_nonpos_of_nonneg hθ (polyDist_nonneg _ _)).trans hE
  have key : ∀ M : ℕ, θ * (D (2 * m) - D (2 * (m + M))) ≤
      ∫ x, (φ ‖x‖ - ∑ j, g j (inner ℝ (w j) x)) ^ 2 ∂gauss d := by
    intro M
    refine le_trans ?_ (chaos_sum_le hd hφ w g hg (Finset.Ico m (m + M)))
    have e : D (2 * m) - D (2 * (m + M)) =
        ∑ k ∈ Finset.Ico m (m + M), (D (2 * k) - D (2 * k + 2)) := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      have := Finset.sum_range_sub' (fun k => D (2 * (m + k))) M
      rw [add_zero] at this
      rw [← this]
      rfl
    rw [e, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (polyDist_antitone _ (by omega)))
    refine le_trans ?_ (le_max_right _ _)
    have := sphereMoment_antitone hd (Finset.mem_Ico.1 hk).1
    have : r * sphereMoment d k ≤ r * sphereMoment d m := by gcongr
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨M, hM⟩ := exists_polyDist_lt hφ (show 0 < ε / θ by positivity)
  have h1 : D (2 * (m + M)) < ε / θ := (polyDist_antitone _ (by omega)).trans_lt hM
  have h2 := key M
  rw [lt_div_iff₀ hθ] at h1
  nlinarith

theorem width_main : WidthStatement := by
  intro d r hd φ hφ w g hg
  have key : ∀ m : ℕ, 0 < polyDist (fun x : Space d => φ ‖x‖) (2 * m) →
      ∫ x, (φ ‖x‖ - ∑ j, g j (inner ℝ (w j) x)) ^ 2 ∂gauss d ≤
        polyDist (fun x : Space d => φ ‖x‖) (2 * m) / 2 → 1 / 2 ≤ r * sphereMoment d m := by
    intro m h0 h
    have h1 := (main d m r hd φ hφ w g hg).trans h
    by_contra hlt
    nlinarith
  refine ⟨fun m h0 h => ?_, fun h0 h => ?_⟩
  · have hK := sphereMoment_pos hd m
    have := key m h0 h
    rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [polyDist_eq_even hd hφ d] at h0 h
    have h1 := key _ h0 h
    have h2 : r * sphereMoment d ((d + 1) / 2) ≤ r * (2 / 2 ^ d) :=
      mul_le_mul_of_nonneg_left (sphereMoment_half_le hd) (by positivity)
    have h3 : (1 : ℝ) / 2 ≤ r * (2 / 2 ^ d) := h1.trans h2
    have h4 : (0 : ℝ) < 2 ^ d := by positivity
    rw [← mul_div_assoc, div_le_div_iff₀ two_pos h4] at h3
    linarith

end GaussianRidge

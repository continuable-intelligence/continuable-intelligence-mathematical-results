import Mathlib

set_option autoImplicit false

/-!
# Limits of trajectories along an ultrafilter

Trajectories of an autonomous equation that are locally bounded, uniformly along an ultrafilter,
converge pointwise to a trajectory.
-/

namespace NuclearBiasDimension

open Filter Topology Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second order remainder of a trajectory in a set on which the field is bounded by `C` and
Lipschitz with constant `K`. -/
theorem traj_remainder {G : E → E} {w : ℝ → E} {S : Set E} {a b C : ℝ} {K : NNReal}
    (hK : LipschitzOnWith K G S) (hC : ∀ x ∈ S, ‖G x‖ ≤ C)
    (hw : ∀ s ∈ Icc a b, HasDerivAt w (G (w s)) s) (hS : ∀ s ∈ Icc a b, w s ∈ S) {s r : ℝ}
    (hs : s ∈ Icc a b) (hr : r ∈ Icc a b) :
    ‖w r - w s - (r - s) • G (w s)‖ ≤ K * C * |r - s| * |r - s| := by
  have h1 : ∀ q ∈ Icc a b, ‖w q - w s‖ ≤ C * ‖q - s‖ := fun q hq =>
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hw x hx).hasDerivWithinAt) (fun x hx => hC _ (hS x hx)) hs hq
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ (hS s hs))
  have hsub : uIcc s r ⊆ Icc a b := (ordConnected_Icc (a := a) (b := b)).uIcc_subset hs hr
  have h2 := (convex_uIcc s r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun q => w q - (q - s) • G (w s)) (f' := fun q => G (w q) - G (w s))
    (C := K * C * |r - s|) (fun q hq => ?_) (fun q hq => ?_) left_mem_uIcc right_mem_uIcc
  · have h3 : w r - w s - (r - s) • G (w s) =
        w r - (r - s) • G (w s) - (w s - (s - s) • G (w s)) := by
      rw [sub_self, zero_smul, sub_zero]
      abel
    rw [h3]
    simpa only [Real.norm_eq_abs] using h2
  · have h3 := (((hasDerivAt_id q).sub_const s).smul_const (G (w s)))
    have h4 := ((hw q (hsub hq)).sub h3).hasDerivWithinAt (s := uIcc s r)
    rw [one_smul] at h4
    exact h4
  · have h3 := hK.norm_sub_le (hS q (hsub hq)) (hS s hs)
    have h4 : |q - s| ≤ |r - s| := abs_sub_left_of_mem_uIcc hq
    have h5 := h1 q (hsub hq)
    rw [Real.norm_eq_abs] at h5
    calc ‖G (w q) - G (w s)‖ ≤ K * ‖w q - w s‖ := h3
      _ ≤ K * (C * |r - s|) := by gcongr; exact h5.trans (by gcongr)
      _ = K * C * |r - s| := by ring

/-- Locally bounded trajectories converge along an ultrafilter to a trajectory. -/
theorem ode_limit [FiniteDimensional ℝ E] {ι : Type*} {G : E → E} (hG : ContDiff ℝ 1 G)
    (F : Ultrafilter ι) {W : ι → ℝ → E}
    (hW : ∀ L : ℝ, ∃ B : ℝ, ∀ᶠ i in (F : Filter ι), ∀ s ∈ Icc (-L) L,
      HasDerivAt (W i) (G (W i s)) s ∧ ‖W i s‖ ≤ B) :
    ∃ V : ℝ → E, (∀ s, Tendsto (fun i => W i s) F (𝓝 (V s))) ∧
      ∀ s, HasDerivAt V (G (V s)) s := by
  have hlim : ∀ s : ℝ, ∃ v, Tendsto (fun i => W i s) F (𝓝 v) := fun s => by
    obtain ⟨B, hB⟩ := hW |s|
    obtain ⟨v, -, hv⟩ := (isCompact_closedBall (0 : E) B).ultrafilter_le_nhds
      (F.map fun i => W i s) (by
        rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
        filter_upwards [hB] with i hi
        exact mem_closedBall_zero_iff.2 (hi s ⟨neg_abs_le s, le_abs_self s⟩).2)
    exact ⟨v, hv⟩
  choose V hV using hlim
  refine ⟨V, hV, fun s => ?_⟩
  obtain ⟨B, hB⟩ := hW (|s| + 1)
  obtain ⟨K, hK⟩ := hG.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : E) B) (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) B).exists_bound_of_continuousOn
    hG.continuous.continuousOn
  have hrem : ∀ h : ℝ, |h| ≤ 1 → ‖V (s + h) - V s - h • G (V s)‖ ≤ K * C * |h| * |h| := by
    intro h hh
    have h1 := (((hV (s + h)).sub (hV s)).sub
      (((hG.continuous.tendsto (V s)).comp (hV s)).const_smul h)).norm
    refine le_of_tendsto h1 ?_
    filter_upwards [hB] with i hi
    have hs : s ∈ Icc (-(|s| + 1)) (|s| + 1) :=
      ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
    have hsh : s + h ∈ Icc (-(|s| + 1)) (|s| + 1) :=
      ⟨by linarith [neg_abs_le s, neg_abs_le h], by linarith [le_abs_self s, le_abs_self h]⟩
    have h2 := traj_remainder hK hC (fun q hq => (hi q hq).1)
      (fun q hq => mem_closedBall_zero_iff.2 (hi q hq).2) hs hsh
    simpa using h2
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun h : ℝ => V (s + h) - V s - h • G (V s)) =O[𝓝 0] fun h : ℝ => h ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (K * C) ?_
    filter_upwards [closedBall_mem_nhds (0 : ℝ) one_pos] with h hh
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hh
    refine (hrem h hh).trans (le_of_eq ?_)
    rw [norm_pow, Real.norm_eq_abs]
    ring
  refine hO.trans_isLittleO ?_
  simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two

end NuclearBiasDimension

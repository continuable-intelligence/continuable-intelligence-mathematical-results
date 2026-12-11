import DriftMinTime.Statement
import DriftMinTime.Arc

set_option autoImplicit false

/-!
# Trajectories stay on the unit sphere and move by at most their speed

For `A ∈ su(2)` every trajectory of `X' = X (A + u)` has `‖X s‖ = 1`, and the angle between
`X s₁` and `X s₂` is at most `ρ (s₂ - s₁)` when `‖A + u‖ ≤ ρ` along the control.
-/

namespace DriftMinTime

open Set Real InnerProductGeometry Filter Topology
open scoped Quaternion

/-- The squared norm of a quaternion in coordinates. -/
theorem norm_sq_eq (q : ℍ) : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

/-- A derivative within `[a, b]` at a point of `[a, b)` is a right derivative. -/
theorem hasDerivWithinAt_Ici_of_Icc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {f' : F} {a b s : ℝ} (hs : s ∈ Ico a b)
    (h : HasDerivWithinAt f f' (Icc a b) s) : HasDerivWithinAt f f' (Ici s) s :=
  h.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE hs.2)
    (Icc_subset_Icc_left hs.1))

/-- Right multiplication by an imaginary quaternion is tangent to the sphere. -/
theorem inner_mul_of_re_eq_zero (q V : ℍ) (hV : V.re = 0) : inner ℝ q (q * V) = 0 := by
  rw [Quaternion.inner_def]
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hV]
  ring

theorem IsTrajectory.continuousOn {A : ℍ} {T : ℝ} {u X : ℝ → ℍ} (h : IsTrajectory A T u X) :
    ContinuousOn X (Icc 0 T) := fun s hs => (h.ode s hs).continuousWithinAt

theorem IsTrajectory.re_eq_zero {A : ℍ} {T : ℝ} {u X : ℝ → ℍ} (h : IsTrajectory A T u X)
    (hA : A.re = 0) {s : ℝ} (hs : s ∈ Icc 0 T) : (A + u s).re = 0 := by
  rw [Quaternion.re_add, hA, (h.control_mem s hs).1, add_zero]

/-- Trajectories stay on the unit sphere. -/
theorem IsTrajectory.norm_eq_one {A : ℍ} {T : ℝ} {u X : ℝ → ℍ} (h : IsTrajectory A T u X)
    (hA : A.re = 0) : ∀ s ∈ Icc 0 T, ‖X s‖ = 1 := by
  have hc : ∀ s ∈ Icc 0 T, ‖X s‖ ^ 2 = ‖X 0‖ ^ 2 := by
    refine constant_of_has_deriv_right_zero (f := fun s => ‖X s‖ ^ 2) ?_ ?_
    · exact (h.continuousOn.norm).pow 2
    · intro s hs
      have hd := (hasDerivWithinAt_Ici_of_Icc hs (h.ode s ⟨hs.1, hs.2.le⟩)).norm_sq
      rwa [inner_mul_of_re_eq_zero _ _ (h.re_eq_zero hA ⟨hs.1, hs.2.le⟩), mul_zero] at hd
  intro s hs
  have := hc s hs
  rw [h.start, norm_one, one_pow] at this
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by rw [this, one_pow])

/-- The angle between two points of a trajectory is at most `ρ` times the elapsed time. -/
theorem IsTrajectory.angle_le {A : ℍ} {T ρ : ℝ} {u X : ℝ → ℍ} (h : IsTrajectory A T u X)
    (hA : A.re = 0) (hρ : ∀ s ∈ Icc 0 T, ‖A + u s‖ ≤ ρ) {s₁ s₂ : ℝ} (h₁ : 0 ≤ s₁)
    (h₁₂ : s₁ ≤ s₂) (h₂ : s₂ ≤ T) : angle (X s₁) (X s₂) ≤ ρ * (s₂ - s₁) := by
  have sub : Icc s₁ T ⊆ Icc 0 T := Icc_subset_Icc_left h₁
  refine angle_le_of_speed (X' := fun s => X s * (A + u s)) (b := T)
    (h.continuousOn.mono sub) (fun s hs => h.norm_eq_one hA s (sub hs)) ?_ ?_ s₂ ⟨h₁₂, h₂⟩
  · intro s hs
    exact hasDerivWithinAt_Ici_of_Icc ⟨h₁.trans hs.1, hs.2⟩
      (h.ode s ⟨h₁.trans hs.1, hs.2.le⟩)
  · intro s hs
    have hs' : s ∈ Icc 0 T := ⟨h₁.trans hs.1, hs.2.le⟩
    rw [norm_mul, h.norm_eq_one hA s hs', one_mul]
    exact hρ s hs'

/-- The angle from `1` to a unit quaternion `q` is `arccos q.re`. -/
theorem angle_one_eq_arccos {q : ℍ} (hq : ‖q‖ = 1) : angle (1 : ℍ) q = Real.arccos q.re := by
  rw [angle, Quaternion.inner_def, hq, norm_one, mul_one, div_one, one_mul,
    Quaternion.re_star]

end DriftMinTime

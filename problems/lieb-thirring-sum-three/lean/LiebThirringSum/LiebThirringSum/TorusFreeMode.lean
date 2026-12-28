import LiebThirringSum.TrapezoidJoint

/-!
# The free mode of a torus: `JointAt` fails at the constant density

`JointAt φ` quantifies over finite families on the torus `ℝ/nℤ` for every `n ≥ 1`. On a torus the
constant function is an orbital with no kinetic energy, so at `φ = 1` the one-orbital family
`u = 1` on `ℝ/ℤ` (density `1`, `T = 0`) leaves `3 N² T = 0 < K₃^cl X³ = K₃^cl`.

The family is not a state of `L²(ℝ)` with `0 ≤ γ ≤ 1`: a periodic state of the line is a Bloch
family, which a torus family of `n` periods approximates only as `n → ∞` (the lattice term
`(π²/3)(m/L²)` of `localized_bathtub` is exact on the filled Fermi seas of a torus). So
`¬ JointAt φ` at one density does not refute the joint inequality for periodic states of the line,
and `∀ φ, JointAt φ` is false.

* `not_jointAt_one`: `¬ JointAt (fun _ ↦ 1)`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- `JointAt` is false at the constant density `1`: the constant orbital of the torus `ℝ/ℤ` has
density `1` and no kinetic energy. -/
theorem not_jointAt_one : ¬ JointAt fun _ ↦ 1 := by
  intro h
  have hK := h 1 one_pos 1 (fun _ _ ↦ (1 : ℂ)) (fun _ _ ↦ (0 : ℂ)) ∅ (fun _ ↦ 1)
    Set.countable_empty (fun _ ↦ continuous_const) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ x _ ↦ hasDerivAt_const x (1 : ℂ)) (fun _ _ _ ↦ intervalIntegrable_const)
    (fun _ _ _ ↦ intervalIntegrable_const)
    (fun i j ↦ by
      fin_cases i
      fin_cases j
      simp)
    (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (fun x ↦ by simp)
  have hpos : (0 : ℝ) < Kcl3 := lt_trans (by norm_num) Kcl3_gt_sharp
  simp at hK
  linarith

end LiebThirringSum

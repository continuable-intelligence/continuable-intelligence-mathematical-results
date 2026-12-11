import Mathlib

set_option autoImplicit false

/-!
# Minimum time on SU(2) with a drift that has a component in `p`

`SU(2)` is the group of unit quaternions and `su(2)` the space of imaginary quaternions; under
`z + w j ↦ [[z, w], [-conj w, conj z]]` (`z, w ∈ ℂ = span {1, i}`) the diagonal subalgebra `k` of
`su(2)` is `ℝ i` and its orthogonal complement `p` (the off-diagonal matrices) is `span {j, k}`;
the quaternion norm of an element `u` of `su(2)` is `√(tr (uᴴ u) / 2)`.

The control system is `X' = X (A + u)`, `X 0 = 1`, with a drift `A ∈ su(2)` and a continuous control
`u` with values in `p`, `‖u‖ ≤ 1`. The drift splits as `A = A_k + A_p`. When `A_p ≠ 0` the direction
`V⋆ = A + A_p / ‖A_p‖` is the admissible velocity of largest norm `ρ = ‖V⋆‖`.

1. (`RayMinimumTime`) For every drift with `A_p ≠ 0` and every `0 ≤ t ≤ π / ρ`, the minimum time to
   reach `exp (t V⋆)` is `t` (the least element of the set of times at which it is reachable).
2. (`MovingTargetFails`) The moving-target identity `R(t) = R_U(t) exp (t A)` (`R_U` the reachable
   set of the system without drift), valid for drifts in `k`, fails for some drift with
   `A_k ≠ 0`, `A_p ≠ 0`: some `exp (t V⋆)` has minimum time `t` and lies in neither
   `R_U(t) exp (t A)` nor `exp (t A) R_U(t)`.
-/

namespace DriftMinTime

open Set Real
open scoped Quaternion

/-- The off-diagonal subspace `p = span {j, k}` of `su(2)`. -/
def pSpace : Set ℍ := {q | q.re = 0 ∧ q.imI = 0}

/-- The component of `A` in the diagonal subalgebra `k = ℝ i`. -/
def kPart (A : ℍ) : ℍ := ⟨0, A.imI, 0, 0⟩

/-- The component of `A` in `p = span {j, k}`. -/
def pPart (A : ℍ) : ℍ := ⟨0, 0, A.imJ, A.imK⟩

/-- `X` is a trajectory on `[0, T]` of `X' = X (A + u)`, `X 0 = 1`, driven by the control `u`:
`u` continuous on `[0, T]` with values in the unit ball of `p`. -/
structure IsTrajectory (A : ℍ) (T : ℝ) (u X : ℝ → ℍ) : Prop where
  control_continuousOn : ContinuousOn u (Icc 0 T)
  control_mem : ∀ s ∈ Icc 0 T, u s ∈ pSpace
  control_norm : ∀ s ∈ Icc 0 T, ‖u s‖ ≤ 1
  start : X 0 = 1
  ode : ∀ s ∈ Icc 0 T, HasDerivWithinAt X (X s * (A + u s)) (Icc 0 T) s

/-- `Xf` is reachable at time `T ≥ 0` (it lies in the reachable set `R(T)` of the drift `A`). -/
def Reachable (A : ℍ) (T : ℝ) (Xf : ℍ) : Prop :=
  0 ≤ T ∧ ∃ u X : ℝ → ℍ, IsTrajectory A T u X ∧ X T = Xf

/-- The times at which `Xf` is reachable; the minimum time is the least element. -/
def reachTimes (A Xf : ℍ) : Set ℝ := {T | Reachable A T Xf}

/-- `V⋆ = A + A_p / ‖A_p‖`. -/
noncomputable def fastDirection (A : ℍ) : ℍ := A + ‖pPart A‖⁻¹ • pPart A

/-- `ρ = ‖V⋆‖`. -/
noncomputable def topSpeed (A : ℍ) : ℝ := ‖fastDirection A‖

/-- Part 1: on the ray of `V⋆` the minimum time is `t`, up to `t = π / ρ`. -/
def RayMinimumTime : Prop :=
  ∀ A : ℍ, A.re = 0 → pPart A ≠ 0 → ∀ t : ℝ, 0 ≤ t → t ≤ π / topSpeed A →
    IsLeast (reachTimes A (NormedSpace.exp (t • fastDirection A))) t

/-- Part 2: the moving-target identity fails for a drift with nonzero components in `k` and `p`. -/
def MovingTargetFails : Prop :=
  ∃ A : ℍ, A.re = 0 ∧ kPart A ≠ 0 ∧ pPart A ≠ 0 ∧ ∃ t : ℝ, 0 < t ∧
    IsLeast (reachTimes A (NormedSpace.exp (t • fastDirection A))) t ∧
    ∀ Y : ℍ, Reachable 0 t Y →
      Y * NormedSpace.exp (t • A) ≠ NormedSpace.exp (t • fastDirection A) ∧
      NormedSpace.exp (t • A) * Y ≠ NormedSpace.exp (t • fastDirection A)

/-- Both parts. -/
def Statement : Prop := RayMinimumTime ∧ MovingTargetFails

end DriftMinTime

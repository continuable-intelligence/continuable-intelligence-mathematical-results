import Mathlib
import HadwigerNelsonSeven.ArcColouringLevel

set_option autoImplicit false

/-!
# The area of the image of the circle-sum map

First lemma of the realized annulus (the circles about the centres `x + u(e)` of a realized triple
sweep a region whose area is controlled by the measure of the parameters). The circle-sum map
`G_x (p) = x + u(p 0) + u(p 1)` on the parameter space `Fin 2 → ℝ` (sup metric) is `2`-Lipschitz,
since `|u(s) - u(t)| ≤ |s - t|`; with the volume-preserving identification of the plane with
`Fin 2 → ℝ` and the equality of the two-dimensional Hausdorff measure with Lebesgue measure there,
`volume (G_x '' S) ≤ 4 * volume S` for every set `S` of parameters
(`volume_image_circleSum_le`). In particular `G_x` maps null sets to null sets.
-/

namespace HadwigerNelsonSeven

open MeasureTheory Real Set
open scoped ENNReal NNReal

theorem unitVec_coord_zero (t : ℝ) : unitVec t 0 = cos t := by simp [unitVec]

theorem unitVec_coord_one (t : ℝ) : unitVec t 1 = sin t := by simp [unitVec]

/-- The unit-vector map is `1`-Lipschitz. -/
theorem dist_unitVec_le (s t : ℝ) : dist (unitVec s) (unitVec t) ≤ |s - t| := by
  have h1 : dist (unitVec s) (unitVec t) ^ 2 = 2 - 2 * cos (s - t) := by
    rw [dist_sq, unitVec_coord_zero, unitVec_coord_zero, unitVec_coord_one, unitVec_coord_one,
      cos_sub]
    linear_combination sin_sq_add_cos_sq s + sin_sq_add_cos_sq t
  have h2 : 2 - 2 * cos (s - t) ≤ |s - t| ^ 2 := by
    have := one_sub_sq_div_two_le_cos (x := s - t)
    rw [sq_abs]
    linarith
  have h3 := dist_nonneg (x := unitVec s) (y := unitVec t)
  nlinarith [abs_nonneg (s - t)]

/-- The circle-sum map `p ↦ x + u(p 0) + u(p 1)` on the parameter space `Fin 2 → ℝ`. -/
noncomputable def circleSum (x : Plane) (p : Fin 2 → ℝ) : Plane :=
  x + unitVec (p 0) + unitVec (p 1)

theorem lipschitzWith_circleSum (x : Plane) : LipschitzWith 2 (circleSum x) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  have h0 := dist_unitVec_le (p 0) (q 0)
  have h1 := dist_unitVec_le (p 1) (q 1)
  have hp0 : |p 0 - q 0| ≤ dist p q := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist p q 0
  have hp1 : |p 1 - q 1| ≤ dist p q := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist p q 1
  have htri : dist (circleSum x p) (circleSum x q) ≤
      dist (unitVec (p 0)) (unitVec (q 0)) + dist (unitVec (p 1)) (unitVec (q 1)) := by
    unfold circleSum
    calc dist (x + unitVec (p 0) + unitVec (p 1)) (x + unitVec (q 0) + unitVec (q 1))
        ≤ dist (x + unitVec (p 0)) (x + unitVec (q 0)) +
          dist (unitVec (p 1)) (unitVec (q 1)) := dist_add_add_le _ _ _ _
      _ = dist (unitVec (p 0)) (unitVec (q 0)) + dist (unitVec (p 1)) (unitVec (q 1)) := by
        rw [dist_add_left]
  push_cast
  linarith

/-- **Area of the image of the circle-sum map.** For every set `S` of parameters,
`volume (G_x '' S) ≤ 4 * volume S`. -/
theorem volume_image_circleSum_le (x : Plane) (S : Set (Fin 2 → ℝ)) :
    volume (circleSum x '' S) ≤ 4 * volume S := by
  set e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm with he
  have hp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hF : LipschitzWith 2 (fun p => e (circleSum x p)) := by
    have h := (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin 2 => ℝ)).comp (lipschitzWith_circleSum x)
    rw [one_mul] at h
    exact h
  have hH := hF.hausdorffMeasure_image_le (d := (Fintype.card (Fin 2) : ℝ)) (by positivity) S
  rw [hausdorffMeasure_pi_real] at hH
  have hvol : volume (circleSum x '' S) = volume ((fun p => e (circleSum x p)) '' S) := by
    rw [show (fun p => e (circleSum x p)) '' S = e '' (circleSum x '' S) from
      (image_image _ _ _).symm, ← hp.map_eq, e.map_apply, e.preimage_image]
  rw [hvol]
  refine hH.trans (le_of_eq ?_)
  rw [Fintype.card_fin]
  norm_num

/-- `G_x` maps null sets of parameters to null sets of the plane. -/
theorem volume_image_circleSum_null (x : Plane) {S : Set (Fin 2 → ℝ)} (hS : volume S = 0) :
    volume (circleSum x '' S) = 0 :=
  nonpos_iff_eq_zero.mp ((volume_image_circleSum_le x S).trans (by rw [hS, mul_zero]))

end HadwigerNelsonSeven

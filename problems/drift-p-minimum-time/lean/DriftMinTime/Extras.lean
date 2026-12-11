import DriftMinTime.Witness

set_option autoImplicit false

/-!
# Part 2 at the named drift

The explicit form of `movingTargetFails`, used as Theorem 2 of the note: for the drift
`A = (8 / √11) i + j` and `t = π / ρ` the target `exp (t V⋆)` is `-1`, its minimum time is `t`, and
`-1` is neither `Y exp (t A)` nor `exp (t A) Y` for any `Y` reachable at time `t` without drift.
The statement and its fingerprint are not touched.
-/

namespace DriftMinTime

open Set Real NormedSpace
open scoped Quaternion

/-- For the drift `(8 / √11) i + j` and `t = π / ρ` the target `exp (t V⋆)` is `-1`. -/
theorem exp_fastDirection_qA : exp ((π / topSpeed qA) • fastDirection qA) = -1 := by
  have hρ0 : 0 < topSpeed qA := by linarith [one_le_topSpeed (A := qA) rfl pPart_qA_ne_zero]
  have ht0 : 0 ≤ π / topSpeed qA := by positivity
  have hV : (fastDirection qA).re = 0 := (add_smul_pPart_coords qA _).1
  have hq0 : ((π / topSpeed qA) • fastDirection qA).re = 0 := by simp [hV]
  have hn : ‖(π / topSpeed qA) • fastDirection qA‖ = π := by
    rw [norm_smul, Real.norm_of_nonneg ht0, show ‖fastDirection qA‖ = topSpeed qA from rfl,
      div_mul_cancel₀ _ hρ0.ne']
  rw [Quaternion.exp_of_re_eq_zero _ hq0, hn, Real.cos_pi, Real.sin_pi, zero_div, zero_smul,
    add_zero]
  simp

/-- Part 2 at the drift `(8 / √11) i + j` and `t = π / ρ`: the minimum time to `-1` is `t`, and
`-1` lies neither in `R_U(t) exp (t A)` nor in `exp (t A) R_U(t)`. -/
theorem movingTarget_qA :
    IsLeast (reachTimes qA (-1)) (π / topSpeed qA) ∧
      ∀ Y : ℍ, Reachable 0 (π / topSpeed qA) Y →
        Y * exp ((π / topSpeed qA) • qA) ≠ -1 ∧ exp ((π / topSpeed qA) • qA) * Y ≠ -1 := by
  have hp := pPart_qA_ne_zero
  have hρ0 : 0 < topSpeed qA := by linarith [one_le_topSpeed (A := qA) rfl hp]
  have ht0 : 0 < π / topSpeed qA := by positivity
  have h1 := rayMinimumTime qA rfl hp (π / topSpeed qA) ht0.le le_rfl
  rw [exp_fastDirection_qA] at h1
  refine ⟨h1, ?_⟩
  have hc : Commute ((π / topSpeed qA) • qA) (-((π / topSpeed qA) • qA)) :=
    (Commute.refl _).neg_right
  let _ : NormedAlgebra ℚ ℍ := NormedAlgebra.restrictScalars ℚ ℝ ℍ
  have hinv : exp ((π / topSpeed qA) • qA) * exp (-((π / topSpeed qA) • qA)) = 1 := by
    rw [← exp_add_of_commute hc, add_neg_cancel, NormedSpace.exp_zero]
  have hinv' : exp (-((π / topSpeed qA) • qA)) * exp ((π / topSpeed qA) • qA) = 1 := by
    rw [← exp_add_of_commute hc.symm, neg_add_cancel, NormedSpace.exp_zero]
  intro Y hY
  have key : Y ≠ -exp (-((π / topSpeed qA) • qA)) := by
    rintro rfl
    exact not_reachable_witness hY
  constructor
  · intro h
    apply key
    calc Y = Y * (exp ((π / topSpeed qA) • qA) * exp (-((π / topSpeed qA) • qA))) := by
          rw [hinv, mul_one]
      _ = (Y * exp ((π / topSpeed qA) • qA)) * exp (-((π / topSpeed qA) • qA)) := by
          rw [mul_assoc]
      _ = -exp (-((π / topSpeed qA) • qA)) := by rw [h, neg_one_mul]
  · intro h
    apply key
    calc Y = (exp (-((π / topSpeed qA) • qA)) * exp ((π / topSpeed qA) • qA)) * Y := by
          rw [hinv', one_mul]
      _ = exp (-((π / topSpeed qA) • qA)) * (exp ((π / topSpeed qA) • qA) * Y) := by
          rw [mul_assoc]
      _ = -exp (-((π / topSpeed qA) • qA)) := by rw [h, mul_neg_one]

end DriftMinTime

import DriftMinTime.Ray

set_option autoImplicit false

/-!
# Sanity checks of the statement

* the hypotheses of part 1 hold for the drift `A = j` (`A_k = 0`, `‖A_p‖ = 1`, `ρ = 2`), and at
  `t = π / ρ` the target is `-1`;
* the hypothesis `A_p ≠ 0` cannot be dropped: for `A = 0` the formula would give the minimum time
  `1` to the target `exp (1 • V⋆) = 1`, which is reachable at time `0`;
* the drift `A = 0` has the trajectory `X = 1` for the control `0` (the reachable sets are not
  empty).
-/

namespace DriftMinTime

open Set Real NormedSpace
open scoped Quaternion

/-- The quaternion `j`. -/
def qj : ℍ := ⟨0, 0, 1, 0⟩

theorem pPart_qj : pPart qj = qj := rfl

theorem pPart_qj_ne_zero : pPart qj ≠ 0 := by
  rw [pPart_qj]; intro h
  have := congrArg (fun q : ℍ => q.imJ) h
  norm_num [show qj.imJ = 1 from rfl] at this

theorem topSpeed_qj : topSpeed qj = 2 := by
  have h := topSpeed_sq (A := qj) rfl pPart_qj_ne_zero
  have hn : ‖pPart qj‖ = 1 := by
    have := norm_pPart_sq qj
    rw [show qj.imJ = 1 from rfl, show qj.imK = 0 from rfl] at this
    nlinarith [norm_nonneg (pPart qj)]
  rw [hn, show qj.imI = 0 from rfl] at h
  nlinarith [norm_nonneg (fastDirection qj), show topSpeed qj = ‖fastDirection qj‖ from rfl]

/-- The hypotheses of part 1 are satisfiable: the drift `j` and `t = π / 2`. -/
theorem rayMinimumTime_hyps : qj.re = 0 ∧ pPart qj ≠ 0 ∧ (0 : ℝ) ≤ π / 2 ∧
    π / 2 ≤ π / topSpeed qj :=
  ⟨rfl, pPart_qj_ne_zero, by positivity, by rw [topSpeed_qj]⟩

/-- The drift `0` with the control `0` has the trajectory `1` (reachable sets are not empty). -/
theorem reachable_zero_one (T : ℝ) (hT : 0 ≤ T) : Reachable 0 T 1 := by
  refine ⟨hT, fun _ => 0, fun _ => 1, ⟨continuousOn_const, ?_, ?_, rfl, ?_⟩, rfl⟩
  · intro s _; exact ⟨rfl, rfl⟩
  · intro s _; simp
  · intro s _; simpa using (hasDerivWithinAt_const s (Icc 0 T) (1 : ℍ))

/-- Without `A_p ≠ 0` the formula of part 1 fails: for `A = 0`, `t = 1` is not the minimum time
to `exp (1 • V⋆) = 1`. -/
theorem rayMinimumTime_needs_pPart :
    ¬ IsLeast (reachTimes 0 (exp ((1 : ℝ) • fastDirection 0))) 1 := by
  intro h
  have hp0 : pPart 0 = 0 := rfl
  have hz : exp ((1 : ℝ) • fastDirection 0) = (1 : ℍ) := by simp [fastDirection, hp0]
  rw [hz] at h
  have := h.2 (reachable_zero_one 0 le_rfl)
  norm_num at this

/-- The hypotheses of part 1 are satisfiable (the telescope of `main`): the drift `j`, `t = π / 2`.
The universal clause of part 2 ranges over `R_U(t)`, which contains `1` (`reachable_zero_one`). -/
theorem statement_witness :
    ∃ A : ℍ, ∃ (_ : A.re = 0) (_ : pPart A ≠ 0), ∃ t : ℝ,
      ∃ (_ : 0 ≤ t) (_ : t ≤ π / topSpeed A), True :=
  ⟨qj, rfl, pPart_qj_ne_zero, π / 2, by positivity, by rw [topSpeed_qj], trivial⟩

end DriftMinTime

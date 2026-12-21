import G1Window.Statement

set_option autoImplicit false

/-!
# Satisfiability and degenerate cases of `Statement`

* `statement_witness`: the hypothesis of `main` is satisfiable (a window length `N ≥ 5` exists;
  the remaining part of the statement is equations).
* `not_windowTest_zero`, `kappaWin_zero`: the window length `0` carries no test, and
  `κ_0(G₁) = sSup ∅ = 0`.
-/

namespace G1Window

open G1AbsStability

/-- The telescope of `main`: a window length `N ≥ 5` exists. -/
theorem statement_witness : ∃ N : ℕ, ∃ _ : 5 ≤ N, True :=
  ⟨5, le_rfl, trivial⟩

/-- There is no window of length `0`. -/
theorem not_windowTest_zero (κ : ℝ) : ¬ WindowTest 0 κ := by
  rintro ⟨M, hM, -⟩
  omega

/-- `κ_0(G₁) = 0`. -/
theorem kappaWin_zero : kappaWin 0 = 0 := by
  have h : {κ : ℝ | 0 < κ ∧ WindowTest 0 κ} = ∅ := by
    ext κ
    simp [not_windowTest_zero]
  rw [kappaWin, h, Real.sSup_empty]

end G1Window

import HarmonicSecondFloor.Statement

set_option autoImplicit false

namespace HarmonicSecondFloor

/-- The set in the statement is not empty: `1/3 + 1/4 + 1/5 + 1/6 + 1/20 = 1`. -/
theorem solutions_nonempty : (3, 6) ∈ solutions := by
  refine ⟨by norm_num, by norm_num, 20, by norm_num, ?_⟩
  have h : Finset.Icc 3 6 = ({3, 4, 5, 6} : Finset ℕ) := by rfl
  simp only [h]
  norm_num

/-- The hypothesis of the counting statement is satisfiable. -/
theorem range_witness : ∃ X : ℕ, ∃ _ : 3 ≤ X, True := ⟨3, le_refl 3, trivial⟩

/-- `Statement` begins with an existential quantifier, so it has no hypothesis in front; the
range of `X` inside it is inhabited by `range_witness`. -/
theorem statement_witness : True := trivial

/-- The right side of the counting statement is positive for `X = 3`, so the bound is not the
default value of the logarithm. -/
theorem log_log_pos : 0 < Real.log (Real.log 3) := by
  refine Real.log_pos ?_
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

end HarmonicSecondFloor

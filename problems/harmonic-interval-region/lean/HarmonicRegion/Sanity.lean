import HarmonicRegion.Main

set_option autoImplicit false

namespace HarmonicRegion

/-- The three pairs of the statement are solutions, with `k = 2`, `6`, `20`. -/
theorem converse : Converse := by
  refine ⟨⟨by norm_num, by norm_num, 2, by norm_num, ?_⟩,
    ⟨by norm_num, by norm_num, 6, by norm_num, ?_⟩,
    ⟨by norm_num, by norm_num, 20, by norm_num, ?_⟩⟩
  · simp only [Finset.Icc_self, Finset.sum_singleton]
    norm_num
  · have h : Finset.Icc 2 3 = ({2, 3} : Finset ℕ) := by rfl
    simp only [h]
    norm_num
  · have h : Finset.Icc 3 6 = ({3, 4, 5, 6} : Finset ℕ) := by rfl
    simp only [h]
    norm_num

/-- The hypothesis of the statement is satisfiable. -/
theorem statement_witness : ∃ x : ℕ × ℕ, ∃ _ : x ∈ solutions, True :=
  ⟨(3, 6), converse.2.2, trivial⟩

end HarmonicRegion

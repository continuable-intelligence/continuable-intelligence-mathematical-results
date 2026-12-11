import ExactUnbalance.Main

/-! # Checks of the definitions -/

set_option autoImplicit false

namespace ExactUnbalance

/-- The hypothesis is satisfiable. -/
theorem statement_witness : ∃ (n k : ℕ) (_ : k + 4 ≤ n), True := ⟨4, 0, by norm_num, trivial⟩

/-- The smallest case: equality of four bits needs three queries. -/
theorem equality_four : IsLeast {T | ComputesExactly (exactFn 4 0 4) T} 3 := main 4 0 (by norm_num)

/-- A case with ten variables: `(n, k, l) = (10, 3, 7)`. -/
theorem case_ten : IsLeast {T | ComputesExactly (exactFn 10 3 7) T} 6 := main 10 3 (by norm_num)

/-- The function takes both values. -/
theorem exactFn_values : exactFn 8 2 6 (fun _ => false) = false ∧
    exactFn 8 2 6 (fun i => decide (i.1 < 2)) = true := by
  refine ⟨?_, ?_⟩
  · simp [exactFn, weight]
  · decide

end ExactUnbalance

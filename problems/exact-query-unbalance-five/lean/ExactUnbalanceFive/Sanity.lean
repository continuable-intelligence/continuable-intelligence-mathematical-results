import ExactUnbalanceFive.Main

/-! # Checks of the definitions -/

set_option autoImplicit false

namespace ExactUnbalanceFive

/-- The hypothesis is satisfiable. -/
theorem statement_witness : ∃ (n k : ℕ) (_ : k + 5 ≤ n), True := ⟨5, 0, by norm_num, trivial⟩

/-- The smallest case: equality of five bits needs four queries. -/
theorem equality_five : IsLeast {T | ComputesExactly (exactFn 5 0 5) T} 4 := main 5 0 (by norm_num)

/-- A case with twelve variables: `(n, k, l) = (12, 3, 8)`. -/
theorem case_twelve : IsLeast {T | ComputesExactly (exactFn 12 3 8) T} 8 :=
  main 12 3 (by norm_num)

/-- The function takes both values. -/
theorem exactFn_values : exactFn 9 2 7 (fun _ => false) = false ∧
    exactFn 9 2 7 (fun i => decide (i.1 < 2)) = true := by
  refine ⟨?_, ?_⟩
  · simp [exactFn, weight]
  · decide

end ExactUnbalanceFive

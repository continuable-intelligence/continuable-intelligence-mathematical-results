import ExactUnbalanceSeven.Statement

/-! # Checks of the definitions -/

set_option autoImplicit false

namespace ExactUnbalanceSeven

/-- The hypothesis of `Statement` is satisfiable: the smallest case `n = 7`, `k = 0`. -/
theorem statement_witness : ∃ (n k : ℕ) (_ : k + 7 ≤ n), True := ⟨7, 0, by norm_num, trivial⟩

/-- The weight is at most the length. -/
theorem weight_le {n : ℕ} (x : Input n) : weight x ≤ n := by
  unfold weight
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Degenerate case `n = k + 7`: the second value `l = n` means "all ones". -/
theorem exactFn_top (k : ℕ) (x : Input (k + 7)) :
    exactFn (k + 7) k (k + 7) x = decide (weight x = k ∨ weight x = k + 7) := rfl

/-- Degenerate case `k = 0`: the function accepts the zero string. -/
theorem exactFn_zero_left (n : ℕ) : exactFn n 0 7 (fun _ => false) = true := by
  simp [exactFn, weight]

/-- Seven bits: `EXACT^7_{0,7}` is the equality of seven bits (both constant strings accepted). -/
theorem exactFn_seven_const : exactFn 7 0 7 (fun _ => false) = true ∧
    exactFn 7 0 7 (fun _ => true) = true ∧ exactFn 7 0 7 (fun i => decide (i.1 < 1)) = false := by
  refine ⟨?_, ?_, ?_⟩
  · simp [exactFn, weight]
  · simp [exactFn, weight]
  · decide

/-- The function takes both values for `(n, k, l) = (11, 2, 9)`. -/
theorem exactFn_values : exactFn 11 2 9 (fun _ => false) = false ∧
    exactFn 11 2 9 (fun i => decide (i.1 < 2)) = true ∧
    exactFn 11 2 9 (fun i => decide (i.1 < 9)) = true := by
  refine ⟨?_, ?_, ?_⟩
  · simp [exactFn, weight]
  · decide
  · decide

end ExactUnbalanceSeven

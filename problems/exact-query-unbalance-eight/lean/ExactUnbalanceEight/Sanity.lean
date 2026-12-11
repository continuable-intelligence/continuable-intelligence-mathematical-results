import ExactUnbalanceEight.Statement

/-! # Checks of the definitions -/

set_option autoImplicit false

namespace ExactUnbalanceEight

/-- The hypothesis of `Statement` is satisfiable: the smallest case `n = 8`, `k = 0`. -/
theorem statement_witness : ∃ (n k : ℕ) (_ : k + 8 ≤ n), True := ⟨8, 0, by norm_num, trivial⟩

/-- The weight is at most the length. -/
theorem weight_le {n : ℕ} (x : Input n) : weight x ≤ n := by
  unfold weight
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Degenerate case `n = k + 8`: the second value `l = n` means "all ones". -/
theorem exactFn_top (k : ℕ) (x : Input (k + 8)) :
    exactFn (k + 8) k (k + 8) x = decide (weight x = k ∨ weight x = k + 8) := rfl

/-- Degenerate case `k = 0`: the function accepts the zero string. -/
theorem exactFn_zero_left (n : ℕ) : exactFn n 0 8 (fun _ => false) = true := by
  simp [exactFn, weight]

/-- Eight bits: `EXACT^8_{0,8}` is the equality of eight bits (both constant strings accepted). -/
theorem exactFn_eight_const : exactFn 8 0 8 (fun _ => false) = true ∧
    exactFn 8 0 8 (fun _ => true) = true ∧ exactFn 8 0 8 (fun i => decide (i.1 < 1)) = false := by
  refine ⟨?_, ?_, ?_⟩
  · simp [exactFn, weight]
  · simp [exactFn, weight]
  · decide

/-- The function takes both values for `(n, k, l) = (12, 2, 10)`. -/
theorem exactFn_values : exactFn 12 2 10 (fun _ => false) = false ∧
    exactFn 12 2 10 (fun i => decide (i.1 < 2)) = true ∧
    exactFn 12 2 10 (fun i => decide (i.1 < 10)) = true := by
  refine ⟨?_, ?_, ?_⟩
  · simp [exactFn, weight]
  · decide
  · decide

end ExactUnbalanceEight

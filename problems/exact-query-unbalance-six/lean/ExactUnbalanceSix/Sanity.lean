import ExactUnbalanceSix.Statement

/-! # Checks of the definitions -/

set_option autoImplicit false

namespace ExactUnbalanceSix

/-- The hypothesis of `Statement` is satisfiable: the smallest case `n = 6`, `k = 0`. -/
theorem statement_witness : ∃ (n k : ℕ) (_ : k + 6 ≤ n), True := ⟨6, 0, by norm_num, trivial⟩

/-- The weight is at most the length. -/
theorem weight_le {n : ℕ} (x : Input n) : weight x ≤ n := by
  unfold weight
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Degenerate case `n = k + 6`: the second value `l = n` means "all ones". -/
theorem exactFn_top (k : ℕ) (x : Input (k + 6)) :
    exactFn (k + 6) k (k + 6) x = decide (weight x = k ∨ weight x = k + 6) := rfl

/-- Degenerate case `k = 0`: the function accepts the zero string. -/
theorem exactFn_zero_left (n : ℕ) : exactFn n 0 6 (fun _ => false) = true := by
  simp [exactFn, weight]

/-- Six bits: `EXACT^6_{0,6}` is the equality of six bits (both constant strings accepted). -/
theorem exactFn_six_const : exactFn 6 0 6 (fun _ => false) = true ∧
    exactFn 6 0 6 (fun _ => true) = true ∧ exactFn 6 0 6 (fun i => decide (i.1 < 1)) = false := by
  refine ⟨?_, ?_, ?_⟩
  · simp [exactFn, weight]
  · simp [exactFn, weight]
  · decide

/-- The function takes both values for `(n, k, l) = (10, 2, 8)`. -/
theorem exactFn_values : exactFn 10 2 8 (fun _ => false) = false ∧
    exactFn 10 2 8 (fun i => decide (i.1 < 2)) = true ∧
    exactFn 10 2 8 (fun i => decide (i.1 < 8)) = true := by
  refine ⟨?_, ?_, ?_⟩
  · simp [exactFn, weight]
  · decide
  · decide

end ExactUnbalanceSix

import DepolarizingThreshold.DecomposableSixData

/-! The decomposable class at six uses is refuted.

The first family of block vectors (`sixGramFirst` with the factorization of
`DecomposableSixData`) has a substituted block polynomial equal to `9⁶` times the block polynomial
of the second family (`six_generating`: one polynomial identity in five variables, expanded on the
fixed tables and closed by `grind`), and its pairing with `W_6` is negative
(`six_pairing`: one integer evaluation). By `not_decomposable_of_blocks` no decomposition of
`W_6` exists: `not_decomposable_six`.

Tactic marks: `decide +kernel` on one integer value, `grind` on one polynomial identity.
-/

set_option autoImplicit false

namespace DepolarizingThreshold

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
-- one polynomial identity of degree six in five variables with sixteen blocks on each side
/-- The substituted block polynomial of the first family is `9⁶` times that of the second. -/
theorem six_generating (x : Fin 5 → ℝ) :
    blockPoly sixGramFirst sixSinglets sixNodes sixProjectors
        (fun c => ∑ a, (gammaNine a c : ℝ) * x a) =
      ((531441 : ℕ) : ℝ) * blockPoly sixGramSecond sixSinglets sixNodes sixProjectors x := by
  simp only [blockPoly, Fin.sum_univ_succ, Fin.sum_univ_zero, sixGramFirst, sixGramSecond,
    sixSinglets, sixNodes, sixProjectors, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_zero, Fin.val_succ, Int.cast_zero, zero_mul, add_zero, gammaNine, Matrix.cons_val,
    Matrix.cons_val_one]
  push_cast
  grind

/-- The pairing of the first family with `W_6` is negative. -/
theorem six_pairing :
    300 ^ 6 * blockPolyInt sixGramFirst sixSinglets sixNodes sixProjectors coefOne +
        300 ^ 6 * blockPolyInt sixGramFirst sixSinglets sixNodes sixProjectors coefTwo -
      2 * 9 ^ 6 * blockPolyInt sixGramFirst sixSinglets sixNodes sixProjectors coefThree < 0 := by
  decide +kernel

/-- The decomposable class at six uses is empty. -/
theorem not_decomposable_six : ¬ Decomposable 6 :=
  not_decomposable_of_blocks sixSinglets sixNodes sixProjectors (by decide) sixPivotFirst
    sixPivotSecond sixLowerFirst sixLowerSecond sixGramFirst sixGramSecond 531441
    sixPivotFirst_nonneg sixPivotSecond_nonneg sixFirst_ldl sixSecond_ldl six_generating
    six_pairing

end DepolarizingThreshold

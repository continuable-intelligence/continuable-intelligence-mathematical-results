import DepolarizingThreshold.DecomposableEdgeDualFirstFactor

/-! The exact factorizations of the second family of the six-site dual pair.

Each block of `edgeDualGramSecond` equals `L D Lᵀ` with the fixed rational tables, and every
pivot is nonnegative.

Tactic marks: `decide +kernel` on one fixed block per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The factorization of block 0 of the second family. -/
theorem edgeDualSecond_ldl_0 : (∀ l, 0 ≤ edgeDualPivotSecond 0 l) ∧
    ∀ a a', ∑ l, edgeDualPivotSecond 0 l * edgeDualLowerSecond 0 a l *
      edgeDualLowerSecond 0 a' l = edgeDualGramSecond 0 a a' := by
  decide +kernel

/-- The factorization of block 1 of the second family. -/
theorem edgeDualSecond_ldl_1 : (∀ l, 0 ≤ edgeDualPivotSecond 1 l) ∧
    ∀ a a', ∑ l, edgeDualPivotSecond 1 l * edgeDualLowerSecond 1 a l *
      edgeDualLowerSecond 1 a' l = edgeDualGramSecond 1 a a' := by
  decide +kernel

/-- The factorization of block 2 of the second family. -/
theorem edgeDualSecond_ldl_2 : (∀ l, 0 ≤ edgeDualPivotSecond 2 l) ∧
    ∀ a a', ∑ l, edgeDualPivotSecond 2 l * edgeDualLowerSecond 2 a l *
      edgeDualLowerSecond 2 a' l = edgeDualGramSecond 2 a a' := by
  decide +kernel

/-- The factorization of block 3 of the second family. -/
theorem edgeDualSecond_ldl_3 : (∀ l, 0 ≤ edgeDualPivotSecond 3 l) ∧
    ∀ a a', ∑ l, edgeDualPivotSecond 3 l * edgeDualLowerSecond 3 a l *
      edgeDualLowerSecond 3 a' l = edgeDualGramSecond 3 a a' := by
  decide +kernel

/-- The factorization of block 4 of the second family. -/
theorem edgeDualSecond_ldl_4 : (∀ l, 0 ≤ edgeDualPivotSecond 4 l) ∧
    ∀ a a', ∑ l, edgeDualPivotSecond 4 l * edgeDualLowerSecond 4 a l *
      edgeDualLowerSecond 4 a' l = edgeDualGramSecond 4 a a' := by
  decide +kernel

/-- The factorization of block 5 of the second family. -/
theorem edgeDualSecond_ldl_5 : (∀ l, 0 ≤ edgeDualPivotSecond 5 l) ∧
    ∀ a a', ∑ l, edgeDualPivotSecond 5 l * edgeDualLowerSecond 5 a l *
      edgeDualLowerSecond 5 a' l = edgeDualGramSecond 5 a a' := by
  decide +kernel

/-- The factorization of block 6 of the second family. -/
theorem edgeDualSecond_ldl_6 : (∀ l, 0 ≤ edgeDualPivotSecond 6 l) ∧
    ∀ a a', ∑ l, edgeDualPivotSecond 6 l * edgeDualLowerSecond 6 a l *
      edgeDualLowerSecond 6 a' l = edgeDualGramSecond 6 a a' := by
  decide +kernel

/-- The factorization of block 7 of the second family. -/
theorem edgeDualSecond_ldl_7 : (∀ l, 0 ≤ edgeDualPivotSecond 7 l) ∧
    ∀ a a', ∑ l, edgeDualPivotSecond 7 l * edgeDualLowerSecond 7 a l *
      edgeDualLowerSecond 7 a' l = edgeDualGramSecond 7 a a' := by
  decide +kernel

/-- The factorization of block 8 of the second family. -/
theorem edgeDualSecond_ldl_8 : (∀ l, 0 ≤ edgeDualPivotSecond 8 l) ∧
    ∀ a a', ∑ l, edgeDualPivotSecond 8 l * edgeDualLowerSecond 8 a l *
      edgeDualLowerSecond 8 a' l = edgeDualGramSecond 8 a a' := by
  decide +kernel

/-- The factorization of block 9 of the second family. -/
theorem edgeDualSecond_ldl_9 : (∀ l, 0 ≤ edgeDualPivotSecond 9 l) ∧
    ∀ a a', ∑ l, edgeDualPivotSecond 9 l * edgeDualLowerSecond 9 a l *
      edgeDualLowerSecond 9 a' l = edgeDualGramSecond 9 a a' := by
  decide +kernel

/-- The factorization of block 10 of the second family. -/
theorem edgeDualSecond_ldl_10 : (∀ l, 0 ≤ edgeDualPivotSecond 10 l) ∧
    ∀ a a', ∑ l, edgeDualPivotSecond 10 l * edgeDualLowerSecond 10 a l *
      edgeDualLowerSecond 10 a' l = edgeDualGramSecond 10 a a' := by
  decide +kernel

/-- The factorization of block 11 of the second family. -/
theorem edgeDualSecond_ldl_11 : (∀ l, 0 ≤ edgeDualPivotSecond 11 l) ∧
    ∀ a a', ∑ l, edgeDualPivotSecond 11 l * edgeDualLowerSecond 11 a l *
      edgeDualLowerSecond 11 a' l = edgeDualGramSecond 11 a a' := by
  decide +kernel

/-- The factorization of block 12 of the second family. -/
theorem edgeDualSecond_ldl_12 : (∀ l, 0 ≤ edgeDualPivotSecond 12 l) ∧
    ∀ a a', ∑ l, edgeDualPivotSecond 12 l * edgeDualLowerSecond 12 a l *
      edgeDualLowerSecond 12 a' l = edgeDualGramSecond 12 a a' := by
  decide +kernel

/-- The factorization of block 13 of the second family. -/
theorem edgeDualSecond_ldl_13 : (∀ l, 0 ≤ edgeDualPivotSecond 13 l) ∧
    ∀ a a', ∑ l, edgeDualPivotSecond 13 l * edgeDualLowerSecond 13 a l *
      edgeDualLowerSecond 13 a' l = edgeDualGramSecond 13 a a' := by
  decide +kernel

/-- The factorization of block 14 of the second family. -/
theorem edgeDualSecond_ldl_14 : (∀ l, 0 ≤ edgeDualPivotSecond 14 l) ∧
    ∀ a a', ∑ l, edgeDualPivotSecond 14 l * edgeDualLowerSecond 14 a l *
      edgeDualLowerSecond 14 a' l = edgeDualGramSecond 14 a a' := by
  decide +kernel

/-- The factorization of block 15 of the second family. -/
theorem edgeDualSecond_ldl_15 : (∀ l, 0 ≤ edgeDualPivotSecond 15 l) ∧
    ∀ a a', ∑ l, edgeDualPivotSecond 15 l * edgeDualLowerSecond 15 a l *
      edgeDualLowerSecond 15 a' l = edgeDualGramSecond 15 a a' := by
  decide +kernel

/-- The pivots of the second family are nonnegative. -/
theorem edgeDualPivotSecond_nonneg : ∀ b l, 0 ≤ edgeDualPivotSecond b l := by
  intro b
  fin_cases b
  exacts [edgeDualSecond_ldl_0.1, edgeDualSecond_ldl_1.1, edgeDualSecond_ldl_2.1,
  edgeDualSecond_ldl_3.1, edgeDualSecond_ldl_4.1, edgeDualSecond_ldl_5.1, edgeDualSecond_ldl_6.1,
  edgeDualSecond_ldl_7.1, edgeDualSecond_ldl_8.1, edgeDualSecond_ldl_9.1, edgeDualSecond_ldl_10.1,
  edgeDualSecond_ldl_11.1, edgeDualSecond_ldl_12.1, edgeDualSecond_ldl_13.1,
  edgeDualSecond_ldl_14.1, edgeDualSecond_ldl_15.1]

/-- The factorizations of the second family are exact. -/
theorem edgeDualSecond_ldl :
    ∀ b a a', ∑ l, edgeDualPivotSecond b l * edgeDualLowerSecond b a l *
      edgeDualLowerSecond b a' l = edgeDualGramSecond b a a' := by
  intro b
  fin_cases b
  exacts [edgeDualSecond_ldl_0.2, edgeDualSecond_ldl_1.2, edgeDualSecond_ldl_2.2,
  edgeDualSecond_ldl_3.2, edgeDualSecond_ldl_4.2, edgeDualSecond_ldl_5.2, edgeDualSecond_ldl_6.2,
  edgeDualSecond_ldl_7.2, edgeDualSecond_ldl_8.2, edgeDualSecond_ldl_9.2, edgeDualSecond_ldl_10.2,
  edgeDualSecond_ldl_11.2, edgeDualSecond_ldl_12.2, edgeDualSecond_ldl_13.2,
  edgeDualSecond_ldl_14.2, edgeDualSecond_ldl_15.2]

end DepolarizingThreshold

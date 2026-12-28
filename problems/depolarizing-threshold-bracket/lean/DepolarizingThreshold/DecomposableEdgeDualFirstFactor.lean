import DepolarizingThreshold.DecomposableEdgeDualData

/-! The exact factorizations of the first family of the six-site dual pair.

Each block of `edgeDualGramFirst` equals `L D Lᵀ` with the fixed rational tables, and every
pivot is nonnegative.

Tactic marks: `decide +kernel` on one fixed block per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The factorization of block 0 of the first family. -/
theorem edgeDualFirst_ldl_0 : (∀ l, 0 ≤ edgeDualPivotFirst 0 l) ∧
    ∀ a a', ∑ l, edgeDualPivotFirst 0 l * edgeDualLowerFirst 0 a l *
      edgeDualLowerFirst 0 a' l = edgeDualGramFirst 0 a a' := by
  decide +kernel

/-- The factorization of block 1 of the first family. -/
theorem edgeDualFirst_ldl_1 : (∀ l, 0 ≤ edgeDualPivotFirst 1 l) ∧
    ∀ a a', ∑ l, edgeDualPivotFirst 1 l * edgeDualLowerFirst 1 a l *
      edgeDualLowerFirst 1 a' l = edgeDualGramFirst 1 a a' := by
  decide +kernel

/-- The factorization of block 2 of the first family. -/
theorem edgeDualFirst_ldl_2 : (∀ l, 0 ≤ edgeDualPivotFirst 2 l) ∧
    ∀ a a', ∑ l, edgeDualPivotFirst 2 l * edgeDualLowerFirst 2 a l *
      edgeDualLowerFirst 2 a' l = edgeDualGramFirst 2 a a' := by
  decide +kernel

/-- The factorization of block 3 of the first family. -/
theorem edgeDualFirst_ldl_3 : (∀ l, 0 ≤ edgeDualPivotFirst 3 l) ∧
    ∀ a a', ∑ l, edgeDualPivotFirst 3 l * edgeDualLowerFirst 3 a l *
      edgeDualLowerFirst 3 a' l = edgeDualGramFirst 3 a a' := by
  decide +kernel

/-- The factorization of block 4 of the first family. -/
theorem edgeDualFirst_ldl_4 : (∀ l, 0 ≤ edgeDualPivotFirst 4 l) ∧
    ∀ a a', ∑ l, edgeDualPivotFirst 4 l * edgeDualLowerFirst 4 a l *
      edgeDualLowerFirst 4 a' l = edgeDualGramFirst 4 a a' := by
  decide +kernel

/-- The factorization of block 5 of the first family. -/
theorem edgeDualFirst_ldl_5 : (∀ l, 0 ≤ edgeDualPivotFirst 5 l) ∧
    ∀ a a', ∑ l, edgeDualPivotFirst 5 l * edgeDualLowerFirst 5 a l *
      edgeDualLowerFirst 5 a' l = edgeDualGramFirst 5 a a' := by
  decide +kernel

/-- The factorization of block 6 of the first family. -/
theorem edgeDualFirst_ldl_6 : (∀ l, 0 ≤ edgeDualPivotFirst 6 l) ∧
    ∀ a a', ∑ l, edgeDualPivotFirst 6 l * edgeDualLowerFirst 6 a l *
      edgeDualLowerFirst 6 a' l = edgeDualGramFirst 6 a a' := by
  decide +kernel

/-- The factorization of block 7 of the first family. -/
theorem edgeDualFirst_ldl_7 : (∀ l, 0 ≤ edgeDualPivotFirst 7 l) ∧
    ∀ a a', ∑ l, edgeDualPivotFirst 7 l * edgeDualLowerFirst 7 a l *
      edgeDualLowerFirst 7 a' l = edgeDualGramFirst 7 a a' := by
  decide +kernel

/-- The factorization of block 8 of the first family. -/
theorem edgeDualFirst_ldl_8 : (∀ l, 0 ≤ edgeDualPivotFirst 8 l) ∧
    ∀ a a', ∑ l, edgeDualPivotFirst 8 l * edgeDualLowerFirst 8 a l *
      edgeDualLowerFirst 8 a' l = edgeDualGramFirst 8 a a' := by
  decide +kernel

/-- The factorization of block 9 of the first family. -/
theorem edgeDualFirst_ldl_9 : (∀ l, 0 ≤ edgeDualPivotFirst 9 l) ∧
    ∀ a a', ∑ l, edgeDualPivotFirst 9 l * edgeDualLowerFirst 9 a l *
      edgeDualLowerFirst 9 a' l = edgeDualGramFirst 9 a a' := by
  decide +kernel

/-- The factorization of block 10 of the first family. -/
theorem edgeDualFirst_ldl_10 : (∀ l, 0 ≤ edgeDualPivotFirst 10 l) ∧
    ∀ a a', ∑ l, edgeDualPivotFirst 10 l * edgeDualLowerFirst 10 a l *
      edgeDualLowerFirst 10 a' l = edgeDualGramFirst 10 a a' := by
  decide +kernel

/-- The factorization of block 11 of the first family. -/
theorem edgeDualFirst_ldl_11 : (∀ l, 0 ≤ edgeDualPivotFirst 11 l) ∧
    ∀ a a', ∑ l, edgeDualPivotFirst 11 l * edgeDualLowerFirst 11 a l *
      edgeDualLowerFirst 11 a' l = edgeDualGramFirst 11 a a' := by
  decide +kernel

/-- The factorization of block 12 of the first family. -/
theorem edgeDualFirst_ldl_12 : (∀ l, 0 ≤ edgeDualPivotFirst 12 l) ∧
    ∀ a a', ∑ l, edgeDualPivotFirst 12 l * edgeDualLowerFirst 12 a l *
      edgeDualLowerFirst 12 a' l = edgeDualGramFirst 12 a a' := by
  decide +kernel

/-- The factorization of block 13 of the first family. -/
theorem edgeDualFirst_ldl_13 : (∀ l, 0 ≤ edgeDualPivotFirst 13 l) ∧
    ∀ a a', ∑ l, edgeDualPivotFirst 13 l * edgeDualLowerFirst 13 a l *
      edgeDualLowerFirst 13 a' l = edgeDualGramFirst 13 a a' := by
  decide +kernel

/-- The factorization of block 14 of the first family. -/
theorem edgeDualFirst_ldl_14 : (∀ l, 0 ≤ edgeDualPivotFirst 14 l) ∧
    ∀ a a', ∑ l, edgeDualPivotFirst 14 l * edgeDualLowerFirst 14 a l *
      edgeDualLowerFirst 14 a' l = edgeDualGramFirst 14 a a' := by
  decide +kernel

/-- The factorization of block 15 of the first family. -/
theorem edgeDualFirst_ldl_15 : (∀ l, 0 ≤ edgeDualPivotFirst 15 l) ∧
    ∀ a a', ∑ l, edgeDualPivotFirst 15 l * edgeDualLowerFirst 15 a l *
      edgeDualLowerFirst 15 a' l = edgeDualGramFirst 15 a a' := by
  decide +kernel

/-- The pivots of the first family are nonnegative. -/
theorem edgeDualPivotFirst_nonneg : ∀ b l, 0 ≤ edgeDualPivotFirst b l := by
  intro b
  fin_cases b
  exacts [edgeDualFirst_ldl_0.1, edgeDualFirst_ldl_1.1, edgeDualFirst_ldl_2.1,
  edgeDualFirst_ldl_3.1, edgeDualFirst_ldl_4.1, edgeDualFirst_ldl_5.1, edgeDualFirst_ldl_6.1,
  edgeDualFirst_ldl_7.1, edgeDualFirst_ldl_8.1, edgeDualFirst_ldl_9.1, edgeDualFirst_ldl_10.1,
  edgeDualFirst_ldl_11.1, edgeDualFirst_ldl_12.1, edgeDualFirst_ldl_13.1, edgeDualFirst_ldl_14.1,
  edgeDualFirst_ldl_15.1]

/-- The factorizations of the first family are exact. -/
theorem edgeDualFirst_ldl :
    ∀ b a a', ∑ l, edgeDualPivotFirst b l * edgeDualLowerFirst b a l *
      edgeDualLowerFirst b a' l = edgeDualGramFirst b a a' := by
  intro b
  fin_cases b
  exacts [edgeDualFirst_ldl_0.2, edgeDualFirst_ldl_1.2, edgeDualFirst_ldl_2.2,
  edgeDualFirst_ldl_3.2, edgeDualFirst_ldl_4.2, edgeDualFirst_ldl_5.2, edgeDualFirst_ldl_6.2,
  edgeDualFirst_ldl_7.2, edgeDualFirst_ldl_8.2, edgeDualFirst_ldl_9.2, edgeDualFirst_ldl_10.2,
  edgeDualFirst_ldl_11.2, edgeDualFirst_ldl_12.2, edgeDualFirst_ldl_13.2, edgeDualFirst_ldl_14.2,
  edgeDualFirst_ldl_15.2]

end DepolarizingThreshold

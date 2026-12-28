import DepolarizingThreshold.DecomposableEdgeUpperData

/-! The exact factorizations of the first family at p = 739481/3125000.

Each block of `edgeUpperGramFirst` equals `L D Lᵀ` with the fixed rational tables, and every
pivot is nonnegative.

Tactic marks: `decide +kernel` on one fixed block per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The factorization of block 0 of the first family. -/
theorem edgeUpperFirst_ldl_0 : (∀ l, 0 ≤ edgeUpperPivotFirst 0 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotFirst 0 l * edgeUpperLowerFirst 0 a l * edgeUpperLowerFirst 0 a' l =
      edgeUpperGramFirst 0 a a' := by
  decide +kernel

/-- The factorization of block 1 of the first family. -/
theorem edgeUpperFirst_ldl_1 : (∀ l, 0 ≤ edgeUpperPivotFirst 1 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotFirst 1 l * edgeUpperLowerFirst 1 a l * edgeUpperLowerFirst 1 a' l =
      edgeUpperGramFirst 1 a a' := by
  decide +kernel

/-- The factorization of block 2 of the first family. -/
theorem edgeUpperFirst_ldl_2 : (∀ l, 0 ≤ edgeUpperPivotFirst 2 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotFirst 2 l * edgeUpperLowerFirst 2 a l * edgeUpperLowerFirst 2 a' l =
      edgeUpperGramFirst 2 a a' := by
  decide +kernel

/-- The factorization of block 3 of the first family. -/
theorem edgeUpperFirst_ldl_3 : (∀ l, 0 ≤ edgeUpperPivotFirst 3 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotFirst 3 l * edgeUpperLowerFirst 3 a l * edgeUpperLowerFirst 3 a' l =
      edgeUpperGramFirst 3 a a' := by
  decide +kernel

/-- The factorization of block 4 of the first family. -/
theorem edgeUpperFirst_ldl_4 : (∀ l, 0 ≤ edgeUpperPivotFirst 4 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotFirst 4 l * edgeUpperLowerFirst 4 a l * edgeUpperLowerFirst 4 a' l =
      edgeUpperGramFirst 4 a a' := by
  decide +kernel

/-- The factorization of block 5 of the first family. -/
theorem edgeUpperFirst_ldl_5 : (∀ l, 0 ≤ edgeUpperPivotFirst 5 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotFirst 5 l * edgeUpperLowerFirst 5 a l * edgeUpperLowerFirst 5 a' l =
      edgeUpperGramFirst 5 a a' := by
  decide +kernel

/-- The factorization of block 6 of the first family. -/
theorem edgeUpperFirst_ldl_6 : (∀ l, 0 ≤ edgeUpperPivotFirst 6 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotFirst 6 l * edgeUpperLowerFirst 6 a l * edgeUpperLowerFirst 6 a' l =
      edgeUpperGramFirst 6 a a' := by
  decide +kernel

/-- The factorization of block 7 of the first family. -/
theorem edgeUpperFirst_ldl_7 : (∀ l, 0 ≤ edgeUpperPivotFirst 7 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotFirst 7 l * edgeUpperLowerFirst 7 a l * edgeUpperLowerFirst 7 a' l =
      edgeUpperGramFirst 7 a a' := by
  decide +kernel

/-- The factorization of block 8 of the first family. -/
theorem edgeUpperFirst_ldl_8 : (∀ l, 0 ≤ edgeUpperPivotFirst 8 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotFirst 8 l * edgeUpperLowerFirst 8 a l * edgeUpperLowerFirst 8 a' l =
      edgeUpperGramFirst 8 a a' := by
  decide +kernel

/-- The factorization of block 9 of the first family. -/
theorem edgeUpperFirst_ldl_9 : (∀ l, 0 ≤ edgeUpperPivotFirst 9 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotFirst 9 l * edgeUpperLowerFirst 9 a l * edgeUpperLowerFirst 9 a' l =
      edgeUpperGramFirst 9 a a' := by
  decide +kernel

set_option linter.style.longLine false in
/-- The factorization of block 10 of the first family. -/
theorem edgeUpperFirst_ldl_10 : (∀ l, 0 ≤ edgeUpperPivotFirst 10 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotFirst 10 l * edgeUpperLowerFirst 10 a l * edgeUpperLowerFirst 10 a' l =
      edgeUpperGramFirst 10 a a' := by
  decide +kernel

set_option linter.style.longLine false in
/-- The factorization of block 11 of the first family. -/
theorem edgeUpperFirst_ldl_11 : (∀ l, 0 ≤ edgeUpperPivotFirst 11 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotFirst 11 l * edgeUpperLowerFirst 11 a l * edgeUpperLowerFirst 11 a' l =
      edgeUpperGramFirst 11 a a' := by
  decide +kernel

set_option linter.style.longLine false in
/-- The factorization of block 12 of the first family. -/
theorem edgeUpperFirst_ldl_12 : (∀ l, 0 ≤ edgeUpperPivotFirst 12 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotFirst 12 l * edgeUpperLowerFirst 12 a l * edgeUpperLowerFirst 12 a' l =
      edgeUpperGramFirst 12 a a' := by
  decide +kernel

set_option linter.style.longLine false in
/-- The factorization of block 13 of the first family. -/
theorem edgeUpperFirst_ldl_13 : (∀ l, 0 ≤ edgeUpperPivotFirst 13 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotFirst 13 l * edgeUpperLowerFirst 13 a l * edgeUpperLowerFirst 13 a' l =
      edgeUpperGramFirst 13 a a' := by
  decide +kernel

set_option linter.style.longLine false in
/-- The factorization of block 14 of the first family. -/
theorem edgeUpperFirst_ldl_14 : (∀ l, 0 ≤ edgeUpperPivotFirst 14 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotFirst 14 l * edgeUpperLowerFirst 14 a l * edgeUpperLowerFirst 14 a' l =
      edgeUpperGramFirst 14 a a' := by
  decide +kernel

set_option linter.style.longLine false in
/-- The factorization of block 15 of the first family. -/
theorem edgeUpperFirst_ldl_15 : (∀ l, 0 ≤ edgeUpperPivotFirst 15 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotFirst 15 l * edgeUpperLowerFirst 15 a l * edgeUpperLowerFirst 15 a' l =
      edgeUpperGramFirst 15 a a' := by
  decide +kernel

/-- The pivots of the first family are nonnegative. -/
theorem edgeUpperPivotFirst_nonneg : ∀ b l, 0 ≤ edgeUpperPivotFirst b l := by
  intro b
  fin_cases b
  exacts [edgeUpperFirst_ldl_0.1, edgeUpperFirst_ldl_1.1, edgeUpperFirst_ldl_2.1,
  edgeUpperFirst_ldl_3.1, edgeUpperFirst_ldl_4.1, edgeUpperFirst_ldl_5.1, edgeUpperFirst_ldl_6.1,
  edgeUpperFirst_ldl_7.1, edgeUpperFirst_ldl_8.1, edgeUpperFirst_ldl_9.1, edgeUpperFirst_ldl_10.1,
  edgeUpperFirst_ldl_11.1, edgeUpperFirst_ldl_12.1, edgeUpperFirst_ldl_13.1,
  edgeUpperFirst_ldl_14.1, edgeUpperFirst_ldl_15.1]

set_option linter.style.longLine false in
/-- The factorizations of the first family are exact. -/
theorem edgeUpperFirst_ldl :
    ∀ b a a', ∑ l, edgeUpperPivotFirst b l * edgeUpperLowerFirst b a l * edgeUpperLowerFirst b a' l =
      edgeUpperGramFirst b a a' := by
  intro b
  fin_cases b
  exacts [edgeUpperFirst_ldl_0.2, edgeUpperFirst_ldl_1.2, edgeUpperFirst_ldl_2.2,
  edgeUpperFirst_ldl_3.2, edgeUpperFirst_ldl_4.2, edgeUpperFirst_ldl_5.2, edgeUpperFirst_ldl_6.2,
  edgeUpperFirst_ldl_7.2, edgeUpperFirst_ldl_8.2, edgeUpperFirst_ldl_9.2, edgeUpperFirst_ldl_10.2,
  edgeUpperFirst_ldl_11.2, edgeUpperFirst_ldl_12.2, edgeUpperFirst_ldl_13.2,
  edgeUpperFirst_ldl_14.2, edgeUpperFirst_ldl_15.2]

end DepolarizingThreshold

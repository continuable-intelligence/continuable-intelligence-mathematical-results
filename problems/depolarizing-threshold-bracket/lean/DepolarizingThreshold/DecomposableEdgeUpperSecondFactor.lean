import DepolarizingThreshold.DecomposableEdgeUpperData

/-! The exact factorizations of the second family at p = 739481/3125000.

Each block of `edgeUpperGramSecond` equals `L D Lᵀ` with the fixed rational tables, and every
pivot is nonnegative.

Tactic marks: `decide +kernel` on one fixed block per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

set_option linter.style.longLine false in
/-- The factorization of block 0 of the second family. -/
theorem edgeUpperSecond_ldl_0 : (∀ l, 0 ≤ edgeUpperPivotSecond 0 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotSecond 0 l * edgeUpperLowerSecond 0 a l * edgeUpperLowerSecond 0 a' l =
      edgeUpperGramSecond 0 a a' := by
  decide +kernel

set_option linter.style.longLine false in
/-- The factorization of block 1 of the second family. -/
theorem edgeUpperSecond_ldl_1 : (∀ l, 0 ≤ edgeUpperPivotSecond 1 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotSecond 1 l * edgeUpperLowerSecond 1 a l * edgeUpperLowerSecond 1 a' l =
      edgeUpperGramSecond 1 a a' := by
  decide +kernel

set_option linter.style.longLine false in
/-- The factorization of block 2 of the second family. -/
theorem edgeUpperSecond_ldl_2 : (∀ l, 0 ≤ edgeUpperPivotSecond 2 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotSecond 2 l * edgeUpperLowerSecond 2 a l * edgeUpperLowerSecond 2 a' l =
      edgeUpperGramSecond 2 a a' := by
  decide +kernel

set_option linter.style.longLine false in
/-- The factorization of block 3 of the second family. -/
theorem edgeUpperSecond_ldl_3 : (∀ l, 0 ≤ edgeUpperPivotSecond 3 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotSecond 3 l * edgeUpperLowerSecond 3 a l * edgeUpperLowerSecond 3 a' l =
      edgeUpperGramSecond 3 a a' := by
  decide +kernel

set_option linter.style.longLine false in
/-- The factorization of block 4 of the second family. -/
theorem edgeUpperSecond_ldl_4 : (∀ l, 0 ≤ edgeUpperPivotSecond 4 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotSecond 4 l * edgeUpperLowerSecond 4 a l * edgeUpperLowerSecond 4 a' l =
      edgeUpperGramSecond 4 a a' := by
  decide +kernel

set_option linter.style.longLine false in
/-- The factorization of block 5 of the second family. -/
theorem edgeUpperSecond_ldl_5 : (∀ l, 0 ≤ edgeUpperPivotSecond 5 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotSecond 5 l * edgeUpperLowerSecond 5 a l * edgeUpperLowerSecond 5 a' l =
      edgeUpperGramSecond 5 a a' := by
  decide +kernel

set_option linter.style.longLine false in
/-- The factorization of block 6 of the second family. -/
theorem edgeUpperSecond_ldl_6 : (∀ l, 0 ≤ edgeUpperPivotSecond 6 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotSecond 6 l * edgeUpperLowerSecond 6 a l * edgeUpperLowerSecond 6 a' l =
      edgeUpperGramSecond 6 a a' := by
  decide +kernel

set_option linter.style.longLine false in
/-- The factorization of block 7 of the second family. -/
theorem edgeUpperSecond_ldl_7 : (∀ l, 0 ≤ edgeUpperPivotSecond 7 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotSecond 7 l * edgeUpperLowerSecond 7 a l * edgeUpperLowerSecond 7 a' l =
      edgeUpperGramSecond 7 a a' := by
  decide +kernel

set_option linter.style.longLine false in
/-- The factorization of block 8 of the second family. -/
theorem edgeUpperSecond_ldl_8 : (∀ l, 0 ≤ edgeUpperPivotSecond 8 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotSecond 8 l * edgeUpperLowerSecond 8 a l * edgeUpperLowerSecond 8 a' l =
      edgeUpperGramSecond 8 a a' := by
  decide +kernel

set_option linter.style.longLine false in
/-- The factorization of block 9 of the second family. -/
theorem edgeUpperSecond_ldl_9 : (∀ l, 0 ≤ edgeUpperPivotSecond 9 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotSecond 9 l * edgeUpperLowerSecond 9 a l * edgeUpperLowerSecond 9 a' l =
      edgeUpperGramSecond 9 a a' := by
  decide +kernel

set_option linter.style.longLine false in
/-- The factorization of block 10 of the second family. -/
theorem edgeUpperSecond_ldl_10 : (∀ l, 0 ≤ edgeUpperPivotSecond 10 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotSecond 10 l * edgeUpperLowerSecond 10 a l * edgeUpperLowerSecond 10 a' l =
      edgeUpperGramSecond 10 a a' := by
  decide +kernel

set_option linter.style.longLine false in
/-- The factorization of block 11 of the second family. -/
theorem edgeUpperSecond_ldl_11 : (∀ l, 0 ≤ edgeUpperPivotSecond 11 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotSecond 11 l * edgeUpperLowerSecond 11 a l * edgeUpperLowerSecond 11 a' l =
      edgeUpperGramSecond 11 a a' := by
  decide +kernel

set_option linter.style.longLine false in
/-- The factorization of block 12 of the second family. -/
theorem edgeUpperSecond_ldl_12 : (∀ l, 0 ≤ edgeUpperPivotSecond 12 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotSecond 12 l * edgeUpperLowerSecond 12 a l * edgeUpperLowerSecond 12 a' l =
      edgeUpperGramSecond 12 a a' := by
  decide +kernel

set_option linter.style.longLine false in
/-- The factorization of block 13 of the second family. -/
theorem edgeUpperSecond_ldl_13 : (∀ l, 0 ≤ edgeUpperPivotSecond 13 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotSecond 13 l * edgeUpperLowerSecond 13 a l * edgeUpperLowerSecond 13 a' l =
      edgeUpperGramSecond 13 a a' := by
  decide +kernel

set_option linter.style.longLine false in
/-- The factorization of block 14 of the second family. -/
theorem edgeUpperSecond_ldl_14 : (∀ l, 0 ≤ edgeUpperPivotSecond 14 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotSecond 14 l * edgeUpperLowerSecond 14 a l * edgeUpperLowerSecond 14 a' l =
      edgeUpperGramSecond 14 a a' := by
  decide +kernel

set_option linter.style.longLine false in
/-- The factorization of block 15 of the second family. -/
theorem edgeUpperSecond_ldl_15 : (∀ l, 0 ≤ edgeUpperPivotSecond 15 l) ∧
    ∀ a a', ∑ l, edgeUpperPivotSecond 15 l * edgeUpperLowerSecond 15 a l * edgeUpperLowerSecond 15 a' l =
      edgeUpperGramSecond 15 a a' := by
  decide +kernel

/-- The pivots of the second family are nonnegative. -/
theorem edgeUpperPivotSecond_nonneg : ∀ b l, 0 ≤ edgeUpperPivotSecond b l := by
  intro b
  fin_cases b
  exacts [edgeUpperSecond_ldl_0.1, edgeUpperSecond_ldl_1.1, edgeUpperSecond_ldl_2.1,
  edgeUpperSecond_ldl_3.1, edgeUpperSecond_ldl_4.1, edgeUpperSecond_ldl_5.1,
  edgeUpperSecond_ldl_6.1, edgeUpperSecond_ldl_7.1, edgeUpperSecond_ldl_8.1,
  edgeUpperSecond_ldl_9.1, edgeUpperSecond_ldl_10.1, edgeUpperSecond_ldl_11.1,
  edgeUpperSecond_ldl_12.1, edgeUpperSecond_ldl_13.1, edgeUpperSecond_ldl_14.1,
  edgeUpperSecond_ldl_15.1]

set_option linter.style.longLine false in
/-- The factorizations of the second family are exact. -/
theorem edgeUpperSecond_ldl :
    ∀ b a a', ∑ l, edgeUpperPivotSecond b l * edgeUpperLowerSecond b a l * edgeUpperLowerSecond b a' l =
      edgeUpperGramSecond b a a' := by
  intro b
  fin_cases b
  exacts [edgeUpperSecond_ldl_0.2, edgeUpperSecond_ldl_1.2, edgeUpperSecond_ldl_2.2,
  edgeUpperSecond_ldl_3.2, edgeUpperSecond_ldl_4.2, edgeUpperSecond_ldl_5.2,
  edgeUpperSecond_ldl_6.2, edgeUpperSecond_ldl_7.2, edgeUpperSecond_ldl_8.2,
  edgeUpperSecond_ldl_9.2, edgeUpperSecond_ldl_10.2, edgeUpperSecond_ldl_11.2,
  edgeUpperSecond_ldl_12.2, edgeUpperSecond_ldl_13.2, edgeUpperSecond_ldl_14.2,
  edgeUpperSecond_ldl_15.2]

end DepolarizingThreshold

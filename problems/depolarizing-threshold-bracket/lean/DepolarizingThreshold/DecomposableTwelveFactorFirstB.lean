import DepolarizingThreshold.DecomposableTwelveFactorFirstA

/-! The exact `L D Lᵀ` factorizations of the Gram tables of the first family on twelve sites
at `p = 10/41`, blocks `17, …, 32` (`twelveFirst_ldl_b`). Tactic marks: `decide +kernel` on
fixed tables, one block per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem twelveFirst_ldl_17 : (∀ l, 0 ≤ twelveFirstPivot 17 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 17 l * twelveFirstLower 17 a l * twelveFirstLower 17 a' l =
      twelveGramFirst 17 a a' := by
  decide +kernel

theorem twelveFirst_ldl_18 : (∀ l, 0 ≤ twelveFirstPivot 18 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 18 l * twelveFirstLower 18 a l * twelveFirstLower 18 a' l =
      twelveGramFirst 18 a a' := by
  decide +kernel

theorem twelveFirst_ldl_19 : (∀ l, 0 ≤ twelveFirstPivot 19 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 19 l * twelveFirstLower 19 a l * twelveFirstLower 19 a' l =
      twelveGramFirst 19 a a' := by
  decide +kernel

theorem twelveFirst_ldl_20 : (∀ l, 0 ≤ twelveFirstPivot 20 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 20 l * twelveFirstLower 20 a l * twelveFirstLower 20 a' l =
      twelveGramFirst 20 a a' := by
  decide +kernel

theorem twelveFirst_ldl_21 : (∀ l, 0 ≤ twelveFirstPivot 21 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 21 l * twelveFirstLower 21 a l * twelveFirstLower 21 a' l =
      twelveGramFirst 21 a a' := by
  decide +kernel

theorem twelveFirst_ldl_22 : (∀ l, 0 ≤ twelveFirstPivot 22 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 22 l * twelveFirstLower 22 a l * twelveFirstLower 22 a' l =
      twelveGramFirst 22 a a' := by
  decide +kernel

theorem twelveFirst_ldl_23 : (∀ l, 0 ≤ twelveFirstPivot 23 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 23 l * twelveFirstLower 23 a l * twelveFirstLower 23 a' l =
      twelveGramFirst 23 a a' := by
  decide +kernel

theorem twelveFirst_ldl_24 : (∀ l, 0 ≤ twelveFirstPivot 24 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 24 l * twelveFirstLower 24 a l * twelveFirstLower 24 a' l =
      twelveGramFirst 24 a a' := by
  decide +kernel

theorem twelveFirst_ldl_25 : (∀ l, 0 ≤ twelveFirstPivot 25 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 25 l * twelveFirstLower 25 a l * twelveFirstLower 25 a' l =
      twelveGramFirst 25 a a' := by
  decide +kernel

theorem twelveFirst_ldl_26 : (∀ l, 0 ≤ twelveFirstPivot 26 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 26 l * twelveFirstLower 26 a l * twelveFirstLower 26 a' l =
      twelveGramFirst 26 a a' := by
  decide +kernel

theorem twelveFirst_ldl_27 : (∀ l, 0 ≤ twelveFirstPivot 27 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 27 l * twelveFirstLower 27 a l * twelveFirstLower 27 a' l =
      twelveGramFirst 27 a a' := by
  decide +kernel

theorem twelveFirst_ldl_28 : (∀ l, 0 ≤ twelveFirstPivot 28 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 28 l * twelveFirstLower 28 a l * twelveFirstLower 28 a' l =
      twelveGramFirst 28 a a' := by
  decide +kernel

theorem twelveFirst_ldl_29 : (∀ l, 0 ≤ twelveFirstPivot 29 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 29 l * twelveFirstLower 29 a l * twelveFirstLower 29 a' l =
      twelveGramFirst 29 a a' := by
  decide +kernel

theorem twelveFirst_ldl_30 : (∀ l, 0 ≤ twelveFirstPivot 30 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 30 l * twelveFirstLower 30 a l * twelveFirstLower 30 a' l =
      twelveGramFirst 30 a a' := by
  decide +kernel

theorem twelveFirst_ldl_31 : (∀ l, 0 ≤ twelveFirstPivot 31 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 31 l * twelveFirstLower 31 a l * twelveFirstLower 31 a' l =
      twelveGramFirst 31 a a' := by
  decide +kernel

theorem twelveFirst_ldl_32 : (∀ l, 0 ≤ twelveFirstPivot 32 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 32 l * twelveFirstLower 32 a l * twelveFirstLower 32 a' l =
      twelveGramFirst 32 a a' := by
  decide +kernel

end DepolarizingThreshold

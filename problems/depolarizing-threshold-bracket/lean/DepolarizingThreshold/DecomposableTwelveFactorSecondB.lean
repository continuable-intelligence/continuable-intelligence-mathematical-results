import DepolarizingThreshold.DecomposableTwelveFactorSecondA

/-! The exact `L D Lᵀ` factorizations of the Gram tables of the second family on twelve sites
at `p = 10/41`, blocks `17, …, 32` (`twelveSecond_ldl_b`). Tactic marks: `decide +kernel` on
fixed tables, one block per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem twelveSecond_ldl_17 : (∀ l, 0 ≤ twelveSecondPivot 17 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 17 l * twelveSecondLower 17 a l * twelveSecondLower 17 a' l =
      twelveGramSecond 17 a a' := by
  decide +kernel

theorem twelveSecond_ldl_18 : (∀ l, 0 ≤ twelveSecondPivot 18 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 18 l * twelveSecondLower 18 a l * twelveSecondLower 18 a' l =
      twelveGramSecond 18 a a' := by
  decide +kernel

theorem twelveSecond_ldl_19 : (∀ l, 0 ≤ twelveSecondPivot 19 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 19 l * twelveSecondLower 19 a l * twelveSecondLower 19 a' l =
      twelveGramSecond 19 a a' := by
  decide +kernel

theorem twelveSecond_ldl_20 : (∀ l, 0 ≤ twelveSecondPivot 20 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 20 l * twelveSecondLower 20 a l * twelveSecondLower 20 a' l =
      twelveGramSecond 20 a a' := by
  decide +kernel

theorem twelveSecond_ldl_21 : (∀ l, 0 ≤ twelveSecondPivot 21 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 21 l * twelveSecondLower 21 a l * twelveSecondLower 21 a' l =
      twelveGramSecond 21 a a' := by
  decide +kernel

theorem twelveSecond_ldl_22 : (∀ l, 0 ≤ twelveSecondPivot 22 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 22 l * twelveSecondLower 22 a l * twelveSecondLower 22 a' l =
      twelveGramSecond 22 a a' := by
  decide +kernel

theorem twelveSecond_ldl_23 : (∀ l, 0 ≤ twelveSecondPivot 23 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 23 l * twelveSecondLower 23 a l * twelveSecondLower 23 a' l =
      twelveGramSecond 23 a a' := by
  decide +kernel

theorem twelveSecond_ldl_24 : (∀ l, 0 ≤ twelveSecondPivot 24 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 24 l * twelveSecondLower 24 a l * twelveSecondLower 24 a' l =
      twelveGramSecond 24 a a' := by
  decide +kernel

theorem twelveSecond_ldl_25 : (∀ l, 0 ≤ twelveSecondPivot 25 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 25 l * twelveSecondLower 25 a l * twelveSecondLower 25 a' l =
      twelveGramSecond 25 a a' := by
  decide +kernel

theorem twelveSecond_ldl_26 : (∀ l, 0 ≤ twelveSecondPivot 26 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 26 l * twelveSecondLower 26 a l * twelveSecondLower 26 a' l =
      twelveGramSecond 26 a a' := by
  decide +kernel

theorem twelveSecond_ldl_27 : (∀ l, 0 ≤ twelveSecondPivot 27 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 27 l * twelveSecondLower 27 a l * twelveSecondLower 27 a' l =
      twelveGramSecond 27 a a' := by
  decide +kernel

theorem twelveSecond_ldl_28 : (∀ l, 0 ≤ twelveSecondPivot 28 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 28 l * twelveSecondLower 28 a l * twelveSecondLower 28 a' l =
      twelveGramSecond 28 a a' := by
  decide +kernel

theorem twelveSecond_ldl_29 : (∀ l, 0 ≤ twelveSecondPivot 29 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 29 l * twelveSecondLower 29 a l * twelveSecondLower 29 a' l =
      twelveGramSecond 29 a a' := by
  decide +kernel

theorem twelveSecond_ldl_30 : (∀ l, 0 ≤ twelveSecondPivot 30 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 30 l * twelveSecondLower 30 a l * twelveSecondLower 30 a' l =
      twelveGramSecond 30 a a' := by
  decide +kernel

theorem twelveSecond_ldl_31 : (∀ l, 0 ≤ twelveSecondPivot 31 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 31 l * twelveSecondLower 31 a l * twelveSecondLower 31 a' l =
      twelveGramSecond 31 a a' := by
  decide +kernel

theorem twelveSecond_ldl_32 : (∀ l, 0 ≤ twelveSecondPivot 32 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 32 l * twelveSecondLower 32 a l * twelveSecondLower 32 a' l =
      twelveGramSecond 32 a a' := by
  decide +kernel

end DepolarizingThreshold

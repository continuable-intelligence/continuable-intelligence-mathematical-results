import DepolarizingThreshold.DecomposableTwelveFactorSecondB

/-! The exact `L D Lᵀ` factorizations of the Gram tables of the second family on twelve sites
at `p = 10/41`, blocks `33, …, 48` (`twelveSecond_ldl_b`), and all blocks together
(`twelveSecond_ldl`). Tactic marks: `decide +kernel` on fixed tables, one block per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem twelveSecond_ldl_33 : (∀ l, 0 ≤ twelveSecondPivot 33 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 33 l * twelveSecondLower 33 a l * twelveSecondLower 33 a' l =
      twelveGramSecond 33 a a' := by
  decide +kernel

theorem twelveSecond_ldl_34 : (∀ l, 0 ≤ twelveSecondPivot 34 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 34 l * twelveSecondLower 34 a l * twelveSecondLower 34 a' l =
      twelveGramSecond 34 a a' := by
  decide +kernel

theorem twelveSecond_ldl_35 : (∀ l, 0 ≤ twelveSecondPivot 35 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 35 l * twelveSecondLower 35 a l * twelveSecondLower 35 a' l =
      twelveGramSecond 35 a a' := by
  decide +kernel

theorem twelveSecond_ldl_36 : (∀ l, 0 ≤ twelveSecondPivot 36 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 36 l * twelveSecondLower 36 a l * twelveSecondLower 36 a' l =
      twelveGramSecond 36 a a' := by
  decide +kernel

theorem twelveSecond_ldl_37 : (∀ l, 0 ≤ twelveSecondPivot 37 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 37 l * twelveSecondLower 37 a l * twelveSecondLower 37 a' l =
      twelveGramSecond 37 a a' := by
  decide +kernel

theorem twelveSecond_ldl_38 : (∀ l, 0 ≤ twelveSecondPivot 38 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 38 l * twelveSecondLower 38 a l * twelveSecondLower 38 a' l =
      twelveGramSecond 38 a a' := by
  decide +kernel

theorem twelveSecond_ldl_39 : (∀ l, 0 ≤ twelveSecondPivot 39 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 39 l * twelveSecondLower 39 a l * twelveSecondLower 39 a' l =
      twelveGramSecond 39 a a' := by
  decide +kernel

theorem twelveSecond_ldl_40 : (∀ l, 0 ≤ twelveSecondPivot 40 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 40 l * twelveSecondLower 40 a l * twelveSecondLower 40 a' l =
      twelveGramSecond 40 a a' := by
  decide +kernel

theorem twelveSecond_ldl_41 : (∀ l, 0 ≤ twelveSecondPivot 41 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 41 l * twelveSecondLower 41 a l * twelveSecondLower 41 a' l =
      twelveGramSecond 41 a a' := by
  decide +kernel

theorem twelveSecond_ldl_42 : (∀ l, 0 ≤ twelveSecondPivot 42 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 42 l * twelveSecondLower 42 a l * twelveSecondLower 42 a' l =
      twelveGramSecond 42 a a' := by
  decide +kernel

theorem twelveSecond_ldl_43 : (∀ l, 0 ≤ twelveSecondPivot 43 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 43 l * twelveSecondLower 43 a l * twelveSecondLower 43 a' l =
      twelveGramSecond 43 a a' := by
  decide +kernel

theorem twelveSecond_ldl_44 : (∀ l, 0 ≤ twelveSecondPivot 44 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 44 l * twelveSecondLower 44 a l * twelveSecondLower 44 a' l =
      twelveGramSecond 44 a a' := by
  decide +kernel

theorem twelveSecond_ldl_45 : (∀ l, 0 ≤ twelveSecondPivot 45 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 45 l * twelveSecondLower 45 a l * twelveSecondLower 45 a' l =
      twelveGramSecond 45 a a' := by
  decide +kernel

theorem twelveSecond_ldl_46 : (∀ l, 0 ≤ twelveSecondPivot 46 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 46 l * twelveSecondLower 46 a l * twelveSecondLower 46 a' l =
      twelveGramSecond 46 a a' := by
  decide +kernel

theorem twelveSecond_ldl_47 : (∀ l, 0 ≤ twelveSecondPivot 47 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 47 l * twelveSecondLower 47 a l * twelveSecondLower 47 a' l =
      twelveGramSecond 47 a a' := by
  decide +kernel

theorem twelveSecond_ldl_48 : (∀ l, 0 ≤ twelveSecondPivot 48 l) ∧
    ∀ a a', ∑ l, twelveSecondPivot 48 l * twelveSecondLower 48 a l * twelveSecondLower 48 a' l =
      twelveGramSecond 48 a a' := by
  decide +kernel

theorem twelveSecond_ldl : ∀ b, (∀ l, 0 ≤ twelveSecondPivot b l) ∧
    ∀ a a', ∑ l, twelveSecondPivot b l * twelveSecondLower b a l * twelveSecondLower b a' l =
      twelveGramSecond b a a' := by
  intro b
  fin_cases b
  exacts [twelveSecond_ldl_0, twelveSecond_ldl_1, twelveSecond_ldl_2, twelveSecond_ldl_3,
    twelveSecond_ldl_4, twelveSecond_ldl_5, twelveSecond_ldl_6, twelveSecond_ldl_7,
    twelveSecond_ldl_8, twelveSecond_ldl_9, twelveSecond_ldl_10, twelveSecond_ldl_11,
    twelveSecond_ldl_12, twelveSecond_ldl_13, twelveSecond_ldl_14, twelveSecond_ldl_15,
    twelveSecond_ldl_16, twelveSecond_ldl_17, twelveSecond_ldl_18, twelveSecond_ldl_19,
    twelveSecond_ldl_20, twelveSecond_ldl_21, twelveSecond_ldl_22, twelveSecond_ldl_23,
    twelveSecond_ldl_24, twelveSecond_ldl_25, twelveSecond_ldl_26, twelveSecond_ldl_27,
    twelveSecond_ldl_28, twelveSecond_ldl_29, twelveSecond_ldl_30, twelveSecond_ldl_31,
    twelveSecond_ldl_32, twelveSecond_ldl_33, twelveSecond_ldl_34, twelveSecond_ldl_35,
    twelveSecond_ldl_36, twelveSecond_ldl_37, twelveSecond_ldl_38, twelveSecond_ldl_39,
    twelveSecond_ldl_40, twelveSecond_ldl_41, twelveSecond_ldl_42, twelveSecond_ldl_43,
    twelveSecond_ldl_44, twelveSecond_ldl_45, twelveSecond_ldl_46, twelveSecond_ldl_47,
    twelveSecond_ldl_48]

end DepolarizingThreshold

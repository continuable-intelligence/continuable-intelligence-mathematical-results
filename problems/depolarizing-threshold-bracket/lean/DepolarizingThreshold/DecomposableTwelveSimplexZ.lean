import DepolarizingThreshold.DecomposableTwelveDefect

/-! The twelve-site defect vanishes at the points `(a, b, c, d, 1)` of the simplex of sum at most
`12` named by the lemmas of this module (`twelvePoint_a_b_c_d`), from `(6, 0, 2, 2)` to
`(6, 4, 2, 0)` in lexicographic order: one kernel evaluation per point on the fixed tables.
Tactic marks: `decide +kernel` on fixed tables, one point per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem twelvePoint_6_0_2_2 :
    twelveDefectList (6 : ℕ) (0 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_0_2_3 :
    twelveDefectList (6 : ℕ) (0 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_0_2_4 :
    twelveDefectList (6 : ℕ) (0 : ℕ) (2 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_0_3_0 :
    twelveDefectList (6 : ℕ) (0 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_0_3_1 :
    twelveDefectList (6 : ℕ) (0 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_0_3_2 :
    twelveDefectList (6 : ℕ) (0 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_0_3_3 :
    twelveDefectList (6 : ℕ) (0 : ℕ) (3 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_0_4_0 :
    twelveDefectList (6 : ℕ) (0 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_0_4_1 :
    twelveDefectList (6 : ℕ) (0 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_0_4_2 :
    twelveDefectList (6 : ℕ) (0 : ℕ) (4 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_0_5_0 :
    twelveDefectList (6 : ℕ) (0 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_0_5_1 :
    twelveDefectList (6 : ℕ) (0 : ℕ) (5 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_0_6_0 :
    twelveDefectList (6 : ℕ) (0 : ℕ) (6 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_1_0_0 :
    twelveDefectList (6 : ℕ) (1 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_1_0_1 :
    twelveDefectList (6 : ℕ) (1 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_1_0_2 :
    twelveDefectList (6 : ℕ) (1 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_1_0_3 :
    twelveDefectList (6 : ℕ) (1 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_1_0_4 :
    twelveDefectList (6 : ℕ) (1 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_1_0_5 :
    twelveDefectList (6 : ℕ) (1 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_1_1_0 :
    twelveDefectList (6 : ℕ) (1 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_1_1_1 :
    twelveDefectList (6 : ℕ) (1 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_1_1_2 :
    twelveDefectList (6 : ℕ) (1 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_1_1_3 :
    twelveDefectList (6 : ℕ) (1 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_1_1_4 :
    twelveDefectList (6 : ℕ) (1 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_1_2_0 :
    twelveDefectList (6 : ℕ) (1 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_1_2_1 :
    twelveDefectList (6 : ℕ) (1 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_1_2_2 :
    twelveDefectList (6 : ℕ) (1 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_1_2_3 :
    twelveDefectList (6 : ℕ) (1 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_1_3_0 :
    twelveDefectList (6 : ℕ) (1 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_1_3_1 :
    twelveDefectList (6 : ℕ) (1 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_1_3_2 :
    twelveDefectList (6 : ℕ) (1 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_1_4_0 :
    twelveDefectList (6 : ℕ) (1 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_1_4_1 :
    twelveDefectList (6 : ℕ) (1 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_1_5_0 :
    twelveDefectList (6 : ℕ) (1 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_2_0_0 :
    twelveDefectList (6 : ℕ) (2 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_2_0_1 :
    twelveDefectList (6 : ℕ) (2 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_2_0_2 :
    twelveDefectList (6 : ℕ) (2 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_2_0_3 :
    twelveDefectList (6 : ℕ) (2 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_2_0_4 :
    twelveDefectList (6 : ℕ) (2 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_2_1_0 :
    twelveDefectList (6 : ℕ) (2 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_2_1_1 :
    twelveDefectList (6 : ℕ) (2 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_2_1_2 :
    twelveDefectList (6 : ℕ) (2 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_2_1_3 :
    twelveDefectList (6 : ℕ) (2 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_2_2_0 :
    twelveDefectList (6 : ℕ) (2 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_2_2_1 :
    twelveDefectList (6 : ℕ) (2 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_2_2_2 :
    twelveDefectList (6 : ℕ) (2 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_2_3_0 :
    twelveDefectList (6 : ℕ) (2 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_2_3_1 :
    twelveDefectList (6 : ℕ) (2 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_2_4_0 :
    twelveDefectList (6 : ℕ) (2 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_3_0_0 :
    twelveDefectList (6 : ℕ) (3 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_3_0_1 :
    twelveDefectList (6 : ℕ) (3 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_3_0_2 :
    twelveDefectList (6 : ℕ) (3 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_3_0_3 :
    twelveDefectList (6 : ℕ) (3 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_3_1_0 :
    twelveDefectList (6 : ℕ) (3 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_3_1_1 :
    twelveDefectList (6 : ℕ) (3 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_3_1_2 :
    twelveDefectList (6 : ℕ) (3 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_3_2_0 :
    twelveDefectList (6 : ℕ) (3 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_3_2_1 :
    twelveDefectList (6 : ℕ) (3 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_3_3_0 :
    twelveDefectList (6 : ℕ) (3 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_4_0_0 :
    twelveDefectList (6 : ℕ) (4 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_4_0_1 :
    twelveDefectList (6 : ℕ) (4 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_4_0_2 :
    twelveDefectList (6 : ℕ) (4 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_4_1_0 :
    twelveDefectList (6 : ℕ) (4 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_4_1_1 :
    twelveDefectList (6 : ℕ) (4 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_6_4_2_0 :
    twelveDefectList (6 : ℕ) (4 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

end DepolarizingThreshold

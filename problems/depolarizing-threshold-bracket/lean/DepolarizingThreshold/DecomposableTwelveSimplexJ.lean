import DepolarizingThreshold.DecomposableTwelveDefect

/-! The twelve-site defect vanishes at the points `(a, b, c, d, 1)` of the simplex of sum at most
`12` named by the lemmas of this module (`twelvePoint_a_b_c_d`), from `(1, 1, 6, 1)` to
`(1, 2, 7, 1)` in lexicographic order: one kernel evaluation per point on the fixed tables.
Tactic marks: `decide +kernel` on fixed tables, one point per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem twelvePoint_1_1_6_1 :
    twelveDefectList (1 : ℕ) (1 : ℕ) (6 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_1_6_2 :
    twelveDefectList (1 : ℕ) (1 : ℕ) (6 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_1_6_3 :
    twelveDefectList (1 : ℕ) (1 : ℕ) (6 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_1_6_4 :
    twelveDefectList (1 : ℕ) (1 : ℕ) (6 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_1_7_0 :
    twelveDefectList (1 : ℕ) (1 : ℕ) (7 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_1_7_1 :
    twelveDefectList (1 : ℕ) (1 : ℕ) (7 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_1_7_2 :
    twelveDefectList (1 : ℕ) (1 : ℕ) (7 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_1_7_3 :
    twelveDefectList (1 : ℕ) (1 : ℕ) (7 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_1_8_0 :
    twelveDefectList (1 : ℕ) (1 : ℕ) (8 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_1_8_1 :
    twelveDefectList (1 : ℕ) (1 : ℕ) (8 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_1_8_2 :
    twelveDefectList (1 : ℕ) (1 : ℕ) (8 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_1_9_0 :
    twelveDefectList (1 : ℕ) (1 : ℕ) (9 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_1_9_1 :
    twelveDefectList (1 : ℕ) (1 : ℕ) (9 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_1_10_0 :
    twelveDefectList (1 : ℕ) (1 : ℕ) (10 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_0_0 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_0_1 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_0_2 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_0_3 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_0_4 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_0_5 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_0_6 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_0_7 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_0_8 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_0_9 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (9 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_1_0 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_1_1 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_1_2 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_1_3 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_1_4 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_1_5 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_1_6 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_1_7 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_1_8 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_2_0 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_2_1 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_2_2 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_2_3 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_2_4 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (2 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_2_5 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (2 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_2_6 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (2 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_2_7 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (2 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_3_0 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_3_1 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_3_2 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_3_3 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (3 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_3_4 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (3 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_3_5 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (3 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_3_6 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (3 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_4_0 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_4_1 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_4_2 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (4 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_4_3 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (4 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_4_4 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (4 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_4_5 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (4 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_5_0 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_5_1 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (5 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_5_2 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (5 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_5_3 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (5 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_5_4 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (5 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_6_0 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (6 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_6_1 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (6 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_6_2 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (6 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_6_3 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (6 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_7_0 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (7 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_7_1 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (7 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

end DepolarizingThreshold

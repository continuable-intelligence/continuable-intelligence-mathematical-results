import DepolarizingThreshold.DecomposableTwelveDefect

/-! The twelve-site defect vanishes at the points `(a, b, c, d, 1)` of the simplex of sum at most
`12` named by the lemmas of this module (`twelvePoint_a_b_c_d`), from `(1, 2, 7, 2)` to
`(1, 4, 2, 0)` in lexicographic order: one kernel evaluation per point on the fixed tables.
Tactic marks: `decide +kernel` on fixed tables, one point per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem twelvePoint_1_2_7_2 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (7 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_8_0 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (8 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_8_1 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (8 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_2_9_0 :
    twelveDefectList (1 : ℕ) (2 : ℕ) (9 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_0_0 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_0_1 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_0_2 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_0_3 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_0_4 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_0_5 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_0_6 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (0 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_0_7 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (0 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_0_8 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (0 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_1_0 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_1_1 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_1_2 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_1_3 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_1_4 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_1_5 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (1 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_1_6 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (1 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_1_7 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (1 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_2_0 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_2_1 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_2_2 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_2_3 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_2_4 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (2 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_2_5 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (2 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_2_6 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (2 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_3_0 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_3_1 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_3_2 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_3_3 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (3 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_3_4 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (3 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_3_5 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (3 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_4_0 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_4_1 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_4_2 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (4 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_4_3 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (4 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_4_4 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (4 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_5_0 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_5_1 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (5 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_5_2 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (5 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_5_3 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (5 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_6_0 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (6 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_6_1 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (6 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_6_2 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (6 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_7_0 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (7 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_7_1 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (7 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_3_8_0 :
    twelveDefectList (1 : ℕ) (3 : ℕ) (8 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_0_0 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_0_1 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_0_2 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_0_3 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_0_4 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_0_5 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_0_6 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (0 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_0_7 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (0 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_1_0 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_1_1 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_1_2 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_1_3 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_1_4 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_1_5 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (1 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_1_6 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (1 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_2_0 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

end DepolarizingThreshold

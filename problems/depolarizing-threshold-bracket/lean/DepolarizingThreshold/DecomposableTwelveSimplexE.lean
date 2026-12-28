import DepolarizingThreshold.DecomposableTwelveDefect

/-! The twelve-site defect vanishes at the points `(a, b, c, d, 1)` of the simplex of sum at most
`12` named by the lemmas of this module (`twelvePoint_a_b_c_d`), from `(0, 3, 2, 6)` to
`(0, 4, 4, 4)` in lexicographic order: one kernel evaluation per point on the fixed tables.
Tactic marks: `decide +kernel` on fixed tables, one point per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem twelvePoint_0_3_2_6 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (2 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_2_7 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (2 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_3_0 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_3_1 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_3_2 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_3_3 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (3 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_3_4 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (3 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_3_5 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (3 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_3_6 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (3 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_4_0 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_4_1 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_4_2 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (4 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_4_3 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (4 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_4_4 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (4 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_4_5 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (4 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_5_0 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_5_1 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (5 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_5_2 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (5 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_5_3 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (5 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_5_4 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (5 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_6_0 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (6 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_6_1 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (6 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_6_2 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (6 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_6_3 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (6 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_7_0 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (7 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_7_1 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (7 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_7_2 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (7 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_8_0 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (8 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_8_1 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (8 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_3_9_0 :
    twelveDefectList (0 : ℕ) (3 : ℕ) (9 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_0_0 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_0_1 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_0_2 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_0_3 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_0_4 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_0_5 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_0_6 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (0 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_0_7 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (0 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_0_8 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (0 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_1_0 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_1_1 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_1_2 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_1_3 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_1_4 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_1_5 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (1 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_1_6 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (1 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_1_7 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (1 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_2_0 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_2_1 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_2_2 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_2_3 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_2_4 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (2 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_2_5 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (2 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_2_6 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (2 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_3_0 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_3_1 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_3_2 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_3_3 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (3 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_3_4 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (3 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_3_5 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (3 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_4_0 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_4_1 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_4_2 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (4 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_4_3 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (4 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_4_4_4 :
    twelveDefectList (0 : ℕ) (4 : ℕ) (4 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

end DepolarizingThreshold

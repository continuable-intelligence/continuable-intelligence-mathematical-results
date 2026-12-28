import DepolarizingThreshold.DecomposableTwelveDefect

/-! The twelve-site defect vanishes at the points `(a, b, c, d, 1)` of the simplex of sum at most
`12` named by the lemmas of this module (`twelvePoint_a_b_c_d`), from `(0, 6, 3, 1)` to
`(0, 12, 0, 0)` in lexicographic order: one kernel evaluation per point on the fixed tables.
Tactic marks: `decide +kernel` on fixed tables, one point per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem twelvePoint_0_6_3_1 :
    twelveDefectList (0 : ℕ) (6 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_6_3_2 :
    twelveDefectList (0 : ℕ) (6 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_6_3_3 :
    twelveDefectList (0 : ℕ) (6 : ℕ) (3 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_6_4_0 :
    twelveDefectList (0 : ℕ) (6 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_6_4_1 :
    twelveDefectList (0 : ℕ) (6 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_6_4_2 :
    twelveDefectList (0 : ℕ) (6 : ℕ) (4 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_6_5_0 :
    twelveDefectList (0 : ℕ) (6 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_6_5_1 :
    twelveDefectList (0 : ℕ) (6 : ℕ) (5 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_6_6_0 :
    twelveDefectList (0 : ℕ) (6 : ℕ) (6 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_7_0_0 :
    twelveDefectList (0 : ℕ) (7 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_7_0_1 :
    twelveDefectList (0 : ℕ) (7 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_7_0_2 :
    twelveDefectList (0 : ℕ) (7 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_7_0_3 :
    twelveDefectList (0 : ℕ) (7 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_7_0_4 :
    twelveDefectList (0 : ℕ) (7 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_7_0_5 :
    twelveDefectList (0 : ℕ) (7 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_7_1_0 :
    twelveDefectList (0 : ℕ) (7 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_7_1_1 :
    twelveDefectList (0 : ℕ) (7 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_7_1_2 :
    twelveDefectList (0 : ℕ) (7 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_7_1_3 :
    twelveDefectList (0 : ℕ) (7 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_7_1_4 :
    twelveDefectList (0 : ℕ) (7 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_7_2_0 :
    twelveDefectList (0 : ℕ) (7 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_7_2_1 :
    twelveDefectList (0 : ℕ) (7 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_7_2_2 :
    twelveDefectList (0 : ℕ) (7 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_7_2_3 :
    twelveDefectList (0 : ℕ) (7 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_7_3_0 :
    twelveDefectList (0 : ℕ) (7 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_7_3_1 :
    twelveDefectList (0 : ℕ) (7 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_7_3_2 :
    twelveDefectList (0 : ℕ) (7 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_7_4_0 :
    twelveDefectList (0 : ℕ) (7 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_7_4_1 :
    twelveDefectList (0 : ℕ) (7 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_7_5_0 :
    twelveDefectList (0 : ℕ) (7 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_8_0_0 :
    twelveDefectList (0 : ℕ) (8 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_8_0_1 :
    twelveDefectList (0 : ℕ) (8 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_8_0_2 :
    twelveDefectList (0 : ℕ) (8 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_8_0_3 :
    twelveDefectList (0 : ℕ) (8 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_8_0_4 :
    twelveDefectList (0 : ℕ) (8 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_8_1_0 :
    twelveDefectList (0 : ℕ) (8 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_8_1_1 :
    twelveDefectList (0 : ℕ) (8 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_8_1_2 :
    twelveDefectList (0 : ℕ) (8 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_8_1_3 :
    twelveDefectList (0 : ℕ) (8 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_8_2_0 :
    twelveDefectList (0 : ℕ) (8 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_8_2_1 :
    twelveDefectList (0 : ℕ) (8 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_8_2_2 :
    twelveDefectList (0 : ℕ) (8 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_8_3_0 :
    twelveDefectList (0 : ℕ) (8 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_8_3_1 :
    twelveDefectList (0 : ℕ) (8 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_8_4_0 :
    twelveDefectList (0 : ℕ) (8 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_9_0_0 :
    twelveDefectList (0 : ℕ) (9 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_9_0_1 :
    twelveDefectList (0 : ℕ) (9 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_9_0_2 :
    twelveDefectList (0 : ℕ) (9 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_9_0_3 :
    twelveDefectList (0 : ℕ) (9 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_9_1_0 :
    twelveDefectList (0 : ℕ) (9 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_9_1_1 :
    twelveDefectList (0 : ℕ) (9 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_9_1_2 :
    twelveDefectList (0 : ℕ) (9 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_9_2_0 :
    twelveDefectList (0 : ℕ) (9 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_9_2_1 :
    twelveDefectList (0 : ℕ) (9 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_9_3_0 :
    twelveDefectList (0 : ℕ) (9 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_10_0_0 :
    twelveDefectList (0 : ℕ) (10 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_10_0_1 :
    twelveDefectList (0 : ℕ) (10 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_10_0_2 :
    twelveDefectList (0 : ℕ) (10 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_10_1_0 :
    twelveDefectList (0 : ℕ) (10 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_10_1_1 :
    twelveDefectList (0 : ℕ) (10 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_10_2_0 :
    twelveDefectList (0 : ℕ) (10 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_11_0_0 :
    twelveDefectList (0 : ℕ) (11 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_11_0_1 :
    twelveDefectList (0 : ℕ) (11 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_11_1_0 :
    twelveDefectList (0 : ℕ) (11 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_12_0_0 :
    twelveDefectList (0 : ℕ) (12 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

end DepolarizingThreshold

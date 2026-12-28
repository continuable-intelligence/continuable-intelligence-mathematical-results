import DepolarizingThreshold.DecomposableElevenDefect
import Mathlib.Tactic.IntervalCases

/-! The eleven-site defect vanishes on the slices `(a, b)` of the simplex of sum at most `11`
named by the lemmas of this module: one kernel evaluation per point on the fixed tables
(`elevenPoint_a_b_c_d`), assembled per slice (`elevenSlice_a_b`). Tactic marks: `decide +kernel`
on fixed tables, one point per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem elevenPoint_0_0_0_0 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_0_1 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_0_2 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_0_3 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_0_4 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_0_5 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_0_6 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_0_7 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_0_8 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_0_9 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (9 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_0_10 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (10 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_0_11 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (11 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_1_0 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_1_1 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_1_2 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_1_3 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_1_4 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_1_5 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (1 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_1_6 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (1 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_1_7 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (1 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_1_8 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (1 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_1_9 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (1 : ℕ) (9 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_1_10 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (1 : ℕ) (10 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_2_0 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_2_1 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_2_2 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_2_3 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_2_4 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (2 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_2_5 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (2 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_2_6 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (2 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_2_7 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (2 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_2_8 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (2 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_2_9 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (2 : ℕ) (9 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_3_0 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_3_1 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_3_2 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_3_3 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (3 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_3_4 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (3 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_3_5 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (3 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_3_6 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (3 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_3_7 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (3 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_3_8 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (3 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_4_0 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_4_1 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_4_2 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (4 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_4_3 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (4 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_4_4 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (4 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_4_5 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (4 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_4_6 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (4 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_4_7 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (4 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_5_0 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_5_1 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (5 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_5_2 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (5 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_5_3 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (5 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_5_4 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (5 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_5_5 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (5 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_5_6 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (5 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_6_0 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (6 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_6_1 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (6 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_6_2 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (6 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_6_3 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (6 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_6_4 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (6 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_6_5 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (6 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_7_0 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (7 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_7_1 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (7 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_7_2 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (7 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_7_3 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (7 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_7_4 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (7 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_8_0 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (8 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_8_1 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (8 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_8_2 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (8 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_8_3 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (8 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_9_0 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (9 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_9_1 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (9 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_9_2 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (9 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_10_0 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (10 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_10_1 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (10 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_0_0_11_0 :
    elevenDefectList (0 : ℕ) (0 : ℕ) (11 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenSlice_0_0 :
    ∀ c d : ℕ, c + d ≤ 11 → elevenDefectList (0 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 11 := by omega
  interval_cases c
  · have hd : d ≤ 11 := by omega
    interval_cases d
    · exact elevenPoint_0_0_0_0
    · exact elevenPoint_0_0_0_1
    · exact elevenPoint_0_0_0_2
    · exact elevenPoint_0_0_0_3
    · exact elevenPoint_0_0_0_4
    · exact elevenPoint_0_0_0_5
    · exact elevenPoint_0_0_0_6
    · exact elevenPoint_0_0_0_7
    · exact elevenPoint_0_0_0_8
    · exact elevenPoint_0_0_0_9
    · exact elevenPoint_0_0_0_10
    · exact elevenPoint_0_0_0_11
  · have hd : d ≤ 10 := by omega
    interval_cases d
    · exact elevenPoint_0_0_1_0
    · exact elevenPoint_0_0_1_1
    · exact elevenPoint_0_0_1_2
    · exact elevenPoint_0_0_1_3
    · exact elevenPoint_0_0_1_4
    · exact elevenPoint_0_0_1_5
    · exact elevenPoint_0_0_1_6
    · exact elevenPoint_0_0_1_7
    · exact elevenPoint_0_0_1_8
    · exact elevenPoint_0_0_1_9
    · exact elevenPoint_0_0_1_10
  · have hd : d ≤ 9 := by omega
    interval_cases d
    · exact elevenPoint_0_0_2_0
    · exact elevenPoint_0_0_2_1
    · exact elevenPoint_0_0_2_2
    · exact elevenPoint_0_0_2_3
    · exact elevenPoint_0_0_2_4
    · exact elevenPoint_0_0_2_5
    · exact elevenPoint_0_0_2_6
    · exact elevenPoint_0_0_2_7
    · exact elevenPoint_0_0_2_8
    · exact elevenPoint_0_0_2_9
  · have hd : d ≤ 8 := by omega
    interval_cases d
    · exact elevenPoint_0_0_3_0
    · exact elevenPoint_0_0_3_1
    · exact elevenPoint_0_0_3_2
    · exact elevenPoint_0_0_3_3
    · exact elevenPoint_0_0_3_4
    · exact elevenPoint_0_0_3_5
    · exact elevenPoint_0_0_3_6
    · exact elevenPoint_0_0_3_7
    · exact elevenPoint_0_0_3_8
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact elevenPoint_0_0_4_0
    · exact elevenPoint_0_0_4_1
    · exact elevenPoint_0_0_4_2
    · exact elevenPoint_0_0_4_3
    · exact elevenPoint_0_0_4_4
    · exact elevenPoint_0_0_4_5
    · exact elevenPoint_0_0_4_6
    · exact elevenPoint_0_0_4_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact elevenPoint_0_0_5_0
    · exact elevenPoint_0_0_5_1
    · exact elevenPoint_0_0_5_2
    · exact elevenPoint_0_0_5_3
    · exact elevenPoint_0_0_5_4
    · exact elevenPoint_0_0_5_5
    · exact elevenPoint_0_0_5_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact elevenPoint_0_0_6_0
    · exact elevenPoint_0_0_6_1
    · exact elevenPoint_0_0_6_2
    · exact elevenPoint_0_0_6_3
    · exact elevenPoint_0_0_6_4
    · exact elevenPoint_0_0_6_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact elevenPoint_0_0_7_0
    · exact elevenPoint_0_0_7_1
    · exact elevenPoint_0_0_7_2
    · exact elevenPoint_0_0_7_3
    · exact elevenPoint_0_0_7_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact elevenPoint_0_0_8_0
    · exact elevenPoint_0_0_8_1
    · exact elevenPoint_0_0_8_2
    · exact elevenPoint_0_0_8_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact elevenPoint_0_0_9_0
    · exact elevenPoint_0_0_9_1
    · exact elevenPoint_0_0_9_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact elevenPoint_0_0_10_0
    · exact elevenPoint_0_0_10_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact elevenPoint_0_0_11_0

end DepolarizingThreshold

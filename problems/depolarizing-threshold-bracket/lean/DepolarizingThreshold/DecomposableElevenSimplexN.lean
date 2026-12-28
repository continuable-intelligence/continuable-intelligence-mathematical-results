import DepolarizingThreshold.DecomposableElevenDefect
import Mathlib.Tactic.IntervalCases

/-! The eleven-site defect vanishes on the slices `(a, b)` of the simplex of sum at most `11`
named by the lemmas of this module: one kernel evaluation per point on the fixed tables
(`elevenPoint_a_b_c_d`), assembled per slice (`elevenSlice_a_b`). Tactic marks: `decide +kernel`
on fixed tables, one point per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem elevenPoint_4_4_0_0 :
    elevenDefectList (4 : ℕ) (4 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_4_4_0_1 :
    elevenDefectList (4 : ℕ) (4 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_4_4_0_2 :
    elevenDefectList (4 : ℕ) (4 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_4_4_0_3 :
    elevenDefectList (4 : ℕ) (4 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_4_4_1_0 :
    elevenDefectList (4 : ℕ) (4 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_4_4_1_1 :
    elevenDefectList (4 : ℕ) (4 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_4_4_1_2 :
    elevenDefectList (4 : ℕ) (4 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_4_4_2_0 :
    elevenDefectList (4 : ℕ) (4 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_4_4_2_1 :
    elevenDefectList (4 : ℕ) (4 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_4_4_3_0 :
    elevenDefectList (4 : ℕ) (4 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenSlice_4_4 :
    ∀ c d : ℕ, c + d ≤ 3 → elevenDefectList (4 : ℕ) (4 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 3 := by omega
  interval_cases c
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact elevenPoint_4_4_0_0
    · exact elevenPoint_4_4_0_1
    · exact elevenPoint_4_4_0_2
    · exact elevenPoint_4_4_0_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact elevenPoint_4_4_1_0
    · exact elevenPoint_4_4_1_1
    · exact elevenPoint_4_4_1_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact elevenPoint_4_4_2_0
    · exact elevenPoint_4_4_2_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact elevenPoint_4_4_3_0

theorem elevenPoint_4_5_0_0 :
    elevenDefectList (4 : ℕ) (5 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_4_5_0_1 :
    elevenDefectList (4 : ℕ) (5 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_4_5_0_2 :
    elevenDefectList (4 : ℕ) (5 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_4_5_1_0 :
    elevenDefectList (4 : ℕ) (5 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_4_5_1_1 :
    elevenDefectList (4 : ℕ) (5 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_4_5_2_0 :
    elevenDefectList (4 : ℕ) (5 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenSlice_4_5 :
    ∀ c d : ℕ, c + d ≤ 2 → elevenDefectList (4 : ℕ) (5 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 2 := by omega
  interval_cases c
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact elevenPoint_4_5_0_0
    · exact elevenPoint_4_5_0_1
    · exact elevenPoint_4_5_0_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact elevenPoint_4_5_1_0
    · exact elevenPoint_4_5_1_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact elevenPoint_4_5_2_0

theorem elevenPoint_4_6_0_0 :
    elevenDefectList (4 : ℕ) (6 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_4_6_0_1 :
    elevenDefectList (4 : ℕ) (6 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_4_6_1_0 :
    elevenDefectList (4 : ℕ) (6 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenSlice_4_6 :
    ∀ c d : ℕ, c + d ≤ 1 → elevenDefectList (4 : ℕ) (6 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 1 := by omega
  interval_cases c
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact elevenPoint_4_6_0_0
    · exact elevenPoint_4_6_0_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact elevenPoint_4_6_1_0

theorem elevenPoint_4_7_0_0 :
    elevenDefectList (4 : ℕ) (7 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenSlice_4_7 :
    ∀ c d : ℕ, c + d ≤ 0 → elevenDefectList (4 : ℕ) (7 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact elevenPoint_4_7_0_0

theorem elevenPoint_5_0_0_0 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_0_1 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_0_2 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_0_3 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_0_4 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_0_5 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_0_6 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (0 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_1_0 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_1_1 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_1_2 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_1_3 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_1_4 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_1_5 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (1 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_2_0 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_2_1 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_2_2 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_2_3 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_2_4 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (2 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_3_0 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_3_1 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_3_2 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_3_3 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (3 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_4_0 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_4_1 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_4_2 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (4 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_5_0 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_5_1 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (5 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_0_6_0 :
    elevenDefectList (5 : ℕ) (0 : ℕ) (6 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenSlice_5_0 :
    ∀ c d : ℕ, c + d ≤ 6 → elevenDefectList (5 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 6 := by omega
  interval_cases c
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact elevenPoint_5_0_0_0
    · exact elevenPoint_5_0_0_1
    · exact elevenPoint_5_0_0_2
    · exact elevenPoint_5_0_0_3
    · exact elevenPoint_5_0_0_4
    · exact elevenPoint_5_0_0_5
    · exact elevenPoint_5_0_0_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact elevenPoint_5_0_1_0
    · exact elevenPoint_5_0_1_1
    · exact elevenPoint_5_0_1_2
    · exact elevenPoint_5_0_1_3
    · exact elevenPoint_5_0_1_4
    · exact elevenPoint_5_0_1_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact elevenPoint_5_0_2_0
    · exact elevenPoint_5_0_2_1
    · exact elevenPoint_5_0_2_2
    · exact elevenPoint_5_0_2_3
    · exact elevenPoint_5_0_2_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact elevenPoint_5_0_3_0
    · exact elevenPoint_5_0_3_1
    · exact elevenPoint_5_0_3_2
    · exact elevenPoint_5_0_3_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact elevenPoint_5_0_4_0
    · exact elevenPoint_5_0_4_1
    · exact elevenPoint_5_0_4_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact elevenPoint_5_0_5_0
    · exact elevenPoint_5_0_5_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact elevenPoint_5_0_6_0

theorem elevenPoint_5_1_0_0 :
    elevenDefectList (5 : ℕ) (1 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_1_0_1 :
    elevenDefectList (5 : ℕ) (1 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_1_0_2 :
    elevenDefectList (5 : ℕ) (1 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_1_0_3 :
    elevenDefectList (5 : ℕ) (1 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_1_0_4 :
    elevenDefectList (5 : ℕ) (1 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_1_0_5 :
    elevenDefectList (5 : ℕ) (1 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_1_1_0 :
    elevenDefectList (5 : ℕ) (1 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_1_1_1 :
    elevenDefectList (5 : ℕ) (1 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_1_1_2 :
    elevenDefectList (5 : ℕ) (1 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_1_1_3 :
    elevenDefectList (5 : ℕ) (1 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_1_1_4 :
    elevenDefectList (5 : ℕ) (1 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_1_2_0 :
    elevenDefectList (5 : ℕ) (1 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_1_2_1 :
    elevenDefectList (5 : ℕ) (1 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_1_2_2 :
    elevenDefectList (5 : ℕ) (1 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_1_2_3 :
    elevenDefectList (5 : ℕ) (1 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_1_3_0 :
    elevenDefectList (5 : ℕ) (1 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_1_3_1 :
    elevenDefectList (5 : ℕ) (1 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_1_3_2 :
    elevenDefectList (5 : ℕ) (1 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_1_4_0 :
    elevenDefectList (5 : ℕ) (1 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_1_4_1 :
    elevenDefectList (5 : ℕ) (1 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_1_5_0 :
    elevenDefectList (5 : ℕ) (1 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenSlice_5_1 :
    ∀ c d : ℕ, c + d ≤ 5 → elevenDefectList (5 : ℕ) (1 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 5 := by omega
  interval_cases c
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact elevenPoint_5_1_0_0
    · exact elevenPoint_5_1_0_1
    · exact elevenPoint_5_1_0_2
    · exact elevenPoint_5_1_0_3
    · exact elevenPoint_5_1_0_4
    · exact elevenPoint_5_1_0_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact elevenPoint_5_1_1_0
    · exact elevenPoint_5_1_1_1
    · exact elevenPoint_5_1_1_2
    · exact elevenPoint_5_1_1_3
    · exact elevenPoint_5_1_1_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact elevenPoint_5_1_2_0
    · exact elevenPoint_5_1_2_1
    · exact elevenPoint_5_1_2_2
    · exact elevenPoint_5_1_2_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact elevenPoint_5_1_3_0
    · exact elevenPoint_5_1_3_1
    · exact elevenPoint_5_1_3_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact elevenPoint_5_1_4_0
    · exact elevenPoint_5_1_4_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact elevenPoint_5_1_5_0

theorem elevenPoint_5_2_0_0 :
    elevenDefectList (5 : ℕ) (2 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_2_0_1 :
    elevenDefectList (5 : ℕ) (2 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_2_0_2 :
    elevenDefectList (5 : ℕ) (2 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_2_0_3 :
    elevenDefectList (5 : ℕ) (2 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_2_0_4 :
    elevenDefectList (5 : ℕ) (2 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_2_1_0 :
    elevenDefectList (5 : ℕ) (2 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_2_1_1 :
    elevenDefectList (5 : ℕ) (2 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_2_1_2 :
    elevenDefectList (5 : ℕ) (2 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_2_1_3 :
    elevenDefectList (5 : ℕ) (2 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_2_2_0 :
    elevenDefectList (5 : ℕ) (2 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_2_2_1 :
    elevenDefectList (5 : ℕ) (2 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_2_2_2 :
    elevenDefectList (5 : ℕ) (2 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_2_3_0 :
    elevenDefectList (5 : ℕ) (2 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_2_3_1 :
    elevenDefectList (5 : ℕ) (2 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_2_4_0 :
    elevenDefectList (5 : ℕ) (2 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenSlice_5_2 :
    ∀ c d : ℕ, c + d ≤ 4 → elevenDefectList (5 : ℕ) (2 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 4 := by omega
  interval_cases c
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact elevenPoint_5_2_0_0
    · exact elevenPoint_5_2_0_1
    · exact elevenPoint_5_2_0_2
    · exact elevenPoint_5_2_0_3
    · exact elevenPoint_5_2_0_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact elevenPoint_5_2_1_0
    · exact elevenPoint_5_2_1_1
    · exact elevenPoint_5_2_1_2
    · exact elevenPoint_5_2_1_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact elevenPoint_5_2_2_0
    · exact elevenPoint_5_2_2_1
    · exact elevenPoint_5_2_2_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact elevenPoint_5_2_3_0
    · exact elevenPoint_5_2_3_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact elevenPoint_5_2_4_0

theorem elevenPoint_5_3_0_0 :
    elevenDefectList (5 : ℕ) (3 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_3_0_1 :
    elevenDefectList (5 : ℕ) (3 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_3_0_2 :
    elevenDefectList (5 : ℕ) (3 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_3_0_3 :
    elevenDefectList (5 : ℕ) (3 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_3_1_0 :
    elevenDefectList (5 : ℕ) (3 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_3_1_1 :
    elevenDefectList (5 : ℕ) (3 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_3_1_2 :
    elevenDefectList (5 : ℕ) (3 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_3_2_0 :
    elevenDefectList (5 : ℕ) (3 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_3_2_1 :
    elevenDefectList (5 : ℕ) (3 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_3_3_0 :
    elevenDefectList (5 : ℕ) (3 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenSlice_5_3 :
    ∀ c d : ℕ, c + d ≤ 3 → elevenDefectList (5 : ℕ) (3 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 3 := by omega
  interval_cases c
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact elevenPoint_5_3_0_0
    · exact elevenPoint_5_3_0_1
    · exact elevenPoint_5_3_0_2
    · exact elevenPoint_5_3_0_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact elevenPoint_5_3_1_0
    · exact elevenPoint_5_3_1_1
    · exact elevenPoint_5_3_1_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact elevenPoint_5_3_2_0
    · exact elevenPoint_5_3_2_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact elevenPoint_5_3_3_0

theorem elevenPoint_5_4_0_0 :
    elevenDefectList (5 : ℕ) (4 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_4_0_1 :
    elevenDefectList (5 : ℕ) (4 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_4_0_2 :
    elevenDefectList (5 : ℕ) (4 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_4_1_0 :
    elevenDefectList (5 : ℕ) (4 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_4_1_1 :
    elevenDefectList (5 : ℕ) (4 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_5_4_2_0 :
    elevenDefectList (5 : ℕ) (4 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenSlice_5_4 :
    ∀ c d : ℕ, c + d ≤ 2 → elevenDefectList (5 : ℕ) (4 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 2 := by omega
  interval_cases c
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact elevenPoint_5_4_0_0
    · exact elevenPoint_5_4_0_1
    · exact elevenPoint_5_4_0_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact elevenPoint_5_4_1_0
    · exact elevenPoint_5_4_1_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact elevenPoint_5_4_2_0

end DepolarizingThreshold

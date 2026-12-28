import DepolarizingThreshold.DecomposableElevenDefect
import Mathlib.Tactic.IntervalCases

/-! The eleven-site defect vanishes on the slices `(a, b)` of the simplex of sum at most `11`
named by the lemmas of this module: one kernel evaluation per point on the fixed tables
(`elevenPoint_a_b_c_d`), assembled per slice (`elevenSlice_a_b`). Tactic marks: `decide +kernel`
on fixed tables, one point per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem elevenPoint_8_0_0_0 :
    elevenDefectList (8 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_8_0_0_1 :
    elevenDefectList (8 : ℕ) (0 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_8_0_0_2 :
    elevenDefectList (8 : ℕ) (0 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_8_0_0_3 :
    elevenDefectList (8 : ℕ) (0 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_8_0_1_0 :
    elevenDefectList (8 : ℕ) (0 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_8_0_1_1 :
    elevenDefectList (8 : ℕ) (0 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_8_0_1_2 :
    elevenDefectList (8 : ℕ) (0 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_8_0_2_0 :
    elevenDefectList (8 : ℕ) (0 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_8_0_2_1 :
    elevenDefectList (8 : ℕ) (0 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_8_0_3_0 :
    elevenDefectList (8 : ℕ) (0 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenSlice_8_0 :
    ∀ c d : ℕ, c + d ≤ 3 → elevenDefectList (8 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 3 := by omega
  interval_cases c
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact elevenPoint_8_0_0_0
    · exact elevenPoint_8_0_0_1
    · exact elevenPoint_8_0_0_2
    · exact elevenPoint_8_0_0_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact elevenPoint_8_0_1_0
    · exact elevenPoint_8_0_1_1
    · exact elevenPoint_8_0_1_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact elevenPoint_8_0_2_0
    · exact elevenPoint_8_0_2_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact elevenPoint_8_0_3_0

theorem elevenPoint_8_1_0_0 :
    elevenDefectList (8 : ℕ) (1 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_8_1_0_1 :
    elevenDefectList (8 : ℕ) (1 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_8_1_0_2 :
    elevenDefectList (8 : ℕ) (1 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_8_1_1_0 :
    elevenDefectList (8 : ℕ) (1 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_8_1_1_1 :
    elevenDefectList (8 : ℕ) (1 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_8_1_2_0 :
    elevenDefectList (8 : ℕ) (1 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenSlice_8_1 :
    ∀ c d : ℕ, c + d ≤ 2 → elevenDefectList (8 : ℕ) (1 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 2 := by omega
  interval_cases c
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact elevenPoint_8_1_0_0
    · exact elevenPoint_8_1_0_1
    · exact elevenPoint_8_1_0_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact elevenPoint_8_1_1_0
    · exact elevenPoint_8_1_1_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact elevenPoint_8_1_2_0

theorem elevenPoint_8_2_0_0 :
    elevenDefectList (8 : ℕ) (2 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_8_2_0_1 :
    elevenDefectList (8 : ℕ) (2 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_8_2_1_0 :
    elevenDefectList (8 : ℕ) (2 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenSlice_8_2 :
    ∀ c d : ℕ, c + d ≤ 1 → elevenDefectList (8 : ℕ) (2 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 1 := by omega
  interval_cases c
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact elevenPoint_8_2_0_0
    · exact elevenPoint_8_2_0_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact elevenPoint_8_2_1_0

theorem elevenPoint_8_3_0_0 :
    elevenDefectList (8 : ℕ) (3 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenSlice_8_3 :
    ∀ c d : ℕ, c + d ≤ 0 → elevenDefectList (8 : ℕ) (3 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact elevenPoint_8_3_0_0

theorem elevenPoint_9_0_0_0 :
    elevenDefectList (9 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_9_0_0_1 :
    elevenDefectList (9 : ℕ) (0 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_9_0_0_2 :
    elevenDefectList (9 : ℕ) (0 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_9_0_1_0 :
    elevenDefectList (9 : ℕ) (0 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_9_0_1_1 :
    elevenDefectList (9 : ℕ) (0 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_9_0_2_0 :
    elevenDefectList (9 : ℕ) (0 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenSlice_9_0 :
    ∀ c d : ℕ, c + d ≤ 2 → elevenDefectList (9 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 2 := by omega
  interval_cases c
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact elevenPoint_9_0_0_0
    · exact elevenPoint_9_0_0_1
    · exact elevenPoint_9_0_0_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact elevenPoint_9_0_1_0
    · exact elevenPoint_9_0_1_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact elevenPoint_9_0_2_0

theorem elevenPoint_9_1_0_0 :
    elevenDefectList (9 : ℕ) (1 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_9_1_0_1 :
    elevenDefectList (9 : ℕ) (1 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_9_1_1_0 :
    elevenDefectList (9 : ℕ) (1 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenSlice_9_1 :
    ∀ c d : ℕ, c + d ≤ 1 → elevenDefectList (9 : ℕ) (1 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 1 := by omega
  interval_cases c
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact elevenPoint_9_1_0_0
    · exact elevenPoint_9_1_0_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact elevenPoint_9_1_1_0

theorem elevenPoint_9_2_0_0 :
    elevenDefectList (9 : ℕ) (2 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenSlice_9_2 :
    ∀ c d : ℕ, c + d ≤ 0 → elevenDefectList (9 : ℕ) (2 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact elevenPoint_9_2_0_0

theorem elevenPoint_10_0_0_0 :
    elevenDefectList (10 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_10_0_0_1 :
    elevenDefectList (10 : ℕ) (0 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_10_0_1_0 :
    elevenDefectList (10 : ℕ) (0 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenSlice_10_0 :
    ∀ c d : ℕ, c + d ≤ 1 → elevenDefectList (10 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 1 := by omega
  interval_cases c
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact elevenPoint_10_0_0_0
    · exact elevenPoint_10_0_0_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact elevenPoint_10_0_1_0

theorem elevenPoint_10_1_0_0 :
    elevenDefectList (10 : ℕ) (1 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenSlice_10_1 :
    ∀ c d : ℕ, c + d ≤ 0 → elevenDefectList (10 : ℕ) (1 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact elevenPoint_10_1_0_0

theorem elevenPoint_11_0_0_0 :
    elevenDefectList (11 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenSlice_11_0 :
    ∀ c d : ℕ, c + d ≤ 0 → elevenDefectList (11 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact elevenPoint_11_0_0_0

end DepolarizingThreshold

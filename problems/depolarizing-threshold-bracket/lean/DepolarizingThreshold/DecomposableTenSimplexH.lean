import DepolarizingThreshold.DecomposableTenDefect
import Mathlib.Tactic.IntervalCases

/-! The ten-site defect vanishes on the slices `(a, b)` of the simplex of sum at most `10` named
by the lemmas of this module: one kernel evaluation per point on the fixed tables
(`tenPoint_a_b_c_d`), assembled per slice (`tenSlice_a_b`). Tactic marks: `decide +kernel` on
fixed tables, one point per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem tenPoint_6_0_0_0 :
    tenDefectList (6 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_0_0_1 :
    tenDefectList (6 : ℕ) (0 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_0_0_2 :
    tenDefectList (6 : ℕ) (0 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_0_0_3 :
    tenDefectList (6 : ℕ) (0 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_0_0_4 :
    tenDefectList (6 : ℕ) (0 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_0_1_0 :
    tenDefectList (6 : ℕ) (0 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_0_1_1 :
    tenDefectList (6 : ℕ) (0 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_0_1_2 :
    tenDefectList (6 : ℕ) (0 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_0_1_3 :
    tenDefectList (6 : ℕ) (0 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_0_2_0 :
    tenDefectList (6 : ℕ) (0 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_0_2_1 :
    tenDefectList (6 : ℕ) (0 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_0_2_2 :
    tenDefectList (6 : ℕ) (0 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_0_3_0 :
    tenDefectList (6 : ℕ) (0 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_0_3_1 :
    tenDefectList (6 : ℕ) (0 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_0_4_0 :
    tenDefectList (6 : ℕ) (0 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_6_0 :
    ∀ c d : ℕ, c + d ≤ 4 → tenDefectList (6 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 4 := by omega
  interval_cases c
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact tenPoint_6_0_0_0
    · exact tenPoint_6_0_0_1
    · exact tenPoint_6_0_0_2
    · exact tenPoint_6_0_0_3
    · exact tenPoint_6_0_0_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact tenPoint_6_0_1_0
    · exact tenPoint_6_0_1_1
    · exact tenPoint_6_0_1_2
    · exact tenPoint_6_0_1_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact tenPoint_6_0_2_0
    · exact tenPoint_6_0_2_1
    · exact tenPoint_6_0_2_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_6_0_3_0
    · exact tenPoint_6_0_3_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_6_0_4_0

theorem tenPoint_6_1_0_0 :
    tenDefectList (6 : ℕ) (1 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_1_0_1 :
    tenDefectList (6 : ℕ) (1 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_1_0_2 :
    tenDefectList (6 : ℕ) (1 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_1_0_3 :
    tenDefectList (6 : ℕ) (1 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_1_1_0 :
    tenDefectList (6 : ℕ) (1 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_1_1_1 :
    tenDefectList (6 : ℕ) (1 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_1_1_2 :
    tenDefectList (6 : ℕ) (1 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_1_2_0 :
    tenDefectList (6 : ℕ) (1 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_1_2_1 :
    tenDefectList (6 : ℕ) (1 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_1_3_0 :
    tenDefectList (6 : ℕ) (1 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_6_1 :
    ∀ c d : ℕ, c + d ≤ 3 → tenDefectList (6 : ℕ) (1 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 3 := by omega
  interval_cases c
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact tenPoint_6_1_0_0
    · exact tenPoint_6_1_0_1
    · exact tenPoint_6_1_0_2
    · exact tenPoint_6_1_0_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact tenPoint_6_1_1_0
    · exact tenPoint_6_1_1_1
    · exact tenPoint_6_1_1_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_6_1_2_0
    · exact tenPoint_6_1_2_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_6_1_3_0

theorem tenPoint_6_2_0_0 :
    tenDefectList (6 : ℕ) (2 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_2_0_1 :
    tenDefectList (6 : ℕ) (2 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_2_0_2 :
    tenDefectList (6 : ℕ) (2 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_2_1_0 :
    tenDefectList (6 : ℕ) (2 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_2_1_1 :
    tenDefectList (6 : ℕ) (2 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_2_2_0 :
    tenDefectList (6 : ℕ) (2 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_6_2 :
    ∀ c d : ℕ, c + d ≤ 2 → tenDefectList (6 : ℕ) (2 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 2 := by omega
  interval_cases c
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact tenPoint_6_2_0_0
    · exact tenPoint_6_2_0_1
    · exact tenPoint_6_2_0_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_6_2_1_0
    · exact tenPoint_6_2_1_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_6_2_2_0

theorem tenPoint_6_3_0_0 :
    tenDefectList (6 : ℕ) (3 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_3_0_1 :
    tenDefectList (6 : ℕ) (3 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_6_3_1_0 :
    tenDefectList (6 : ℕ) (3 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_6_3 :
    ∀ c d : ℕ, c + d ≤ 1 → tenDefectList (6 : ℕ) (3 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 1 := by omega
  interval_cases c
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_6_3_0_0
    · exact tenPoint_6_3_0_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_6_3_1_0

theorem tenPoint_6_4_0_0 :
    tenDefectList (6 : ℕ) (4 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_6_4 :
    ∀ c d : ℕ, c + d ≤ 0 → tenDefectList (6 : ℕ) (4 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_6_4_0_0

theorem tenPoint_7_0_0_0 :
    tenDefectList (7 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_7_0_0_1 :
    tenDefectList (7 : ℕ) (0 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_7_0_0_2 :
    tenDefectList (7 : ℕ) (0 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_7_0_0_3 :
    tenDefectList (7 : ℕ) (0 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_7_0_1_0 :
    tenDefectList (7 : ℕ) (0 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_7_0_1_1 :
    tenDefectList (7 : ℕ) (0 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_7_0_1_2 :
    tenDefectList (7 : ℕ) (0 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_7_0_2_0 :
    tenDefectList (7 : ℕ) (0 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_7_0_2_1 :
    tenDefectList (7 : ℕ) (0 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_7_0_3_0 :
    tenDefectList (7 : ℕ) (0 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_7_0 :
    ∀ c d : ℕ, c + d ≤ 3 → tenDefectList (7 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 3 := by omega
  interval_cases c
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact tenPoint_7_0_0_0
    · exact tenPoint_7_0_0_1
    · exact tenPoint_7_0_0_2
    · exact tenPoint_7_0_0_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact tenPoint_7_0_1_0
    · exact tenPoint_7_0_1_1
    · exact tenPoint_7_0_1_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_7_0_2_0
    · exact tenPoint_7_0_2_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_7_0_3_0

theorem tenPoint_7_1_0_0 :
    tenDefectList (7 : ℕ) (1 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_7_1_0_1 :
    tenDefectList (7 : ℕ) (1 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_7_1_0_2 :
    tenDefectList (7 : ℕ) (1 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_7_1_1_0 :
    tenDefectList (7 : ℕ) (1 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_7_1_1_1 :
    tenDefectList (7 : ℕ) (1 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_7_1_2_0 :
    tenDefectList (7 : ℕ) (1 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_7_1 :
    ∀ c d : ℕ, c + d ≤ 2 → tenDefectList (7 : ℕ) (1 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 2 := by omega
  interval_cases c
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact tenPoint_7_1_0_0
    · exact tenPoint_7_1_0_1
    · exact tenPoint_7_1_0_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_7_1_1_0
    · exact tenPoint_7_1_1_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_7_1_2_0

theorem tenPoint_7_2_0_0 :
    tenDefectList (7 : ℕ) (2 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_7_2_0_1 :
    tenDefectList (7 : ℕ) (2 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_7_2_1_0 :
    tenDefectList (7 : ℕ) (2 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_7_2 :
    ∀ c d : ℕ, c + d ≤ 1 → tenDefectList (7 : ℕ) (2 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 1 := by omega
  interval_cases c
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_7_2_0_0
    · exact tenPoint_7_2_0_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_7_2_1_0

theorem tenPoint_7_3_0_0 :
    tenDefectList (7 : ℕ) (3 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_7_3 :
    ∀ c d : ℕ, c + d ≤ 0 → tenDefectList (7 : ℕ) (3 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_7_3_0_0

theorem tenPoint_8_0_0_0 :
    tenDefectList (8 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_8_0_0_1 :
    tenDefectList (8 : ℕ) (0 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_8_0_0_2 :
    tenDefectList (8 : ℕ) (0 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_8_0_1_0 :
    tenDefectList (8 : ℕ) (0 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_8_0_1_1 :
    tenDefectList (8 : ℕ) (0 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_8_0_2_0 :
    tenDefectList (8 : ℕ) (0 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_8_0 :
    ∀ c d : ℕ, c + d ≤ 2 → tenDefectList (8 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 2 := by omega
  interval_cases c
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact tenPoint_8_0_0_0
    · exact tenPoint_8_0_0_1
    · exact tenPoint_8_0_0_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_8_0_1_0
    · exact tenPoint_8_0_1_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_8_0_2_0

theorem tenPoint_8_1_0_0 :
    tenDefectList (8 : ℕ) (1 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_8_1_0_1 :
    tenDefectList (8 : ℕ) (1 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_8_1_1_0 :
    tenDefectList (8 : ℕ) (1 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_8_1 :
    ∀ c d : ℕ, c + d ≤ 1 → tenDefectList (8 : ℕ) (1 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 1 := by omega
  interval_cases c
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_8_1_0_0
    · exact tenPoint_8_1_0_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_8_1_1_0

theorem tenPoint_8_2_0_0 :
    tenDefectList (8 : ℕ) (2 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_8_2 :
    ∀ c d : ℕ, c + d ≤ 0 → tenDefectList (8 : ℕ) (2 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_8_2_0_0

theorem tenPoint_9_0_0_0 :
    tenDefectList (9 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_9_0_0_1 :
    tenDefectList (9 : ℕ) (0 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_9_0_1_0 :
    tenDefectList (9 : ℕ) (0 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_9_0 :
    ∀ c d : ℕ, c + d ≤ 1 → tenDefectList (9 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 1 := by omega
  interval_cases c
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_9_0_0_0
    · exact tenPoint_9_0_0_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_9_0_1_0

theorem tenPoint_9_1_0_0 :
    tenDefectList (9 : ℕ) (1 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_9_1 :
    ∀ c d : ℕ, c + d ≤ 0 → tenDefectList (9 : ℕ) (1 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_9_1_0_0

theorem tenPoint_10_0_0_0 :
    tenDefectList (10 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_10_0 :
    ∀ c d : ℕ, c + d ≤ 0 → tenDefectList (10 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_10_0_0_0

end DepolarizingThreshold

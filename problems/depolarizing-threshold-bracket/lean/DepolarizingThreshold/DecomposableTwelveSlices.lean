import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import DepolarizingThreshold.DecomposableTwelveSimplexA
import DepolarizingThreshold.DecomposableTwelveSimplexB
import DepolarizingThreshold.DecomposableTwelveSimplexC
import DepolarizingThreshold.DecomposableTwelveSimplexD
import DepolarizingThreshold.DecomposableTwelveSimplexE
import DepolarizingThreshold.DecomposableTwelveSimplexF
import DepolarizingThreshold.DecomposableTwelveSimplexG
import DepolarizingThreshold.DecomposableTwelveSimplexH
import DepolarizingThreshold.DecomposableTwelveSimplexI
import DepolarizingThreshold.DecomposableTwelveSimplexJ
import DepolarizingThreshold.DecomposableTwelveSimplexK
import DepolarizingThreshold.DecomposableTwelveSimplexL
import DepolarizingThreshold.DecomposableTwelveSimplexM
import DepolarizingThreshold.DecomposableTwelveSimplexN
import DepolarizingThreshold.DecomposableTwelveSimplexO
import DepolarizingThreshold.DecomposableTwelveSimplexP
import DepolarizingThreshold.DecomposableTwelveSimplexQ
import DepolarizingThreshold.DecomposableTwelveSimplexR
import DepolarizingThreshold.DecomposableTwelveSimplexS
import DepolarizingThreshold.DecomposableTwelveSimplexT
import DepolarizingThreshold.DecomposableTwelveSimplexU
import DepolarizingThreshold.DecomposableTwelveSimplexV
import DepolarizingThreshold.DecomposableTwelveSimplexW
import DepolarizingThreshold.DecomposableTwelveSimplexX
import DepolarizingThreshold.DecomposableTwelveSimplexY
import DepolarizingThreshold.DecomposableTwelveSimplexZ
import DepolarizingThreshold.DecomposableTwelveSimplexAA
import DepolarizingThreshold.DecomposableTwelveSimplexAB

/-! The twelve-site defect vanishes at every point `(v, 1)` of the simplex of sum at most `12`:
the point lemmas `twelvePoint_a_b_c_d` assembled per slice `(a, b)` (`twelveSlice_a_b`), then
over the simplex (`twelveDefect_simplex`). -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem twelveSlice_0_0 :
    ∀ c d : ℕ, c + d ≤ 12 → twelveDefectList (0 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 12 := by omega
  interval_cases c
  · have hd : d ≤ 12 := by omega
    interval_cases d
    · exact twelvePoint_0_0_0_0
    · exact twelvePoint_0_0_0_1
    · exact twelvePoint_0_0_0_2
    · exact twelvePoint_0_0_0_3
    · exact twelvePoint_0_0_0_4
    · exact twelvePoint_0_0_0_5
    · exact twelvePoint_0_0_0_6
    · exact twelvePoint_0_0_0_7
    · exact twelvePoint_0_0_0_8
    · exact twelvePoint_0_0_0_9
    · exact twelvePoint_0_0_0_10
    · exact twelvePoint_0_0_0_11
    · exact twelvePoint_0_0_0_12
  · have hd : d ≤ 11 := by omega
    interval_cases d
    · exact twelvePoint_0_0_1_0
    · exact twelvePoint_0_0_1_1
    · exact twelvePoint_0_0_1_2
    · exact twelvePoint_0_0_1_3
    · exact twelvePoint_0_0_1_4
    · exact twelvePoint_0_0_1_5
    · exact twelvePoint_0_0_1_6
    · exact twelvePoint_0_0_1_7
    · exact twelvePoint_0_0_1_8
    · exact twelvePoint_0_0_1_9
    · exact twelvePoint_0_0_1_10
    · exact twelvePoint_0_0_1_11
  · have hd : d ≤ 10 := by omega
    interval_cases d
    · exact twelvePoint_0_0_2_0
    · exact twelvePoint_0_0_2_1
    · exact twelvePoint_0_0_2_2
    · exact twelvePoint_0_0_2_3
    · exact twelvePoint_0_0_2_4
    · exact twelvePoint_0_0_2_5
    · exact twelvePoint_0_0_2_6
    · exact twelvePoint_0_0_2_7
    · exact twelvePoint_0_0_2_8
    · exact twelvePoint_0_0_2_9
    · exact twelvePoint_0_0_2_10
  · have hd : d ≤ 9 := by omega
    interval_cases d
    · exact twelvePoint_0_0_3_0
    · exact twelvePoint_0_0_3_1
    · exact twelvePoint_0_0_3_2
    · exact twelvePoint_0_0_3_3
    · exact twelvePoint_0_0_3_4
    · exact twelvePoint_0_0_3_5
    · exact twelvePoint_0_0_3_6
    · exact twelvePoint_0_0_3_7
    · exact twelvePoint_0_0_3_8
    · exact twelvePoint_0_0_3_9
  · have hd : d ≤ 8 := by omega
    interval_cases d
    · exact twelvePoint_0_0_4_0
    · exact twelvePoint_0_0_4_1
    · exact twelvePoint_0_0_4_2
    · exact twelvePoint_0_0_4_3
    · exact twelvePoint_0_0_4_4
    · exact twelvePoint_0_0_4_5
    · exact twelvePoint_0_0_4_6
    · exact twelvePoint_0_0_4_7
    · exact twelvePoint_0_0_4_8
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact twelvePoint_0_0_5_0
    · exact twelvePoint_0_0_5_1
    · exact twelvePoint_0_0_5_2
    · exact twelvePoint_0_0_5_3
    · exact twelvePoint_0_0_5_4
    · exact twelvePoint_0_0_5_5
    · exact twelvePoint_0_0_5_6
    · exact twelvePoint_0_0_5_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_0_0_6_0
    · exact twelvePoint_0_0_6_1
    · exact twelvePoint_0_0_6_2
    · exact twelvePoint_0_0_6_3
    · exact twelvePoint_0_0_6_4
    · exact twelvePoint_0_0_6_5
    · exact twelvePoint_0_0_6_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_0_0_7_0
    · exact twelvePoint_0_0_7_1
    · exact twelvePoint_0_0_7_2
    · exact twelvePoint_0_0_7_3
    · exact twelvePoint_0_0_7_4
    · exact twelvePoint_0_0_7_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_0_0_8_0
    · exact twelvePoint_0_0_8_1
    · exact twelvePoint_0_0_8_2
    · exact twelvePoint_0_0_8_3
    · exact twelvePoint_0_0_8_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_0_0_9_0
    · exact twelvePoint_0_0_9_1
    · exact twelvePoint_0_0_9_2
    · exact twelvePoint_0_0_9_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_0_0_10_0
    · exact twelvePoint_0_0_10_1
    · exact twelvePoint_0_0_10_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_0_0_11_0
    · exact twelvePoint_0_0_11_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_0_0_12_0

theorem twelveSlice_0_1 :
    ∀ c d : ℕ, c + d ≤ 11 → twelveDefectList (0 : ℕ) (1 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 11 := by omega
  interval_cases c
  · have hd : d ≤ 11 := by omega
    interval_cases d
    · exact twelvePoint_0_1_0_0
    · exact twelvePoint_0_1_0_1
    · exact twelvePoint_0_1_0_2
    · exact twelvePoint_0_1_0_3
    · exact twelvePoint_0_1_0_4
    · exact twelvePoint_0_1_0_5
    · exact twelvePoint_0_1_0_6
    · exact twelvePoint_0_1_0_7
    · exact twelvePoint_0_1_0_8
    · exact twelvePoint_0_1_0_9
    · exact twelvePoint_0_1_0_10
    · exact twelvePoint_0_1_0_11
  · have hd : d ≤ 10 := by omega
    interval_cases d
    · exact twelvePoint_0_1_1_0
    · exact twelvePoint_0_1_1_1
    · exact twelvePoint_0_1_1_2
    · exact twelvePoint_0_1_1_3
    · exact twelvePoint_0_1_1_4
    · exact twelvePoint_0_1_1_5
    · exact twelvePoint_0_1_1_6
    · exact twelvePoint_0_1_1_7
    · exact twelvePoint_0_1_1_8
    · exact twelvePoint_0_1_1_9
    · exact twelvePoint_0_1_1_10
  · have hd : d ≤ 9 := by omega
    interval_cases d
    · exact twelvePoint_0_1_2_0
    · exact twelvePoint_0_1_2_1
    · exact twelvePoint_0_1_2_2
    · exact twelvePoint_0_1_2_3
    · exact twelvePoint_0_1_2_4
    · exact twelvePoint_0_1_2_5
    · exact twelvePoint_0_1_2_6
    · exact twelvePoint_0_1_2_7
    · exact twelvePoint_0_1_2_8
    · exact twelvePoint_0_1_2_9
  · have hd : d ≤ 8 := by omega
    interval_cases d
    · exact twelvePoint_0_1_3_0
    · exact twelvePoint_0_1_3_1
    · exact twelvePoint_0_1_3_2
    · exact twelvePoint_0_1_3_3
    · exact twelvePoint_0_1_3_4
    · exact twelvePoint_0_1_3_5
    · exact twelvePoint_0_1_3_6
    · exact twelvePoint_0_1_3_7
    · exact twelvePoint_0_1_3_8
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact twelvePoint_0_1_4_0
    · exact twelvePoint_0_1_4_1
    · exact twelvePoint_0_1_4_2
    · exact twelvePoint_0_1_4_3
    · exact twelvePoint_0_1_4_4
    · exact twelvePoint_0_1_4_5
    · exact twelvePoint_0_1_4_6
    · exact twelvePoint_0_1_4_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_0_1_5_0
    · exact twelvePoint_0_1_5_1
    · exact twelvePoint_0_1_5_2
    · exact twelvePoint_0_1_5_3
    · exact twelvePoint_0_1_5_4
    · exact twelvePoint_0_1_5_5
    · exact twelvePoint_0_1_5_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_0_1_6_0
    · exact twelvePoint_0_1_6_1
    · exact twelvePoint_0_1_6_2
    · exact twelvePoint_0_1_6_3
    · exact twelvePoint_0_1_6_4
    · exact twelvePoint_0_1_6_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_0_1_7_0
    · exact twelvePoint_0_1_7_1
    · exact twelvePoint_0_1_7_2
    · exact twelvePoint_0_1_7_3
    · exact twelvePoint_0_1_7_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_0_1_8_0
    · exact twelvePoint_0_1_8_1
    · exact twelvePoint_0_1_8_2
    · exact twelvePoint_0_1_8_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_0_1_9_0
    · exact twelvePoint_0_1_9_1
    · exact twelvePoint_0_1_9_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_0_1_10_0
    · exact twelvePoint_0_1_10_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_0_1_11_0

theorem twelveSlice_0_2 :
    ∀ c d : ℕ, c + d ≤ 10 → twelveDefectList (0 : ℕ) (2 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 10 := by omega
  interval_cases c
  · have hd : d ≤ 10 := by omega
    interval_cases d
    · exact twelvePoint_0_2_0_0
    · exact twelvePoint_0_2_0_1
    · exact twelvePoint_0_2_0_2
    · exact twelvePoint_0_2_0_3
    · exact twelvePoint_0_2_0_4
    · exact twelvePoint_0_2_0_5
    · exact twelvePoint_0_2_0_6
    · exact twelvePoint_0_2_0_7
    · exact twelvePoint_0_2_0_8
    · exact twelvePoint_0_2_0_9
    · exact twelvePoint_0_2_0_10
  · have hd : d ≤ 9 := by omega
    interval_cases d
    · exact twelvePoint_0_2_1_0
    · exact twelvePoint_0_2_1_1
    · exact twelvePoint_0_2_1_2
    · exact twelvePoint_0_2_1_3
    · exact twelvePoint_0_2_1_4
    · exact twelvePoint_0_2_1_5
    · exact twelvePoint_0_2_1_6
    · exact twelvePoint_0_2_1_7
    · exact twelvePoint_0_2_1_8
    · exact twelvePoint_0_2_1_9
  · have hd : d ≤ 8 := by omega
    interval_cases d
    · exact twelvePoint_0_2_2_0
    · exact twelvePoint_0_2_2_1
    · exact twelvePoint_0_2_2_2
    · exact twelvePoint_0_2_2_3
    · exact twelvePoint_0_2_2_4
    · exact twelvePoint_0_2_2_5
    · exact twelvePoint_0_2_2_6
    · exact twelvePoint_0_2_2_7
    · exact twelvePoint_0_2_2_8
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact twelvePoint_0_2_3_0
    · exact twelvePoint_0_2_3_1
    · exact twelvePoint_0_2_3_2
    · exact twelvePoint_0_2_3_3
    · exact twelvePoint_0_2_3_4
    · exact twelvePoint_0_2_3_5
    · exact twelvePoint_0_2_3_6
    · exact twelvePoint_0_2_3_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_0_2_4_0
    · exact twelvePoint_0_2_4_1
    · exact twelvePoint_0_2_4_2
    · exact twelvePoint_0_2_4_3
    · exact twelvePoint_0_2_4_4
    · exact twelvePoint_0_2_4_5
    · exact twelvePoint_0_2_4_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_0_2_5_0
    · exact twelvePoint_0_2_5_1
    · exact twelvePoint_0_2_5_2
    · exact twelvePoint_0_2_5_3
    · exact twelvePoint_0_2_5_4
    · exact twelvePoint_0_2_5_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_0_2_6_0
    · exact twelvePoint_0_2_6_1
    · exact twelvePoint_0_2_6_2
    · exact twelvePoint_0_2_6_3
    · exact twelvePoint_0_2_6_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_0_2_7_0
    · exact twelvePoint_0_2_7_1
    · exact twelvePoint_0_2_7_2
    · exact twelvePoint_0_2_7_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_0_2_8_0
    · exact twelvePoint_0_2_8_1
    · exact twelvePoint_0_2_8_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_0_2_9_0
    · exact twelvePoint_0_2_9_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_0_2_10_0

theorem twelveSlice_0_3 :
    ∀ c d : ℕ, c + d ≤ 9 → twelveDefectList (0 : ℕ) (3 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 9 := by omega
  interval_cases c
  · have hd : d ≤ 9 := by omega
    interval_cases d
    · exact twelvePoint_0_3_0_0
    · exact twelvePoint_0_3_0_1
    · exact twelvePoint_0_3_0_2
    · exact twelvePoint_0_3_0_3
    · exact twelvePoint_0_3_0_4
    · exact twelvePoint_0_3_0_5
    · exact twelvePoint_0_3_0_6
    · exact twelvePoint_0_3_0_7
    · exact twelvePoint_0_3_0_8
    · exact twelvePoint_0_3_0_9
  · have hd : d ≤ 8 := by omega
    interval_cases d
    · exact twelvePoint_0_3_1_0
    · exact twelvePoint_0_3_1_1
    · exact twelvePoint_0_3_1_2
    · exact twelvePoint_0_3_1_3
    · exact twelvePoint_0_3_1_4
    · exact twelvePoint_0_3_1_5
    · exact twelvePoint_0_3_1_6
    · exact twelvePoint_0_3_1_7
    · exact twelvePoint_0_3_1_8
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact twelvePoint_0_3_2_0
    · exact twelvePoint_0_3_2_1
    · exact twelvePoint_0_3_2_2
    · exact twelvePoint_0_3_2_3
    · exact twelvePoint_0_3_2_4
    · exact twelvePoint_0_3_2_5
    · exact twelvePoint_0_3_2_6
    · exact twelvePoint_0_3_2_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_0_3_3_0
    · exact twelvePoint_0_3_3_1
    · exact twelvePoint_0_3_3_2
    · exact twelvePoint_0_3_3_3
    · exact twelvePoint_0_3_3_4
    · exact twelvePoint_0_3_3_5
    · exact twelvePoint_0_3_3_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_0_3_4_0
    · exact twelvePoint_0_3_4_1
    · exact twelvePoint_0_3_4_2
    · exact twelvePoint_0_3_4_3
    · exact twelvePoint_0_3_4_4
    · exact twelvePoint_0_3_4_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_0_3_5_0
    · exact twelvePoint_0_3_5_1
    · exact twelvePoint_0_3_5_2
    · exact twelvePoint_0_3_5_3
    · exact twelvePoint_0_3_5_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_0_3_6_0
    · exact twelvePoint_0_3_6_1
    · exact twelvePoint_0_3_6_2
    · exact twelvePoint_0_3_6_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_0_3_7_0
    · exact twelvePoint_0_3_7_1
    · exact twelvePoint_0_3_7_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_0_3_8_0
    · exact twelvePoint_0_3_8_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_0_3_9_0

theorem twelveSlice_0_4 :
    ∀ c d : ℕ, c + d ≤ 8 → twelveDefectList (0 : ℕ) (4 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 8 := by omega
  interval_cases c
  · have hd : d ≤ 8 := by omega
    interval_cases d
    · exact twelvePoint_0_4_0_0
    · exact twelvePoint_0_4_0_1
    · exact twelvePoint_0_4_0_2
    · exact twelvePoint_0_4_0_3
    · exact twelvePoint_0_4_0_4
    · exact twelvePoint_0_4_0_5
    · exact twelvePoint_0_4_0_6
    · exact twelvePoint_0_4_0_7
    · exact twelvePoint_0_4_0_8
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact twelvePoint_0_4_1_0
    · exact twelvePoint_0_4_1_1
    · exact twelvePoint_0_4_1_2
    · exact twelvePoint_0_4_1_3
    · exact twelvePoint_0_4_1_4
    · exact twelvePoint_0_4_1_5
    · exact twelvePoint_0_4_1_6
    · exact twelvePoint_0_4_1_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_0_4_2_0
    · exact twelvePoint_0_4_2_1
    · exact twelvePoint_0_4_2_2
    · exact twelvePoint_0_4_2_3
    · exact twelvePoint_0_4_2_4
    · exact twelvePoint_0_4_2_5
    · exact twelvePoint_0_4_2_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_0_4_3_0
    · exact twelvePoint_0_4_3_1
    · exact twelvePoint_0_4_3_2
    · exact twelvePoint_0_4_3_3
    · exact twelvePoint_0_4_3_4
    · exact twelvePoint_0_4_3_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_0_4_4_0
    · exact twelvePoint_0_4_4_1
    · exact twelvePoint_0_4_4_2
    · exact twelvePoint_0_4_4_3
    · exact twelvePoint_0_4_4_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_0_4_5_0
    · exact twelvePoint_0_4_5_1
    · exact twelvePoint_0_4_5_2
    · exact twelvePoint_0_4_5_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_0_4_6_0
    · exact twelvePoint_0_4_6_1
    · exact twelvePoint_0_4_6_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_0_4_7_0
    · exact twelvePoint_0_4_7_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_0_4_8_0

theorem twelveSlice_0_5 :
    ∀ c d : ℕ, c + d ≤ 7 → twelveDefectList (0 : ℕ) (5 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 7 := by omega
  interval_cases c
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact twelvePoint_0_5_0_0
    · exact twelvePoint_0_5_0_1
    · exact twelvePoint_0_5_0_2
    · exact twelvePoint_0_5_0_3
    · exact twelvePoint_0_5_0_4
    · exact twelvePoint_0_5_0_5
    · exact twelvePoint_0_5_0_6
    · exact twelvePoint_0_5_0_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_0_5_1_0
    · exact twelvePoint_0_5_1_1
    · exact twelvePoint_0_5_1_2
    · exact twelvePoint_0_5_1_3
    · exact twelvePoint_0_5_1_4
    · exact twelvePoint_0_5_1_5
    · exact twelvePoint_0_5_1_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_0_5_2_0
    · exact twelvePoint_0_5_2_1
    · exact twelvePoint_0_5_2_2
    · exact twelvePoint_0_5_2_3
    · exact twelvePoint_0_5_2_4
    · exact twelvePoint_0_5_2_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_0_5_3_0
    · exact twelvePoint_0_5_3_1
    · exact twelvePoint_0_5_3_2
    · exact twelvePoint_0_5_3_3
    · exact twelvePoint_0_5_3_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_0_5_4_0
    · exact twelvePoint_0_5_4_1
    · exact twelvePoint_0_5_4_2
    · exact twelvePoint_0_5_4_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_0_5_5_0
    · exact twelvePoint_0_5_5_1
    · exact twelvePoint_0_5_5_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_0_5_6_0
    · exact twelvePoint_0_5_6_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_0_5_7_0

theorem twelveSlice_0_6 :
    ∀ c d : ℕ, c + d ≤ 6 → twelveDefectList (0 : ℕ) (6 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 6 := by omega
  interval_cases c
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_0_6_0_0
    · exact twelvePoint_0_6_0_1
    · exact twelvePoint_0_6_0_2
    · exact twelvePoint_0_6_0_3
    · exact twelvePoint_0_6_0_4
    · exact twelvePoint_0_6_0_5
    · exact twelvePoint_0_6_0_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_0_6_1_0
    · exact twelvePoint_0_6_1_1
    · exact twelvePoint_0_6_1_2
    · exact twelvePoint_0_6_1_3
    · exact twelvePoint_0_6_1_4
    · exact twelvePoint_0_6_1_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_0_6_2_0
    · exact twelvePoint_0_6_2_1
    · exact twelvePoint_0_6_2_2
    · exact twelvePoint_0_6_2_3
    · exact twelvePoint_0_6_2_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_0_6_3_0
    · exact twelvePoint_0_6_3_1
    · exact twelvePoint_0_6_3_2
    · exact twelvePoint_0_6_3_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_0_6_4_0
    · exact twelvePoint_0_6_4_1
    · exact twelvePoint_0_6_4_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_0_6_5_0
    · exact twelvePoint_0_6_5_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_0_6_6_0

theorem twelveSlice_0_7 :
    ∀ c d : ℕ, c + d ≤ 5 → twelveDefectList (0 : ℕ) (7 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 5 := by omega
  interval_cases c
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_0_7_0_0
    · exact twelvePoint_0_7_0_1
    · exact twelvePoint_0_7_0_2
    · exact twelvePoint_0_7_0_3
    · exact twelvePoint_0_7_0_4
    · exact twelvePoint_0_7_0_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_0_7_1_0
    · exact twelvePoint_0_7_1_1
    · exact twelvePoint_0_7_1_2
    · exact twelvePoint_0_7_1_3
    · exact twelvePoint_0_7_1_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_0_7_2_0
    · exact twelvePoint_0_7_2_1
    · exact twelvePoint_0_7_2_2
    · exact twelvePoint_0_7_2_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_0_7_3_0
    · exact twelvePoint_0_7_3_1
    · exact twelvePoint_0_7_3_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_0_7_4_0
    · exact twelvePoint_0_7_4_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_0_7_5_0

theorem twelveSlice_0_8 :
    ∀ c d : ℕ, c + d ≤ 4 → twelveDefectList (0 : ℕ) (8 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 4 := by omega
  interval_cases c
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_0_8_0_0
    · exact twelvePoint_0_8_0_1
    · exact twelvePoint_0_8_0_2
    · exact twelvePoint_0_8_0_3
    · exact twelvePoint_0_8_0_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_0_8_1_0
    · exact twelvePoint_0_8_1_1
    · exact twelvePoint_0_8_1_2
    · exact twelvePoint_0_8_1_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_0_8_2_0
    · exact twelvePoint_0_8_2_1
    · exact twelvePoint_0_8_2_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_0_8_3_0
    · exact twelvePoint_0_8_3_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_0_8_4_0

theorem twelveSlice_0_9 :
    ∀ c d : ℕ, c + d ≤ 3 → twelveDefectList (0 : ℕ) (9 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 3 := by omega
  interval_cases c
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_0_9_0_0
    · exact twelvePoint_0_9_0_1
    · exact twelvePoint_0_9_0_2
    · exact twelvePoint_0_9_0_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_0_9_1_0
    · exact twelvePoint_0_9_1_1
    · exact twelvePoint_0_9_1_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_0_9_2_0
    · exact twelvePoint_0_9_2_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_0_9_3_0

theorem twelveSlice_0_10 :
    ∀ c d : ℕ, c + d ≤ 2 → twelveDefectList (0 : ℕ) (10 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 2 := by omega
  interval_cases c
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_0_10_0_0
    · exact twelvePoint_0_10_0_1
    · exact twelvePoint_0_10_0_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_0_10_1_0
    · exact twelvePoint_0_10_1_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_0_10_2_0

theorem twelveSlice_0_11 :
    ∀ c d : ℕ, c + d ≤ 1 → twelveDefectList (0 : ℕ) (11 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 1 := by omega
  interval_cases c
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_0_11_0_0
    · exact twelvePoint_0_11_0_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_0_11_1_0

theorem twelveSlice_0_12 :
    ∀ c d : ℕ, c + d ≤ 0 → twelveDefectList (0 : ℕ) (12 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_0_12_0_0

theorem twelveSlice_1_0 :
    ∀ c d : ℕ, c + d ≤ 11 → twelveDefectList (1 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 11 := by omega
  interval_cases c
  · have hd : d ≤ 11 := by omega
    interval_cases d
    · exact twelvePoint_1_0_0_0
    · exact twelvePoint_1_0_0_1
    · exact twelvePoint_1_0_0_2
    · exact twelvePoint_1_0_0_3
    · exact twelvePoint_1_0_0_4
    · exact twelvePoint_1_0_0_5
    · exact twelvePoint_1_0_0_6
    · exact twelvePoint_1_0_0_7
    · exact twelvePoint_1_0_0_8
    · exact twelvePoint_1_0_0_9
    · exact twelvePoint_1_0_0_10
    · exact twelvePoint_1_0_0_11
  · have hd : d ≤ 10 := by omega
    interval_cases d
    · exact twelvePoint_1_0_1_0
    · exact twelvePoint_1_0_1_1
    · exact twelvePoint_1_0_1_2
    · exact twelvePoint_1_0_1_3
    · exact twelvePoint_1_0_1_4
    · exact twelvePoint_1_0_1_5
    · exact twelvePoint_1_0_1_6
    · exact twelvePoint_1_0_1_7
    · exact twelvePoint_1_0_1_8
    · exact twelvePoint_1_0_1_9
    · exact twelvePoint_1_0_1_10
  · have hd : d ≤ 9 := by omega
    interval_cases d
    · exact twelvePoint_1_0_2_0
    · exact twelvePoint_1_0_2_1
    · exact twelvePoint_1_0_2_2
    · exact twelvePoint_1_0_2_3
    · exact twelvePoint_1_0_2_4
    · exact twelvePoint_1_0_2_5
    · exact twelvePoint_1_0_2_6
    · exact twelvePoint_1_0_2_7
    · exact twelvePoint_1_0_2_8
    · exact twelvePoint_1_0_2_9
  · have hd : d ≤ 8 := by omega
    interval_cases d
    · exact twelvePoint_1_0_3_0
    · exact twelvePoint_1_0_3_1
    · exact twelvePoint_1_0_3_2
    · exact twelvePoint_1_0_3_3
    · exact twelvePoint_1_0_3_4
    · exact twelvePoint_1_0_3_5
    · exact twelvePoint_1_0_3_6
    · exact twelvePoint_1_0_3_7
    · exact twelvePoint_1_0_3_8
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact twelvePoint_1_0_4_0
    · exact twelvePoint_1_0_4_1
    · exact twelvePoint_1_0_4_2
    · exact twelvePoint_1_0_4_3
    · exact twelvePoint_1_0_4_4
    · exact twelvePoint_1_0_4_5
    · exact twelvePoint_1_0_4_6
    · exact twelvePoint_1_0_4_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_1_0_5_0
    · exact twelvePoint_1_0_5_1
    · exact twelvePoint_1_0_5_2
    · exact twelvePoint_1_0_5_3
    · exact twelvePoint_1_0_5_4
    · exact twelvePoint_1_0_5_5
    · exact twelvePoint_1_0_5_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_1_0_6_0
    · exact twelvePoint_1_0_6_1
    · exact twelvePoint_1_0_6_2
    · exact twelvePoint_1_0_6_3
    · exact twelvePoint_1_0_6_4
    · exact twelvePoint_1_0_6_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_1_0_7_0
    · exact twelvePoint_1_0_7_1
    · exact twelvePoint_1_0_7_2
    · exact twelvePoint_1_0_7_3
    · exact twelvePoint_1_0_7_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_1_0_8_0
    · exact twelvePoint_1_0_8_1
    · exact twelvePoint_1_0_8_2
    · exact twelvePoint_1_0_8_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_1_0_9_0
    · exact twelvePoint_1_0_9_1
    · exact twelvePoint_1_0_9_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_1_0_10_0
    · exact twelvePoint_1_0_10_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_1_0_11_0

theorem twelveSlice_1_1 :
    ∀ c d : ℕ, c + d ≤ 10 → twelveDefectList (1 : ℕ) (1 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 10 := by omega
  interval_cases c
  · have hd : d ≤ 10 := by omega
    interval_cases d
    · exact twelvePoint_1_1_0_0
    · exact twelvePoint_1_1_0_1
    · exact twelvePoint_1_1_0_2
    · exact twelvePoint_1_1_0_3
    · exact twelvePoint_1_1_0_4
    · exact twelvePoint_1_1_0_5
    · exact twelvePoint_1_1_0_6
    · exact twelvePoint_1_1_0_7
    · exact twelvePoint_1_1_0_8
    · exact twelvePoint_1_1_0_9
    · exact twelvePoint_1_1_0_10
  · have hd : d ≤ 9 := by omega
    interval_cases d
    · exact twelvePoint_1_1_1_0
    · exact twelvePoint_1_1_1_1
    · exact twelvePoint_1_1_1_2
    · exact twelvePoint_1_1_1_3
    · exact twelvePoint_1_1_1_4
    · exact twelvePoint_1_1_1_5
    · exact twelvePoint_1_1_1_6
    · exact twelvePoint_1_1_1_7
    · exact twelvePoint_1_1_1_8
    · exact twelvePoint_1_1_1_9
  · have hd : d ≤ 8 := by omega
    interval_cases d
    · exact twelvePoint_1_1_2_0
    · exact twelvePoint_1_1_2_1
    · exact twelvePoint_1_1_2_2
    · exact twelvePoint_1_1_2_3
    · exact twelvePoint_1_1_2_4
    · exact twelvePoint_1_1_2_5
    · exact twelvePoint_1_1_2_6
    · exact twelvePoint_1_1_2_7
    · exact twelvePoint_1_1_2_8
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact twelvePoint_1_1_3_0
    · exact twelvePoint_1_1_3_1
    · exact twelvePoint_1_1_3_2
    · exact twelvePoint_1_1_3_3
    · exact twelvePoint_1_1_3_4
    · exact twelvePoint_1_1_3_5
    · exact twelvePoint_1_1_3_6
    · exact twelvePoint_1_1_3_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_1_1_4_0
    · exact twelvePoint_1_1_4_1
    · exact twelvePoint_1_1_4_2
    · exact twelvePoint_1_1_4_3
    · exact twelvePoint_1_1_4_4
    · exact twelvePoint_1_1_4_5
    · exact twelvePoint_1_1_4_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_1_1_5_0
    · exact twelvePoint_1_1_5_1
    · exact twelvePoint_1_1_5_2
    · exact twelvePoint_1_1_5_3
    · exact twelvePoint_1_1_5_4
    · exact twelvePoint_1_1_5_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_1_1_6_0
    · exact twelvePoint_1_1_6_1
    · exact twelvePoint_1_1_6_2
    · exact twelvePoint_1_1_6_3
    · exact twelvePoint_1_1_6_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_1_1_7_0
    · exact twelvePoint_1_1_7_1
    · exact twelvePoint_1_1_7_2
    · exact twelvePoint_1_1_7_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_1_1_8_0
    · exact twelvePoint_1_1_8_1
    · exact twelvePoint_1_1_8_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_1_1_9_0
    · exact twelvePoint_1_1_9_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_1_1_10_0

theorem twelveSlice_1_2 :
    ∀ c d : ℕ, c + d ≤ 9 → twelveDefectList (1 : ℕ) (2 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 9 := by omega
  interval_cases c
  · have hd : d ≤ 9 := by omega
    interval_cases d
    · exact twelvePoint_1_2_0_0
    · exact twelvePoint_1_2_0_1
    · exact twelvePoint_1_2_0_2
    · exact twelvePoint_1_2_0_3
    · exact twelvePoint_1_2_0_4
    · exact twelvePoint_1_2_0_5
    · exact twelvePoint_1_2_0_6
    · exact twelvePoint_1_2_0_7
    · exact twelvePoint_1_2_0_8
    · exact twelvePoint_1_2_0_9
  · have hd : d ≤ 8 := by omega
    interval_cases d
    · exact twelvePoint_1_2_1_0
    · exact twelvePoint_1_2_1_1
    · exact twelvePoint_1_2_1_2
    · exact twelvePoint_1_2_1_3
    · exact twelvePoint_1_2_1_4
    · exact twelvePoint_1_2_1_5
    · exact twelvePoint_1_2_1_6
    · exact twelvePoint_1_2_1_7
    · exact twelvePoint_1_2_1_8
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact twelvePoint_1_2_2_0
    · exact twelvePoint_1_2_2_1
    · exact twelvePoint_1_2_2_2
    · exact twelvePoint_1_2_2_3
    · exact twelvePoint_1_2_2_4
    · exact twelvePoint_1_2_2_5
    · exact twelvePoint_1_2_2_6
    · exact twelvePoint_1_2_2_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_1_2_3_0
    · exact twelvePoint_1_2_3_1
    · exact twelvePoint_1_2_3_2
    · exact twelvePoint_1_2_3_3
    · exact twelvePoint_1_2_3_4
    · exact twelvePoint_1_2_3_5
    · exact twelvePoint_1_2_3_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_1_2_4_0
    · exact twelvePoint_1_2_4_1
    · exact twelvePoint_1_2_4_2
    · exact twelvePoint_1_2_4_3
    · exact twelvePoint_1_2_4_4
    · exact twelvePoint_1_2_4_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_1_2_5_0
    · exact twelvePoint_1_2_5_1
    · exact twelvePoint_1_2_5_2
    · exact twelvePoint_1_2_5_3
    · exact twelvePoint_1_2_5_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_1_2_6_0
    · exact twelvePoint_1_2_6_1
    · exact twelvePoint_1_2_6_2
    · exact twelvePoint_1_2_6_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_1_2_7_0
    · exact twelvePoint_1_2_7_1
    · exact twelvePoint_1_2_7_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_1_2_8_0
    · exact twelvePoint_1_2_8_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_1_2_9_0

theorem twelveSlice_1_3 :
    ∀ c d : ℕ, c + d ≤ 8 → twelveDefectList (1 : ℕ) (3 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 8 := by omega
  interval_cases c
  · have hd : d ≤ 8 := by omega
    interval_cases d
    · exact twelvePoint_1_3_0_0
    · exact twelvePoint_1_3_0_1
    · exact twelvePoint_1_3_0_2
    · exact twelvePoint_1_3_0_3
    · exact twelvePoint_1_3_0_4
    · exact twelvePoint_1_3_0_5
    · exact twelvePoint_1_3_0_6
    · exact twelvePoint_1_3_0_7
    · exact twelvePoint_1_3_0_8
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact twelvePoint_1_3_1_0
    · exact twelvePoint_1_3_1_1
    · exact twelvePoint_1_3_1_2
    · exact twelvePoint_1_3_1_3
    · exact twelvePoint_1_3_1_4
    · exact twelvePoint_1_3_1_5
    · exact twelvePoint_1_3_1_6
    · exact twelvePoint_1_3_1_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_1_3_2_0
    · exact twelvePoint_1_3_2_1
    · exact twelvePoint_1_3_2_2
    · exact twelvePoint_1_3_2_3
    · exact twelvePoint_1_3_2_4
    · exact twelvePoint_1_3_2_5
    · exact twelvePoint_1_3_2_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_1_3_3_0
    · exact twelvePoint_1_3_3_1
    · exact twelvePoint_1_3_3_2
    · exact twelvePoint_1_3_3_3
    · exact twelvePoint_1_3_3_4
    · exact twelvePoint_1_3_3_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_1_3_4_0
    · exact twelvePoint_1_3_4_1
    · exact twelvePoint_1_3_4_2
    · exact twelvePoint_1_3_4_3
    · exact twelvePoint_1_3_4_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_1_3_5_0
    · exact twelvePoint_1_3_5_1
    · exact twelvePoint_1_3_5_2
    · exact twelvePoint_1_3_5_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_1_3_6_0
    · exact twelvePoint_1_3_6_1
    · exact twelvePoint_1_3_6_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_1_3_7_0
    · exact twelvePoint_1_3_7_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_1_3_8_0

theorem twelveSlice_1_4 :
    ∀ c d : ℕ, c + d ≤ 7 → twelveDefectList (1 : ℕ) (4 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 7 := by omega
  interval_cases c
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact twelvePoint_1_4_0_0
    · exact twelvePoint_1_4_0_1
    · exact twelvePoint_1_4_0_2
    · exact twelvePoint_1_4_0_3
    · exact twelvePoint_1_4_0_4
    · exact twelvePoint_1_4_0_5
    · exact twelvePoint_1_4_0_6
    · exact twelvePoint_1_4_0_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_1_4_1_0
    · exact twelvePoint_1_4_1_1
    · exact twelvePoint_1_4_1_2
    · exact twelvePoint_1_4_1_3
    · exact twelvePoint_1_4_1_4
    · exact twelvePoint_1_4_1_5
    · exact twelvePoint_1_4_1_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_1_4_2_0
    · exact twelvePoint_1_4_2_1
    · exact twelvePoint_1_4_2_2
    · exact twelvePoint_1_4_2_3
    · exact twelvePoint_1_4_2_4
    · exact twelvePoint_1_4_2_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_1_4_3_0
    · exact twelvePoint_1_4_3_1
    · exact twelvePoint_1_4_3_2
    · exact twelvePoint_1_4_3_3
    · exact twelvePoint_1_4_3_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_1_4_4_0
    · exact twelvePoint_1_4_4_1
    · exact twelvePoint_1_4_4_2
    · exact twelvePoint_1_4_4_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_1_4_5_0
    · exact twelvePoint_1_4_5_1
    · exact twelvePoint_1_4_5_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_1_4_6_0
    · exact twelvePoint_1_4_6_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_1_4_7_0

theorem twelveSlice_1_5 :
    ∀ c d : ℕ, c + d ≤ 6 → twelveDefectList (1 : ℕ) (5 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 6 := by omega
  interval_cases c
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_1_5_0_0
    · exact twelvePoint_1_5_0_1
    · exact twelvePoint_1_5_0_2
    · exact twelvePoint_1_5_0_3
    · exact twelvePoint_1_5_0_4
    · exact twelvePoint_1_5_0_5
    · exact twelvePoint_1_5_0_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_1_5_1_0
    · exact twelvePoint_1_5_1_1
    · exact twelvePoint_1_5_1_2
    · exact twelvePoint_1_5_1_3
    · exact twelvePoint_1_5_1_4
    · exact twelvePoint_1_5_1_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_1_5_2_0
    · exact twelvePoint_1_5_2_1
    · exact twelvePoint_1_5_2_2
    · exact twelvePoint_1_5_2_3
    · exact twelvePoint_1_5_2_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_1_5_3_0
    · exact twelvePoint_1_5_3_1
    · exact twelvePoint_1_5_3_2
    · exact twelvePoint_1_5_3_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_1_5_4_0
    · exact twelvePoint_1_5_4_1
    · exact twelvePoint_1_5_4_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_1_5_5_0
    · exact twelvePoint_1_5_5_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_1_5_6_0

theorem twelveSlice_1_6 :
    ∀ c d : ℕ, c + d ≤ 5 → twelveDefectList (1 : ℕ) (6 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 5 := by omega
  interval_cases c
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_1_6_0_0
    · exact twelvePoint_1_6_0_1
    · exact twelvePoint_1_6_0_2
    · exact twelvePoint_1_6_0_3
    · exact twelvePoint_1_6_0_4
    · exact twelvePoint_1_6_0_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_1_6_1_0
    · exact twelvePoint_1_6_1_1
    · exact twelvePoint_1_6_1_2
    · exact twelvePoint_1_6_1_3
    · exact twelvePoint_1_6_1_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_1_6_2_0
    · exact twelvePoint_1_6_2_1
    · exact twelvePoint_1_6_2_2
    · exact twelvePoint_1_6_2_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_1_6_3_0
    · exact twelvePoint_1_6_3_1
    · exact twelvePoint_1_6_3_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_1_6_4_0
    · exact twelvePoint_1_6_4_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_1_6_5_0

theorem twelveSlice_1_7 :
    ∀ c d : ℕ, c + d ≤ 4 → twelveDefectList (1 : ℕ) (7 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 4 := by omega
  interval_cases c
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_1_7_0_0
    · exact twelvePoint_1_7_0_1
    · exact twelvePoint_1_7_0_2
    · exact twelvePoint_1_7_0_3
    · exact twelvePoint_1_7_0_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_1_7_1_0
    · exact twelvePoint_1_7_1_1
    · exact twelvePoint_1_7_1_2
    · exact twelvePoint_1_7_1_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_1_7_2_0
    · exact twelvePoint_1_7_2_1
    · exact twelvePoint_1_7_2_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_1_7_3_0
    · exact twelvePoint_1_7_3_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_1_7_4_0

theorem twelveSlice_1_8 :
    ∀ c d : ℕ, c + d ≤ 3 → twelveDefectList (1 : ℕ) (8 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 3 := by omega
  interval_cases c
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_1_8_0_0
    · exact twelvePoint_1_8_0_1
    · exact twelvePoint_1_8_0_2
    · exact twelvePoint_1_8_0_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_1_8_1_0
    · exact twelvePoint_1_8_1_1
    · exact twelvePoint_1_8_1_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_1_8_2_0
    · exact twelvePoint_1_8_2_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_1_8_3_0

theorem twelveSlice_1_9 :
    ∀ c d : ℕ, c + d ≤ 2 → twelveDefectList (1 : ℕ) (9 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 2 := by omega
  interval_cases c
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_1_9_0_0
    · exact twelvePoint_1_9_0_1
    · exact twelvePoint_1_9_0_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_1_9_1_0
    · exact twelvePoint_1_9_1_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_1_9_2_0

theorem twelveSlice_1_10 :
    ∀ c d : ℕ, c + d ≤ 1 → twelveDefectList (1 : ℕ) (10 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 1 := by omega
  interval_cases c
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_1_10_0_0
    · exact twelvePoint_1_10_0_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_1_10_1_0

theorem twelveSlice_1_11 :
    ∀ c d : ℕ, c + d ≤ 0 → twelveDefectList (1 : ℕ) (11 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_1_11_0_0

theorem twelveSlice_2_0 :
    ∀ c d : ℕ, c + d ≤ 10 → twelveDefectList (2 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 10 := by omega
  interval_cases c
  · have hd : d ≤ 10 := by omega
    interval_cases d
    · exact twelvePoint_2_0_0_0
    · exact twelvePoint_2_0_0_1
    · exact twelvePoint_2_0_0_2
    · exact twelvePoint_2_0_0_3
    · exact twelvePoint_2_0_0_4
    · exact twelvePoint_2_0_0_5
    · exact twelvePoint_2_0_0_6
    · exact twelvePoint_2_0_0_7
    · exact twelvePoint_2_0_0_8
    · exact twelvePoint_2_0_0_9
    · exact twelvePoint_2_0_0_10
  · have hd : d ≤ 9 := by omega
    interval_cases d
    · exact twelvePoint_2_0_1_0
    · exact twelvePoint_2_0_1_1
    · exact twelvePoint_2_0_1_2
    · exact twelvePoint_2_0_1_3
    · exact twelvePoint_2_0_1_4
    · exact twelvePoint_2_0_1_5
    · exact twelvePoint_2_0_1_6
    · exact twelvePoint_2_0_1_7
    · exact twelvePoint_2_0_1_8
    · exact twelvePoint_2_0_1_9
  · have hd : d ≤ 8 := by omega
    interval_cases d
    · exact twelvePoint_2_0_2_0
    · exact twelvePoint_2_0_2_1
    · exact twelvePoint_2_0_2_2
    · exact twelvePoint_2_0_2_3
    · exact twelvePoint_2_0_2_4
    · exact twelvePoint_2_0_2_5
    · exact twelvePoint_2_0_2_6
    · exact twelvePoint_2_0_2_7
    · exact twelvePoint_2_0_2_8
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact twelvePoint_2_0_3_0
    · exact twelvePoint_2_0_3_1
    · exact twelvePoint_2_0_3_2
    · exact twelvePoint_2_0_3_3
    · exact twelvePoint_2_0_3_4
    · exact twelvePoint_2_0_3_5
    · exact twelvePoint_2_0_3_6
    · exact twelvePoint_2_0_3_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_2_0_4_0
    · exact twelvePoint_2_0_4_1
    · exact twelvePoint_2_0_4_2
    · exact twelvePoint_2_0_4_3
    · exact twelvePoint_2_0_4_4
    · exact twelvePoint_2_0_4_5
    · exact twelvePoint_2_0_4_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_2_0_5_0
    · exact twelvePoint_2_0_5_1
    · exact twelvePoint_2_0_5_2
    · exact twelvePoint_2_0_5_3
    · exact twelvePoint_2_0_5_4
    · exact twelvePoint_2_0_5_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_2_0_6_0
    · exact twelvePoint_2_0_6_1
    · exact twelvePoint_2_0_6_2
    · exact twelvePoint_2_0_6_3
    · exact twelvePoint_2_0_6_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_2_0_7_0
    · exact twelvePoint_2_0_7_1
    · exact twelvePoint_2_0_7_2
    · exact twelvePoint_2_0_7_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_2_0_8_0
    · exact twelvePoint_2_0_8_1
    · exact twelvePoint_2_0_8_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_2_0_9_0
    · exact twelvePoint_2_0_9_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_2_0_10_0

theorem twelveSlice_2_1 :
    ∀ c d : ℕ, c + d ≤ 9 → twelveDefectList (2 : ℕ) (1 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 9 := by omega
  interval_cases c
  · have hd : d ≤ 9 := by omega
    interval_cases d
    · exact twelvePoint_2_1_0_0
    · exact twelvePoint_2_1_0_1
    · exact twelvePoint_2_1_0_2
    · exact twelvePoint_2_1_0_3
    · exact twelvePoint_2_1_0_4
    · exact twelvePoint_2_1_0_5
    · exact twelvePoint_2_1_0_6
    · exact twelvePoint_2_1_0_7
    · exact twelvePoint_2_1_0_8
    · exact twelvePoint_2_1_0_9
  · have hd : d ≤ 8 := by omega
    interval_cases d
    · exact twelvePoint_2_1_1_0
    · exact twelvePoint_2_1_1_1
    · exact twelvePoint_2_1_1_2
    · exact twelvePoint_2_1_1_3
    · exact twelvePoint_2_1_1_4
    · exact twelvePoint_2_1_1_5
    · exact twelvePoint_2_1_1_6
    · exact twelvePoint_2_1_1_7
    · exact twelvePoint_2_1_1_8
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact twelvePoint_2_1_2_0
    · exact twelvePoint_2_1_2_1
    · exact twelvePoint_2_1_2_2
    · exact twelvePoint_2_1_2_3
    · exact twelvePoint_2_1_2_4
    · exact twelvePoint_2_1_2_5
    · exact twelvePoint_2_1_2_6
    · exact twelvePoint_2_1_2_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_2_1_3_0
    · exact twelvePoint_2_1_3_1
    · exact twelvePoint_2_1_3_2
    · exact twelvePoint_2_1_3_3
    · exact twelvePoint_2_1_3_4
    · exact twelvePoint_2_1_3_5
    · exact twelvePoint_2_1_3_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_2_1_4_0
    · exact twelvePoint_2_1_4_1
    · exact twelvePoint_2_1_4_2
    · exact twelvePoint_2_1_4_3
    · exact twelvePoint_2_1_4_4
    · exact twelvePoint_2_1_4_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_2_1_5_0
    · exact twelvePoint_2_1_5_1
    · exact twelvePoint_2_1_5_2
    · exact twelvePoint_2_1_5_3
    · exact twelvePoint_2_1_5_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_2_1_6_0
    · exact twelvePoint_2_1_6_1
    · exact twelvePoint_2_1_6_2
    · exact twelvePoint_2_1_6_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_2_1_7_0
    · exact twelvePoint_2_1_7_1
    · exact twelvePoint_2_1_7_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_2_1_8_0
    · exact twelvePoint_2_1_8_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_2_1_9_0

theorem twelveSlice_2_2 :
    ∀ c d : ℕ, c + d ≤ 8 → twelveDefectList (2 : ℕ) (2 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 8 := by omega
  interval_cases c
  · have hd : d ≤ 8 := by omega
    interval_cases d
    · exact twelvePoint_2_2_0_0
    · exact twelvePoint_2_2_0_1
    · exact twelvePoint_2_2_0_2
    · exact twelvePoint_2_2_0_3
    · exact twelvePoint_2_2_0_4
    · exact twelvePoint_2_2_0_5
    · exact twelvePoint_2_2_0_6
    · exact twelvePoint_2_2_0_7
    · exact twelvePoint_2_2_0_8
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact twelvePoint_2_2_1_0
    · exact twelvePoint_2_2_1_1
    · exact twelvePoint_2_2_1_2
    · exact twelvePoint_2_2_1_3
    · exact twelvePoint_2_2_1_4
    · exact twelvePoint_2_2_1_5
    · exact twelvePoint_2_2_1_6
    · exact twelvePoint_2_2_1_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_2_2_2_0
    · exact twelvePoint_2_2_2_1
    · exact twelvePoint_2_2_2_2
    · exact twelvePoint_2_2_2_3
    · exact twelvePoint_2_2_2_4
    · exact twelvePoint_2_2_2_5
    · exact twelvePoint_2_2_2_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_2_2_3_0
    · exact twelvePoint_2_2_3_1
    · exact twelvePoint_2_2_3_2
    · exact twelvePoint_2_2_3_3
    · exact twelvePoint_2_2_3_4
    · exact twelvePoint_2_2_3_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_2_2_4_0
    · exact twelvePoint_2_2_4_1
    · exact twelvePoint_2_2_4_2
    · exact twelvePoint_2_2_4_3
    · exact twelvePoint_2_2_4_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_2_2_5_0
    · exact twelvePoint_2_2_5_1
    · exact twelvePoint_2_2_5_2
    · exact twelvePoint_2_2_5_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_2_2_6_0
    · exact twelvePoint_2_2_6_1
    · exact twelvePoint_2_2_6_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_2_2_7_0
    · exact twelvePoint_2_2_7_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_2_2_8_0

theorem twelveSlice_2_3 :
    ∀ c d : ℕ, c + d ≤ 7 → twelveDefectList (2 : ℕ) (3 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 7 := by omega
  interval_cases c
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact twelvePoint_2_3_0_0
    · exact twelvePoint_2_3_0_1
    · exact twelvePoint_2_3_0_2
    · exact twelvePoint_2_3_0_3
    · exact twelvePoint_2_3_0_4
    · exact twelvePoint_2_3_0_5
    · exact twelvePoint_2_3_0_6
    · exact twelvePoint_2_3_0_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_2_3_1_0
    · exact twelvePoint_2_3_1_1
    · exact twelvePoint_2_3_1_2
    · exact twelvePoint_2_3_1_3
    · exact twelvePoint_2_3_1_4
    · exact twelvePoint_2_3_1_5
    · exact twelvePoint_2_3_1_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_2_3_2_0
    · exact twelvePoint_2_3_2_1
    · exact twelvePoint_2_3_2_2
    · exact twelvePoint_2_3_2_3
    · exact twelvePoint_2_3_2_4
    · exact twelvePoint_2_3_2_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_2_3_3_0
    · exact twelvePoint_2_3_3_1
    · exact twelvePoint_2_3_3_2
    · exact twelvePoint_2_3_3_3
    · exact twelvePoint_2_3_3_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_2_3_4_0
    · exact twelvePoint_2_3_4_1
    · exact twelvePoint_2_3_4_2
    · exact twelvePoint_2_3_4_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_2_3_5_0
    · exact twelvePoint_2_3_5_1
    · exact twelvePoint_2_3_5_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_2_3_6_0
    · exact twelvePoint_2_3_6_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_2_3_7_0

theorem twelveSlice_2_4 :
    ∀ c d : ℕ, c + d ≤ 6 → twelveDefectList (2 : ℕ) (4 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 6 := by omega
  interval_cases c
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_2_4_0_0
    · exact twelvePoint_2_4_0_1
    · exact twelvePoint_2_4_0_2
    · exact twelvePoint_2_4_0_3
    · exact twelvePoint_2_4_0_4
    · exact twelvePoint_2_4_0_5
    · exact twelvePoint_2_4_0_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_2_4_1_0
    · exact twelvePoint_2_4_1_1
    · exact twelvePoint_2_4_1_2
    · exact twelvePoint_2_4_1_3
    · exact twelvePoint_2_4_1_4
    · exact twelvePoint_2_4_1_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_2_4_2_0
    · exact twelvePoint_2_4_2_1
    · exact twelvePoint_2_4_2_2
    · exact twelvePoint_2_4_2_3
    · exact twelvePoint_2_4_2_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_2_4_3_0
    · exact twelvePoint_2_4_3_1
    · exact twelvePoint_2_4_3_2
    · exact twelvePoint_2_4_3_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_2_4_4_0
    · exact twelvePoint_2_4_4_1
    · exact twelvePoint_2_4_4_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_2_4_5_0
    · exact twelvePoint_2_4_5_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_2_4_6_0

theorem twelveSlice_2_5 :
    ∀ c d : ℕ, c + d ≤ 5 → twelveDefectList (2 : ℕ) (5 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 5 := by omega
  interval_cases c
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_2_5_0_0
    · exact twelvePoint_2_5_0_1
    · exact twelvePoint_2_5_0_2
    · exact twelvePoint_2_5_0_3
    · exact twelvePoint_2_5_0_4
    · exact twelvePoint_2_5_0_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_2_5_1_0
    · exact twelvePoint_2_5_1_1
    · exact twelvePoint_2_5_1_2
    · exact twelvePoint_2_5_1_3
    · exact twelvePoint_2_5_1_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_2_5_2_0
    · exact twelvePoint_2_5_2_1
    · exact twelvePoint_2_5_2_2
    · exact twelvePoint_2_5_2_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_2_5_3_0
    · exact twelvePoint_2_5_3_1
    · exact twelvePoint_2_5_3_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_2_5_4_0
    · exact twelvePoint_2_5_4_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_2_5_5_0

theorem twelveSlice_2_6 :
    ∀ c d : ℕ, c + d ≤ 4 → twelveDefectList (2 : ℕ) (6 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 4 := by omega
  interval_cases c
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_2_6_0_0
    · exact twelvePoint_2_6_0_1
    · exact twelvePoint_2_6_0_2
    · exact twelvePoint_2_6_0_3
    · exact twelvePoint_2_6_0_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_2_6_1_0
    · exact twelvePoint_2_6_1_1
    · exact twelvePoint_2_6_1_2
    · exact twelvePoint_2_6_1_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_2_6_2_0
    · exact twelvePoint_2_6_2_1
    · exact twelvePoint_2_6_2_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_2_6_3_0
    · exact twelvePoint_2_6_3_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_2_6_4_0

theorem twelveSlice_2_7 :
    ∀ c d : ℕ, c + d ≤ 3 → twelveDefectList (2 : ℕ) (7 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 3 := by omega
  interval_cases c
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_2_7_0_0
    · exact twelvePoint_2_7_0_1
    · exact twelvePoint_2_7_0_2
    · exact twelvePoint_2_7_0_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_2_7_1_0
    · exact twelvePoint_2_7_1_1
    · exact twelvePoint_2_7_1_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_2_7_2_0
    · exact twelvePoint_2_7_2_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_2_7_3_0

theorem twelveSlice_2_8 :
    ∀ c d : ℕ, c + d ≤ 2 → twelveDefectList (2 : ℕ) (8 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 2 := by omega
  interval_cases c
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_2_8_0_0
    · exact twelvePoint_2_8_0_1
    · exact twelvePoint_2_8_0_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_2_8_1_0
    · exact twelvePoint_2_8_1_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_2_8_2_0

theorem twelveSlice_2_9 :
    ∀ c d : ℕ, c + d ≤ 1 → twelveDefectList (2 : ℕ) (9 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 1 := by omega
  interval_cases c
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_2_9_0_0
    · exact twelvePoint_2_9_0_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_2_9_1_0

theorem twelveSlice_2_10 :
    ∀ c d : ℕ, c + d ≤ 0 → twelveDefectList (2 : ℕ) (10 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_2_10_0_0

theorem twelveSlice_3_0 :
    ∀ c d : ℕ, c + d ≤ 9 → twelveDefectList (3 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 9 := by omega
  interval_cases c
  · have hd : d ≤ 9 := by omega
    interval_cases d
    · exact twelvePoint_3_0_0_0
    · exact twelvePoint_3_0_0_1
    · exact twelvePoint_3_0_0_2
    · exact twelvePoint_3_0_0_3
    · exact twelvePoint_3_0_0_4
    · exact twelvePoint_3_0_0_5
    · exact twelvePoint_3_0_0_6
    · exact twelvePoint_3_0_0_7
    · exact twelvePoint_3_0_0_8
    · exact twelvePoint_3_0_0_9
  · have hd : d ≤ 8 := by omega
    interval_cases d
    · exact twelvePoint_3_0_1_0
    · exact twelvePoint_3_0_1_1
    · exact twelvePoint_3_0_1_2
    · exact twelvePoint_3_0_1_3
    · exact twelvePoint_3_0_1_4
    · exact twelvePoint_3_0_1_5
    · exact twelvePoint_3_0_1_6
    · exact twelvePoint_3_0_1_7
    · exact twelvePoint_3_0_1_8
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact twelvePoint_3_0_2_0
    · exact twelvePoint_3_0_2_1
    · exact twelvePoint_3_0_2_2
    · exact twelvePoint_3_0_2_3
    · exact twelvePoint_3_0_2_4
    · exact twelvePoint_3_0_2_5
    · exact twelvePoint_3_0_2_6
    · exact twelvePoint_3_0_2_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_3_0_3_0
    · exact twelvePoint_3_0_3_1
    · exact twelvePoint_3_0_3_2
    · exact twelvePoint_3_0_3_3
    · exact twelvePoint_3_0_3_4
    · exact twelvePoint_3_0_3_5
    · exact twelvePoint_3_0_3_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_3_0_4_0
    · exact twelvePoint_3_0_4_1
    · exact twelvePoint_3_0_4_2
    · exact twelvePoint_3_0_4_3
    · exact twelvePoint_3_0_4_4
    · exact twelvePoint_3_0_4_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_3_0_5_0
    · exact twelvePoint_3_0_5_1
    · exact twelvePoint_3_0_5_2
    · exact twelvePoint_3_0_5_3
    · exact twelvePoint_3_0_5_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_3_0_6_0
    · exact twelvePoint_3_0_6_1
    · exact twelvePoint_3_0_6_2
    · exact twelvePoint_3_0_6_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_3_0_7_0
    · exact twelvePoint_3_0_7_1
    · exact twelvePoint_3_0_7_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_3_0_8_0
    · exact twelvePoint_3_0_8_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_3_0_9_0

theorem twelveSlice_3_1 :
    ∀ c d : ℕ, c + d ≤ 8 → twelveDefectList (3 : ℕ) (1 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 8 := by omega
  interval_cases c
  · have hd : d ≤ 8 := by omega
    interval_cases d
    · exact twelvePoint_3_1_0_0
    · exact twelvePoint_3_1_0_1
    · exact twelvePoint_3_1_0_2
    · exact twelvePoint_3_1_0_3
    · exact twelvePoint_3_1_0_4
    · exact twelvePoint_3_1_0_5
    · exact twelvePoint_3_1_0_6
    · exact twelvePoint_3_1_0_7
    · exact twelvePoint_3_1_0_8
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact twelvePoint_3_1_1_0
    · exact twelvePoint_3_1_1_1
    · exact twelvePoint_3_1_1_2
    · exact twelvePoint_3_1_1_3
    · exact twelvePoint_3_1_1_4
    · exact twelvePoint_3_1_1_5
    · exact twelvePoint_3_1_1_6
    · exact twelvePoint_3_1_1_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_3_1_2_0
    · exact twelvePoint_3_1_2_1
    · exact twelvePoint_3_1_2_2
    · exact twelvePoint_3_1_2_3
    · exact twelvePoint_3_1_2_4
    · exact twelvePoint_3_1_2_5
    · exact twelvePoint_3_1_2_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_3_1_3_0
    · exact twelvePoint_3_1_3_1
    · exact twelvePoint_3_1_3_2
    · exact twelvePoint_3_1_3_3
    · exact twelvePoint_3_1_3_4
    · exact twelvePoint_3_1_3_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_3_1_4_0
    · exact twelvePoint_3_1_4_1
    · exact twelvePoint_3_1_4_2
    · exact twelvePoint_3_1_4_3
    · exact twelvePoint_3_1_4_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_3_1_5_0
    · exact twelvePoint_3_1_5_1
    · exact twelvePoint_3_1_5_2
    · exact twelvePoint_3_1_5_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_3_1_6_0
    · exact twelvePoint_3_1_6_1
    · exact twelvePoint_3_1_6_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_3_1_7_0
    · exact twelvePoint_3_1_7_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_3_1_8_0

theorem twelveSlice_3_2 :
    ∀ c d : ℕ, c + d ≤ 7 → twelveDefectList (3 : ℕ) (2 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 7 := by omega
  interval_cases c
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact twelvePoint_3_2_0_0
    · exact twelvePoint_3_2_0_1
    · exact twelvePoint_3_2_0_2
    · exact twelvePoint_3_2_0_3
    · exact twelvePoint_3_2_0_4
    · exact twelvePoint_3_2_0_5
    · exact twelvePoint_3_2_0_6
    · exact twelvePoint_3_2_0_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_3_2_1_0
    · exact twelvePoint_3_2_1_1
    · exact twelvePoint_3_2_1_2
    · exact twelvePoint_3_2_1_3
    · exact twelvePoint_3_2_1_4
    · exact twelvePoint_3_2_1_5
    · exact twelvePoint_3_2_1_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_3_2_2_0
    · exact twelvePoint_3_2_2_1
    · exact twelvePoint_3_2_2_2
    · exact twelvePoint_3_2_2_3
    · exact twelvePoint_3_2_2_4
    · exact twelvePoint_3_2_2_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_3_2_3_0
    · exact twelvePoint_3_2_3_1
    · exact twelvePoint_3_2_3_2
    · exact twelvePoint_3_2_3_3
    · exact twelvePoint_3_2_3_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_3_2_4_0
    · exact twelvePoint_3_2_4_1
    · exact twelvePoint_3_2_4_2
    · exact twelvePoint_3_2_4_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_3_2_5_0
    · exact twelvePoint_3_2_5_1
    · exact twelvePoint_3_2_5_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_3_2_6_0
    · exact twelvePoint_3_2_6_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_3_2_7_0

theorem twelveSlice_3_3 :
    ∀ c d : ℕ, c + d ≤ 6 → twelveDefectList (3 : ℕ) (3 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 6 := by omega
  interval_cases c
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_3_3_0_0
    · exact twelvePoint_3_3_0_1
    · exact twelvePoint_3_3_0_2
    · exact twelvePoint_3_3_0_3
    · exact twelvePoint_3_3_0_4
    · exact twelvePoint_3_3_0_5
    · exact twelvePoint_3_3_0_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_3_3_1_0
    · exact twelvePoint_3_3_1_1
    · exact twelvePoint_3_3_1_2
    · exact twelvePoint_3_3_1_3
    · exact twelvePoint_3_3_1_4
    · exact twelvePoint_3_3_1_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_3_3_2_0
    · exact twelvePoint_3_3_2_1
    · exact twelvePoint_3_3_2_2
    · exact twelvePoint_3_3_2_3
    · exact twelvePoint_3_3_2_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_3_3_3_0
    · exact twelvePoint_3_3_3_1
    · exact twelvePoint_3_3_3_2
    · exact twelvePoint_3_3_3_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_3_3_4_0
    · exact twelvePoint_3_3_4_1
    · exact twelvePoint_3_3_4_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_3_3_5_0
    · exact twelvePoint_3_3_5_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_3_3_6_0

theorem twelveSlice_3_4 :
    ∀ c d : ℕ, c + d ≤ 5 → twelveDefectList (3 : ℕ) (4 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 5 := by omega
  interval_cases c
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_3_4_0_0
    · exact twelvePoint_3_4_0_1
    · exact twelvePoint_3_4_0_2
    · exact twelvePoint_3_4_0_3
    · exact twelvePoint_3_4_0_4
    · exact twelvePoint_3_4_0_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_3_4_1_0
    · exact twelvePoint_3_4_1_1
    · exact twelvePoint_3_4_1_2
    · exact twelvePoint_3_4_1_3
    · exact twelvePoint_3_4_1_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_3_4_2_0
    · exact twelvePoint_3_4_2_1
    · exact twelvePoint_3_4_2_2
    · exact twelvePoint_3_4_2_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_3_4_3_0
    · exact twelvePoint_3_4_3_1
    · exact twelvePoint_3_4_3_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_3_4_4_0
    · exact twelvePoint_3_4_4_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_3_4_5_0

theorem twelveSlice_3_5 :
    ∀ c d : ℕ, c + d ≤ 4 → twelveDefectList (3 : ℕ) (5 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 4 := by omega
  interval_cases c
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_3_5_0_0
    · exact twelvePoint_3_5_0_1
    · exact twelvePoint_3_5_0_2
    · exact twelvePoint_3_5_0_3
    · exact twelvePoint_3_5_0_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_3_5_1_0
    · exact twelvePoint_3_5_1_1
    · exact twelvePoint_3_5_1_2
    · exact twelvePoint_3_5_1_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_3_5_2_0
    · exact twelvePoint_3_5_2_1
    · exact twelvePoint_3_5_2_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_3_5_3_0
    · exact twelvePoint_3_5_3_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_3_5_4_0

theorem twelveSlice_3_6 :
    ∀ c d : ℕ, c + d ≤ 3 → twelveDefectList (3 : ℕ) (6 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 3 := by omega
  interval_cases c
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_3_6_0_0
    · exact twelvePoint_3_6_0_1
    · exact twelvePoint_3_6_0_2
    · exact twelvePoint_3_6_0_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_3_6_1_0
    · exact twelvePoint_3_6_1_1
    · exact twelvePoint_3_6_1_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_3_6_2_0
    · exact twelvePoint_3_6_2_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_3_6_3_0

theorem twelveSlice_3_7 :
    ∀ c d : ℕ, c + d ≤ 2 → twelveDefectList (3 : ℕ) (7 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 2 := by omega
  interval_cases c
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_3_7_0_0
    · exact twelvePoint_3_7_0_1
    · exact twelvePoint_3_7_0_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_3_7_1_0
    · exact twelvePoint_3_7_1_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_3_7_2_0

theorem twelveSlice_3_8 :
    ∀ c d : ℕ, c + d ≤ 1 → twelveDefectList (3 : ℕ) (8 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 1 := by omega
  interval_cases c
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_3_8_0_0
    · exact twelvePoint_3_8_0_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_3_8_1_0

theorem twelveSlice_3_9 :
    ∀ c d : ℕ, c + d ≤ 0 → twelveDefectList (3 : ℕ) (9 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_3_9_0_0

theorem twelveSlice_4_0 :
    ∀ c d : ℕ, c + d ≤ 8 → twelveDefectList (4 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 8 := by omega
  interval_cases c
  · have hd : d ≤ 8 := by omega
    interval_cases d
    · exact twelvePoint_4_0_0_0
    · exact twelvePoint_4_0_0_1
    · exact twelvePoint_4_0_0_2
    · exact twelvePoint_4_0_0_3
    · exact twelvePoint_4_0_0_4
    · exact twelvePoint_4_0_0_5
    · exact twelvePoint_4_0_0_6
    · exact twelvePoint_4_0_0_7
    · exact twelvePoint_4_0_0_8
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact twelvePoint_4_0_1_0
    · exact twelvePoint_4_0_1_1
    · exact twelvePoint_4_0_1_2
    · exact twelvePoint_4_0_1_3
    · exact twelvePoint_4_0_1_4
    · exact twelvePoint_4_0_1_5
    · exact twelvePoint_4_0_1_6
    · exact twelvePoint_4_0_1_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_4_0_2_0
    · exact twelvePoint_4_0_2_1
    · exact twelvePoint_4_0_2_2
    · exact twelvePoint_4_0_2_3
    · exact twelvePoint_4_0_2_4
    · exact twelvePoint_4_0_2_5
    · exact twelvePoint_4_0_2_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_4_0_3_0
    · exact twelvePoint_4_0_3_1
    · exact twelvePoint_4_0_3_2
    · exact twelvePoint_4_0_3_3
    · exact twelvePoint_4_0_3_4
    · exact twelvePoint_4_0_3_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_4_0_4_0
    · exact twelvePoint_4_0_4_1
    · exact twelvePoint_4_0_4_2
    · exact twelvePoint_4_0_4_3
    · exact twelvePoint_4_0_4_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_4_0_5_0
    · exact twelvePoint_4_0_5_1
    · exact twelvePoint_4_0_5_2
    · exact twelvePoint_4_0_5_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_4_0_6_0
    · exact twelvePoint_4_0_6_1
    · exact twelvePoint_4_0_6_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_4_0_7_0
    · exact twelvePoint_4_0_7_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_4_0_8_0

theorem twelveSlice_4_1 :
    ∀ c d : ℕ, c + d ≤ 7 → twelveDefectList (4 : ℕ) (1 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 7 := by omega
  interval_cases c
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact twelvePoint_4_1_0_0
    · exact twelvePoint_4_1_0_1
    · exact twelvePoint_4_1_0_2
    · exact twelvePoint_4_1_0_3
    · exact twelvePoint_4_1_0_4
    · exact twelvePoint_4_1_0_5
    · exact twelvePoint_4_1_0_6
    · exact twelvePoint_4_1_0_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_4_1_1_0
    · exact twelvePoint_4_1_1_1
    · exact twelvePoint_4_1_1_2
    · exact twelvePoint_4_1_1_3
    · exact twelvePoint_4_1_1_4
    · exact twelvePoint_4_1_1_5
    · exact twelvePoint_4_1_1_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_4_1_2_0
    · exact twelvePoint_4_1_2_1
    · exact twelvePoint_4_1_2_2
    · exact twelvePoint_4_1_2_3
    · exact twelvePoint_4_1_2_4
    · exact twelvePoint_4_1_2_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_4_1_3_0
    · exact twelvePoint_4_1_3_1
    · exact twelvePoint_4_1_3_2
    · exact twelvePoint_4_1_3_3
    · exact twelvePoint_4_1_3_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_4_1_4_0
    · exact twelvePoint_4_1_4_1
    · exact twelvePoint_4_1_4_2
    · exact twelvePoint_4_1_4_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_4_1_5_0
    · exact twelvePoint_4_1_5_1
    · exact twelvePoint_4_1_5_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_4_1_6_0
    · exact twelvePoint_4_1_6_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_4_1_7_0

theorem twelveSlice_4_2 :
    ∀ c d : ℕ, c + d ≤ 6 → twelveDefectList (4 : ℕ) (2 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 6 := by omega
  interval_cases c
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_4_2_0_0
    · exact twelvePoint_4_2_0_1
    · exact twelvePoint_4_2_0_2
    · exact twelvePoint_4_2_0_3
    · exact twelvePoint_4_2_0_4
    · exact twelvePoint_4_2_0_5
    · exact twelvePoint_4_2_0_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_4_2_1_0
    · exact twelvePoint_4_2_1_1
    · exact twelvePoint_4_2_1_2
    · exact twelvePoint_4_2_1_3
    · exact twelvePoint_4_2_1_4
    · exact twelvePoint_4_2_1_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_4_2_2_0
    · exact twelvePoint_4_2_2_1
    · exact twelvePoint_4_2_2_2
    · exact twelvePoint_4_2_2_3
    · exact twelvePoint_4_2_2_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_4_2_3_0
    · exact twelvePoint_4_2_3_1
    · exact twelvePoint_4_2_3_2
    · exact twelvePoint_4_2_3_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_4_2_4_0
    · exact twelvePoint_4_2_4_1
    · exact twelvePoint_4_2_4_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_4_2_5_0
    · exact twelvePoint_4_2_5_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_4_2_6_0

theorem twelveSlice_4_3 :
    ∀ c d : ℕ, c + d ≤ 5 → twelveDefectList (4 : ℕ) (3 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 5 := by omega
  interval_cases c
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_4_3_0_0
    · exact twelvePoint_4_3_0_1
    · exact twelvePoint_4_3_0_2
    · exact twelvePoint_4_3_0_3
    · exact twelvePoint_4_3_0_4
    · exact twelvePoint_4_3_0_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_4_3_1_0
    · exact twelvePoint_4_3_1_1
    · exact twelvePoint_4_3_1_2
    · exact twelvePoint_4_3_1_3
    · exact twelvePoint_4_3_1_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_4_3_2_0
    · exact twelvePoint_4_3_2_1
    · exact twelvePoint_4_3_2_2
    · exact twelvePoint_4_3_2_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_4_3_3_0
    · exact twelvePoint_4_3_3_1
    · exact twelvePoint_4_3_3_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_4_3_4_0
    · exact twelvePoint_4_3_4_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_4_3_5_0

theorem twelveSlice_4_4 :
    ∀ c d : ℕ, c + d ≤ 4 → twelveDefectList (4 : ℕ) (4 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 4 := by omega
  interval_cases c
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_4_4_0_0
    · exact twelvePoint_4_4_0_1
    · exact twelvePoint_4_4_0_2
    · exact twelvePoint_4_4_0_3
    · exact twelvePoint_4_4_0_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_4_4_1_0
    · exact twelvePoint_4_4_1_1
    · exact twelvePoint_4_4_1_2
    · exact twelvePoint_4_4_1_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_4_4_2_0
    · exact twelvePoint_4_4_2_1
    · exact twelvePoint_4_4_2_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_4_4_3_0
    · exact twelvePoint_4_4_3_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_4_4_4_0

theorem twelveSlice_4_5 :
    ∀ c d : ℕ, c + d ≤ 3 → twelveDefectList (4 : ℕ) (5 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 3 := by omega
  interval_cases c
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_4_5_0_0
    · exact twelvePoint_4_5_0_1
    · exact twelvePoint_4_5_0_2
    · exact twelvePoint_4_5_0_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_4_5_1_0
    · exact twelvePoint_4_5_1_1
    · exact twelvePoint_4_5_1_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_4_5_2_0
    · exact twelvePoint_4_5_2_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_4_5_3_0

theorem twelveSlice_4_6 :
    ∀ c d : ℕ, c + d ≤ 2 → twelveDefectList (4 : ℕ) (6 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 2 := by omega
  interval_cases c
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_4_6_0_0
    · exact twelvePoint_4_6_0_1
    · exact twelvePoint_4_6_0_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_4_6_1_0
    · exact twelvePoint_4_6_1_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_4_6_2_0

theorem twelveSlice_4_7 :
    ∀ c d : ℕ, c + d ≤ 1 → twelveDefectList (4 : ℕ) (7 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 1 := by omega
  interval_cases c
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_4_7_0_0
    · exact twelvePoint_4_7_0_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_4_7_1_0

theorem twelveSlice_4_8 :
    ∀ c d : ℕ, c + d ≤ 0 → twelveDefectList (4 : ℕ) (8 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_4_8_0_0

theorem twelveSlice_5_0 :
    ∀ c d : ℕ, c + d ≤ 7 → twelveDefectList (5 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 7 := by omega
  interval_cases c
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact twelvePoint_5_0_0_0
    · exact twelvePoint_5_0_0_1
    · exact twelvePoint_5_0_0_2
    · exact twelvePoint_5_0_0_3
    · exact twelvePoint_5_0_0_4
    · exact twelvePoint_5_0_0_5
    · exact twelvePoint_5_0_0_6
    · exact twelvePoint_5_0_0_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_5_0_1_0
    · exact twelvePoint_5_0_1_1
    · exact twelvePoint_5_0_1_2
    · exact twelvePoint_5_0_1_3
    · exact twelvePoint_5_0_1_4
    · exact twelvePoint_5_0_1_5
    · exact twelvePoint_5_0_1_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_5_0_2_0
    · exact twelvePoint_5_0_2_1
    · exact twelvePoint_5_0_2_2
    · exact twelvePoint_5_0_2_3
    · exact twelvePoint_5_0_2_4
    · exact twelvePoint_5_0_2_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_5_0_3_0
    · exact twelvePoint_5_0_3_1
    · exact twelvePoint_5_0_3_2
    · exact twelvePoint_5_0_3_3
    · exact twelvePoint_5_0_3_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_5_0_4_0
    · exact twelvePoint_5_0_4_1
    · exact twelvePoint_5_0_4_2
    · exact twelvePoint_5_0_4_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_5_0_5_0
    · exact twelvePoint_5_0_5_1
    · exact twelvePoint_5_0_5_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_5_0_6_0
    · exact twelvePoint_5_0_6_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_5_0_7_0

theorem twelveSlice_5_1 :
    ∀ c d : ℕ, c + d ≤ 6 → twelveDefectList (5 : ℕ) (1 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 6 := by omega
  interval_cases c
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_5_1_0_0
    · exact twelvePoint_5_1_0_1
    · exact twelvePoint_5_1_0_2
    · exact twelvePoint_5_1_0_3
    · exact twelvePoint_5_1_0_4
    · exact twelvePoint_5_1_0_5
    · exact twelvePoint_5_1_0_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_5_1_1_0
    · exact twelvePoint_5_1_1_1
    · exact twelvePoint_5_1_1_2
    · exact twelvePoint_5_1_1_3
    · exact twelvePoint_5_1_1_4
    · exact twelvePoint_5_1_1_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_5_1_2_0
    · exact twelvePoint_5_1_2_1
    · exact twelvePoint_5_1_2_2
    · exact twelvePoint_5_1_2_3
    · exact twelvePoint_5_1_2_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_5_1_3_0
    · exact twelvePoint_5_1_3_1
    · exact twelvePoint_5_1_3_2
    · exact twelvePoint_5_1_3_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_5_1_4_0
    · exact twelvePoint_5_1_4_1
    · exact twelvePoint_5_1_4_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_5_1_5_0
    · exact twelvePoint_5_1_5_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_5_1_6_0

theorem twelveSlice_5_2 :
    ∀ c d : ℕ, c + d ≤ 5 → twelveDefectList (5 : ℕ) (2 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 5 := by omega
  interval_cases c
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_5_2_0_0
    · exact twelvePoint_5_2_0_1
    · exact twelvePoint_5_2_0_2
    · exact twelvePoint_5_2_0_3
    · exact twelvePoint_5_2_0_4
    · exact twelvePoint_5_2_0_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_5_2_1_0
    · exact twelvePoint_5_2_1_1
    · exact twelvePoint_5_2_1_2
    · exact twelvePoint_5_2_1_3
    · exact twelvePoint_5_2_1_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_5_2_2_0
    · exact twelvePoint_5_2_2_1
    · exact twelvePoint_5_2_2_2
    · exact twelvePoint_5_2_2_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_5_2_3_0
    · exact twelvePoint_5_2_3_1
    · exact twelvePoint_5_2_3_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_5_2_4_0
    · exact twelvePoint_5_2_4_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_5_2_5_0

theorem twelveSlice_5_3 :
    ∀ c d : ℕ, c + d ≤ 4 → twelveDefectList (5 : ℕ) (3 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 4 := by omega
  interval_cases c
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_5_3_0_0
    · exact twelvePoint_5_3_0_1
    · exact twelvePoint_5_3_0_2
    · exact twelvePoint_5_3_0_3
    · exact twelvePoint_5_3_0_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_5_3_1_0
    · exact twelvePoint_5_3_1_1
    · exact twelvePoint_5_3_1_2
    · exact twelvePoint_5_3_1_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_5_3_2_0
    · exact twelvePoint_5_3_2_1
    · exact twelvePoint_5_3_2_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_5_3_3_0
    · exact twelvePoint_5_3_3_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_5_3_4_0

theorem twelveSlice_5_4 :
    ∀ c d : ℕ, c + d ≤ 3 → twelveDefectList (5 : ℕ) (4 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 3 := by omega
  interval_cases c
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_5_4_0_0
    · exact twelvePoint_5_4_0_1
    · exact twelvePoint_5_4_0_2
    · exact twelvePoint_5_4_0_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_5_4_1_0
    · exact twelvePoint_5_4_1_1
    · exact twelvePoint_5_4_1_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_5_4_2_0
    · exact twelvePoint_5_4_2_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_5_4_3_0

theorem twelveSlice_5_5 :
    ∀ c d : ℕ, c + d ≤ 2 → twelveDefectList (5 : ℕ) (5 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 2 := by omega
  interval_cases c
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_5_5_0_0
    · exact twelvePoint_5_5_0_1
    · exact twelvePoint_5_5_0_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_5_5_1_0
    · exact twelvePoint_5_5_1_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_5_5_2_0

theorem twelveSlice_5_6 :
    ∀ c d : ℕ, c + d ≤ 1 → twelveDefectList (5 : ℕ) (6 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 1 := by omega
  interval_cases c
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_5_6_0_0
    · exact twelvePoint_5_6_0_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_5_6_1_0

theorem twelveSlice_5_7 :
    ∀ c d : ℕ, c + d ≤ 0 → twelveDefectList (5 : ℕ) (7 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_5_7_0_0

theorem twelveSlice_6_0 :
    ∀ c d : ℕ, c + d ≤ 6 → twelveDefectList (6 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 6 := by omega
  interval_cases c
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact twelvePoint_6_0_0_0
    · exact twelvePoint_6_0_0_1
    · exact twelvePoint_6_0_0_2
    · exact twelvePoint_6_0_0_3
    · exact twelvePoint_6_0_0_4
    · exact twelvePoint_6_0_0_5
    · exact twelvePoint_6_0_0_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_6_0_1_0
    · exact twelvePoint_6_0_1_1
    · exact twelvePoint_6_0_1_2
    · exact twelvePoint_6_0_1_3
    · exact twelvePoint_6_0_1_4
    · exact twelvePoint_6_0_1_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_6_0_2_0
    · exact twelvePoint_6_0_2_1
    · exact twelvePoint_6_0_2_2
    · exact twelvePoint_6_0_2_3
    · exact twelvePoint_6_0_2_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_6_0_3_0
    · exact twelvePoint_6_0_3_1
    · exact twelvePoint_6_0_3_2
    · exact twelvePoint_6_0_3_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_6_0_4_0
    · exact twelvePoint_6_0_4_1
    · exact twelvePoint_6_0_4_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_6_0_5_0
    · exact twelvePoint_6_0_5_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_6_0_6_0

theorem twelveSlice_6_1 :
    ∀ c d : ℕ, c + d ≤ 5 → twelveDefectList (6 : ℕ) (1 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 5 := by omega
  interval_cases c
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_6_1_0_0
    · exact twelvePoint_6_1_0_1
    · exact twelvePoint_6_1_0_2
    · exact twelvePoint_6_1_0_3
    · exact twelvePoint_6_1_0_4
    · exact twelvePoint_6_1_0_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_6_1_1_0
    · exact twelvePoint_6_1_1_1
    · exact twelvePoint_6_1_1_2
    · exact twelvePoint_6_1_1_3
    · exact twelvePoint_6_1_1_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_6_1_2_0
    · exact twelvePoint_6_1_2_1
    · exact twelvePoint_6_1_2_2
    · exact twelvePoint_6_1_2_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_6_1_3_0
    · exact twelvePoint_6_1_3_1
    · exact twelvePoint_6_1_3_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_6_1_4_0
    · exact twelvePoint_6_1_4_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_6_1_5_0

theorem twelveSlice_6_2 :
    ∀ c d : ℕ, c + d ≤ 4 → twelveDefectList (6 : ℕ) (2 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 4 := by omega
  interval_cases c
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_6_2_0_0
    · exact twelvePoint_6_2_0_1
    · exact twelvePoint_6_2_0_2
    · exact twelvePoint_6_2_0_3
    · exact twelvePoint_6_2_0_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_6_2_1_0
    · exact twelvePoint_6_2_1_1
    · exact twelvePoint_6_2_1_2
    · exact twelvePoint_6_2_1_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_6_2_2_0
    · exact twelvePoint_6_2_2_1
    · exact twelvePoint_6_2_2_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_6_2_3_0
    · exact twelvePoint_6_2_3_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_6_2_4_0

theorem twelveSlice_6_3 :
    ∀ c d : ℕ, c + d ≤ 3 → twelveDefectList (6 : ℕ) (3 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 3 := by omega
  interval_cases c
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_6_3_0_0
    · exact twelvePoint_6_3_0_1
    · exact twelvePoint_6_3_0_2
    · exact twelvePoint_6_3_0_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_6_3_1_0
    · exact twelvePoint_6_3_1_1
    · exact twelvePoint_6_3_1_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_6_3_2_0
    · exact twelvePoint_6_3_2_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_6_3_3_0

theorem twelveSlice_6_4 :
    ∀ c d : ℕ, c + d ≤ 2 → twelveDefectList (6 : ℕ) (4 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 2 := by omega
  interval_cases c
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_6_4_0_0
    · exact twelvePoint_6_4_0_1
    · exact twelvePoint_6_4_0_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_6_4_1_0
    · exact twelvePoint_6_4_1_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_6_4_2_0

theorem twelveSlice_6_5 :
    ∀ c d : ℕ, c + d ≤ 1 → twelveDefectList (6 : ℕ) (5 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 1 := by omega
  interval_cases c
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_6_5_0_0
    · exact twelvePoint_6_5_0_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_6_5_1_0

theorem twelveSlice_6_6 :
    ∀ c d : ℕ, c + d ≤ 0 → twelveDefectList (6 : ℕ) (6 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_6_6_0_0

theorem twelveSlice_7_0 :
    ∀ c d : ℕ, c + d ≤ 5 → twelveDefectList (7 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 5 := by omega
  interval_cases c
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact twelvePoint_7_0_0_0
    · exact twelvePoint_7_0_0_1
    · exact twelvePoint_7_0_0_2
    · exact twelvePoint_7_0_0_3
    · exact twelvePoint_7_0_0_4
    · exact twelvePoint_7_0_0_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_7_0_1_0
    · exact twelvePoint_7_0_1_1
    · exact twelvePoint_7_0_1_2
    · exact twelvePoint_7_0_1_3
    · exact twelvePoint_7_0_1_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_7_0_2_0
    · exact twelvePoint_7_0_2_1
    · exact twelvePoint_7_0_2_2
    · exact twelvePoint_7_0_2_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_7_0_3_0
    · exact twelvePoint_7_0_3_1
    · exact twelvePoint_7_0_3_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_7_0_4_0
    · exact twelvePoint_7_0_4_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_7_0_5_0

theorem twelveSlice_7_1 :
    ∀ c d : ℕ, c + d ≤ 4 → twelveDefectList (7 : ℕ) (1 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 4 := by omega
  interval_cases c
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_7_1_0_0
    · exact twelvePoint_7_1_0_1
    · exact twelvePoint_7_1_0_2
    · exact twelvePoint_7_1_0_3
    · exact twelvePoint_7_1_0_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_7_1_1_0
    · exact twelvePoint_7_1_1_1
    · exact twelvePoint_7_1_1_2
    · exact twelvePoint_7_1_1_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_7_1_2_0
    · exact twelvePoint_7_1_2_1
    · exact twelvePoint_7_1_2_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_7_1_3_0
    · exact twelvePoint_7_1_3_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_7_1_4_0

theorem twelveSlice_7_2 :
    ∀ c d : ℕ, c + d ≤ 3 → twelveDefectList (7 : ℕ) (2 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 3 := by omega
  interval_cases c
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_7_2_0_0
    · exact twelvePoint_7_2_0_1
    · exact twelvePoint_7_2_0_2
    · exact twelvePoint_7_2_0_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_7_2_1_0
    · exact twelvePoint_7_2_1_1
    · exact twelvePoint_7_2_1_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_7_2_2_0
    · exact twelvePoint_7_2_2_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_7_2_3_0

theorem twelveSlice_7_3 :
    ∀ c d : ℕ, c + d ≤ 2 → twelveDefectList (7 : ℕ) (3 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 2 := by omega
  interval_cases c
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_7_3_0_0
    · exact twelvePoint_7_3_0_1
    · exact twelvePoint_7_3_0_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_7_3_1_0
    · exact twelvePoint_7_3_1_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_7_3_2_0

theorem twelveSlice_7_4 :
    ∀ c d : ℕ, c + d ≤ 1 → twelveDefectList (7 : ℕ) (4 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 1 := by omega
  interval_cases c
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_7_4_0_0
    · exact twelvePoint_7_4_0_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_7_4_1_0

theorem twelveSlice_7_5 :
    ∀ c d : ℕ, c + d ≤ 0 → twelveDefectList (7 : ℕ) (5 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_7_5_0_0

theorem twelveSlice_8_0 :
    ∀ c d : ℕ, c + d ≤ 4 → twelveDefectList (8 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 4 := by omega
  interval_cases c
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact twelvePoint_8_0_0_0
    · exact twelvePoint_8_0_0_1
    · exact twelvePoint_8_0_0_2
    · exact twelvePoint_8_0_0_3
    · exact twelvePoint_8_0_0_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_8_0_1_0
    · exact twelvePoint_8_0_1_1
    · exact twelvePoint_8_0_1_2
    · exact twelvePoint_8_0_1_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_8_0_2_0
    · exact twelvePoint_8_0_2_1
    · exact twelvePoint_8_0_2_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_8_0_3_0
    · exact twelvePoint_8_0_3_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_8_0_4_0

theorem twelveSlice_8_1 :
    ∀ c d : ℕ, c + d ≤ 3 → twelveDefectList (8 : ℕ) (1 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 3 := by omega
  interval_cases c
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_8_1_0_0
    · exact twelvePoint_8_1_0_1
    · exact twelvePoint_8_1_0_2
    · exact twelvePoint_8_1_0_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_8_1_1_0
    · exact twelvePoint_8_1_1_1
    · exact twelvePoint_8_1_1_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_8_1_2_0
    · exact twelvePoint_8_1_2_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_8_1_3_0

theorem twelveSlice_8_2 :
    ∀ c d : ℕ, c + d ≤ 2 → twelveDefectList (8 : ℕ) (2 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 2 := by omega
  interval_cases c
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_8_2_0_0
    · exact twelvePoint_8_2_0_1
    · exact twelvePoint_8_2_0_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_8_2_1_0
    · exact twelvePoint_8_2_1_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_8_2_2_0

theorem twelveSlice_8_3 :
    ∀ c d : ℕ, c + d ≤ 1 → twelveDefectList (8 : ℕ) (3 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 1 := by omega
  interval_cases c
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_8_3_0_0
    · exact twelvePoint_8_3_0_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_8_3_1_0

theorem twelveSlice_8_4 :
    ∀ c d : ℕ, c + d ≤ 0 → twelveDefectList (8 : ℕ) (4 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_8_4_0_0

theorem twelveSlice_9_0 :
    ∀ c d : ℕ, c + d ≤ 3 → twelveDefectList (9 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 3 := by omega
  interval_cases c
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact twelvePoint_9_0_0_0
    · exact twelvePoint_9_0_0_1
    · exact twelvePoint_9_0_0_2
    · exact twelvePoint_9_0_0_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_9_0_1_0
    · exact twelvePoint_9_0_1_1
    · exact twelvePoint_9_0_1_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_9_0_2_0
    · exact twelvePoint_9_0_2_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_9_0_3_0

theorem twelveSlice_9_1 :
    ∀ c d : ℕ, c + d ≤ 2 → twelveDefectList (9 : ℕ) (1 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 2 := by omega
  interval_cases c
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_9_1_0_0
    · exact twelvePoint_9_1_0_1
    · exact twelvePoint_9_1_0_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_9_1_1_0
    · exact twelvePoint_9_1_1_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_9_1_2_0

theorem twelveSlice_9_2 :
    ∀ c d : ℕ, c + d ≤ 1 → twelveDefectList (9 : ℕ) (2 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 1 := by omega
  interval_cases c
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_9_2_0_0
    · exact twelvePoint_9_2_0_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_9_2_1_0

theorem twelveSlice_9_3 :
    ∀ c d : ℕ, c + d ≤ 0 → twelveDefectList (9 : ℕ) (3 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_9_3_0_0

theorem twelveSlice_10_0 :
    ∀ c d : ℕ, c + d ≤ 2 → twelveDefectList (10 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 2 := by omega
  interval_cases c
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact twelvePoint_10_0_0_0
    · exact twelvePoint_10_0_0_1
    · exact twelvePoint_10_0_0_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_10_0_1_0
    · exact twelvePoint_10_0_1_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_10_0_2_0

theorem twelveSlice_10_1 :
    ∀ c d : ℕ, c + d ≤ 1 → twelveDefectList (10 : ℕ) (1 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 1 := by omega
  interval_cases c
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_10_1_0_0
    · exact twelvePoint_10_1_0_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_10_1_1_0

theorem twelveSlice_10_2 :
    ∀ c d : ℕ, c + d ≤ 0 → twelveDefectList (10 : ℕ) (2 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_10_2_0_0

theorem twelveSlice_11_0 :
    ∀ c d : ℕ, c + d ≤ 1 → twelveDefectList (11 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 1 := by omega
  interval_cases c
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact twelvePoint_11_0_0_0
    · exact twelvePoint_11_0_0_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_11_0_1_0

theorem twelveSlice_11_1 :
    ∀ c d : ℕ, c + d ≤ 0 → twelveDefectList (11 : ℕ) (1 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_11_1_0_0

theorem twelveSlice_12_0 :
    ∀ c d : ℕ, c + d ≤ 0 → twelveDefectList (12 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact twelvePoint_12_0_0_0

theorem twelveDefect_simplex (v : Fin 4 → ℕ) (hv : ∑ i, v i ≤ 12) :
    twelveDefectList (v 0) (v 1) (v 2) (v 3) 1 = 0 := by
  have key : ∀ a b c d : ℕ, a + b + c + d ≤ 12 → twelveDefectList a b c d 1 = 0 := by
    intro a b c d h
    have ha : a ≤ 12 := by omega
    interval_cases a
    · have hb : b ≤ 12 := by omega
      interval_cases b
      · exact twelveSlice_0_0 c d (by omega)
      · exact twelveSlice_0_1 c d (by omega)
      · exact twelveSlice_0_2 c d (by omega)
      · exact twelveSlice_0_3 c d (by omega)
      · exact twelveSlice_0_4 c d (by omega)
      · exact twelveSlice_0_5 c d (by omega)
      · exact twelveSlice_0_6 c d (by omega)
      · exact twelveSlice_0_7 c d (by omega)
      · exact twelveSlice_0_8 c d (by omega)
      · exact twelveSlice_0_9 c d (by omega)
      · exact twelveSlice_0_10 c d (by omega)
      · exact twelveSlice_0_11 c d (by omega)
      · exact twelveSlice_0_12 c d (by omega)
    · have hb : b ≤ 11 := by omega
      interval_cases b
      · exact twelveSlice_1_0 c d (by omega)
      · exact twelveSlice_1_1 c d (by omega)
      · exact twelveSlice_1_2 c d (by omega)
      · exact twelveSlice_1_3 c d (by omega)
      · exact twelveSlice_1_4 c d (by omega)
      · exact twelveSlice_1_5 c d (by omega)
      · exact twelveSlice_1_6 c d (by omega)
      · exact twelveSlice_1_7 c d (by omega)
      · exact twelveSlice_1_8 c d (by omega)
      · exact twelveSlice_1_9 c d (by omega)
      · exact twelveSlice_1_10 c d (by omega)
      · exact twelveSlice_1_11 c d (by omega)
    · have hb : b ≤ 10 := by omega
      interval_cases b
      · exact twelveSlice_2_0 c d (by omega)
      · exact twelveSlice_2_1 c d (by omega)
      · exact twelveSlice_2_2 c d (by omega)
      · exact twelveSlice_2_3 c d (by omega)
      · exact twelveSlice_2_4 c d (by omega)
      · exact twelveSlice_2_5 c d (by omega)
      · exact twelveSlice_2_6 c d (by omega)
      · exact twelveSlice_2_7 c d (by omega)
      · exact twelveSlice_2_8 c d (by omega)
      · exact twelveSlice_2_9 c d (by omega)
      · exact twelveSlice_2_10 c d (by omega)
    · have hb : b ≤ 9 := by omega
      interval_cases b
      · exact twelveSlice_3_0 c d (by omega)
      · exact twelveSlice_3_1 c d (by omega)
      · exact twelveSlice_3_2 c d (by omega)
      · exact twelveSlice_3_3 c d (by omega)
      · exact twelveSlice_3_4 c d (by omega)
      · exact twelveSlice_3_5 c d (by omega)
      · exact twelveSlice_3_6 c d (by omega)
      · exact twelveSlice_3_7 c d (by omega)
      · exact twelveSlice_3_8 c d (by omega)
      · exact twelveSlice_3_9 c d (by omega)
    · have hb : b ≤ 8 := by omega
      interval_cases b
      · exact twelveSlice_4_0 c d (by omega)
      · exact twelveSlice_4_1 c d (by omega)
      · exact twelveSlice_4_2 c d (by omega)
      · exact twelveSlice_4_3 c d (by omega)
      · exact twelveSlice_4_4 c d (by omega)
      · exact twelveSlice_4_5 c d (by omega)
      · exact twelveSlice_4_6 c d (by omega)
      · exact twelveSlice_4_7 c d (by omega)
      · exact twelveSlice_4_8 c d (by omega)
    · have hb : b ≤ 7 := by omega
      interval_cases b
      · exact twelveSlice_5_0 c d (by omega)
      · exact twelveSlice_5_1 c d (by omega)
      · exact twelveSlice_5_2 c d (by omega)
      · exact twelveSlice_5_3 c d (by omega)
      · exact twelveSlice_5_4 c d (by omega)
      · exact twelveSlice_5_5 c d (by omega)
      · exact twelveSlice_5_6 c d (by omega)
      · exact twelveSlice_5_7 c d (by omega)
    · have hb : b ≤ 6 := by omega
      interval_cases b
      · exact twelveSlice_6_0 c d (by omega)
      · exact twelveSlice_6_1 c d (by omega)
      · exact twelveSlice_6_2 c d (by omega)
      · exact twelveSlice_6_3 c d (by omega)
      · exact twelveSlice_6_4 c d (by omega)
      · exact twelveSlice_6_5 c d (by omega)
      · exact twelveSlice_6_6 c d (by omega)
    · have hb : b ≤ 5 := by omega
      interval_cases b
      · exact twelveSlice_7_0 c d (by omega)
      · exact twelveSlice_7_1 c d (by omega)
      · exact twelveSlice_7_2 c d (by omega)
      · exact twelveSlice_7_3 c d (by omega)
      · exact twelveSlice_7_4 c d (by omega)
      · exact twelveSlice_7_5 c d (by omega)
    · have hb : b ≤ 4 := by omega
      interval_cases b
      · exact twelveSlice_8_0 c d (by omega)
      · exact twelveSlice_8_1 c d (by omega)
      · exact twelveSlice_8_2 c d (by omega)
      · exact twelveSlice_8_3 c d (by omega)
      · exact twelveSlice_8_4 c d (by omega)
    · have hb : b ≤ 3 := by omega
      interval_cases b
      · exact twelveSlice_9_0 c d (by omega)
      · exact twelveSlice_9_1 c d (by omega)
      · exact twelveSlice_9_2 c d (by omega)
      · exact twelveSlice_9_3 c d (by omega)
    · have hb : b ≤ 2 := by omega
      interval_cases b
      · exact twelveSlice_10_0 c d (by omega)
      · exact twelveSlice_10_1 c d (by omega)
      · exact twelveSlice_10_2 c d (by omega)
    · have hb : b ≤ 1 := by omega
      interval_cases b
      · exact twelveSlice_11_0 c d (by omega)
      · exact twelveSlice_11_1 c d (by omega)
    · have hb : b ≤ 0 := by omega
      interval_cases b
      · exact twelveSlice_12_0 c d (by omega)
  rw [Fin.sum_univ_four] at hv
  exact key (v 0) (v 1) (v 2) (v 3) hv

end DepolarizingThreshold

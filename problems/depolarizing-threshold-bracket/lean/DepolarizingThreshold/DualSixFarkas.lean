import DepolarizingThreshold.DualSixLaw
import DepolarizingThreshold.DualSixBlocksA
import DepolarizingThreshold.DualSixBlocksB
import DepolarizingThreshold.DualSixZeroB
import DepolarizingThreshold.DualSixBlocksE
import DepolarizingThreshold.DualSixRows
import Mathlib.Tactic.IntervalCases

/-! The second-level program on six uses at the noise `23/100` has no solution.

The blocks of the six key ranges pass their checks, their weighted tables agree with the search
tree on every key, the keys of the tree are keys of label lists with values only on even-even
lists, the value of the target against frame B is negative, and the transposed identity holds at
the nondecreasing label lists; the dual certificate gives the infeasibility (`labelDual_six`).
-/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The blocks of the dual certificate on six uses. -/
def dualSixBlocks : List SixBlock :=
  dualSixGroup1 ++ dualSixGroup2 ++ dualSixGroup3 ++ dualSixGroup4 ++ dualSixGroup5 ++
    dualSixGroup6

theorem dualSixBlocks_ok : ∀ B ∈ dualSixBlocks, blockOk dualSixDenP dualSixDenB B = true := by
  have h : dualSixBlocks.all (blockOk dualSixDenP dualSixDenB) = true := by
    simp only [dualSixBlocks, List.all_append, dualSixGroup1_ok, dualSixGroup2_ok,
      dualSixGroup3_ok, dualSixGroup4_ok, dualSixGroup5_ok, dualSixGroup6_ok, Bool.and_self]
  exact List.all_eq_true.mp h

theorem dualSixBlocks_P (k : ℕ) (hk : k < 70368744177664) :
    sumKey k (contribP dualSixBlocks) = dualSixTree.findP k := by
  have h1 := contribP_of_zeroCheck dualSixTree_ok dualSixGroup1_zeroP
  have h2 := contribP_of_zeroCheck dualSixTree_ok dualSixGroup2_zeroP
  have h3 := contribP_of_zeroCheck dualSixTree_ok dualSixGroup3_zeroP
  have h4 := contribP_of_zeroCheck dualSixTree_ok dualSixGroup4_zeroP
  have h5 := contribP_of_zeroCheck dualSixTree_ok dualSixGroup5_zeroP
  have h6 := contribP_of_zeroCheck dualSixTree_ok dualSixGroup6_zeroP
  have h12 := contribP_append (by norm_num) (by norm_num) h1 h2
  have h13 := contribP_append (by norm_num) (by norm_num) h12 h3
  have h14 := contribP_append (by norm_num) (by norm_num) h13 h4
  have h15 := contribP_append (by norm_num) (by norm_num) h14 h5
  have h16 := contribP_append (by norm_num) (by norm_num) h15 h6
  have h := h16 k
  rw [if_pos ⟨Nat.zero_le k, hk⟩] at h
  exact h

theorem dualSixBlocks_B (k : ℕ) (hk : k < 70368744177664) :
    sumKey k (contribB dualSixBlocks) = dualSixTree.findB k := by
  have h1 := contribB_of_zeroCheck dualSixTree_ok dualSixGroup1_zeroB
  have h2 := contribB_of_zeroCheck dualSixTree_ok dualSixGroup2_zeroB
  have h3 := contribB_of_zeroCheck dualSixTree_ok dualSixGroup3_zeroB
  have h4 := contribB_of_zeroCheck dualSixTree_ok dualSixGroup4_zeroB
  have h5 := contribB_of_zeroCheck dualSixTree_ok dualSixGroup5_zeroB
  have h6 := contribB_of_zeroCheck dualSixTree_ok dualSixGroup6_zeroB
  have h12 := contribB_append (by norm_num) (by norm_num) h1 h2
  have h13 := contribB_append (by norm_num) (by norm_num) h12 h3
  have h14 := contribB_append (by norm_num) (by norm_num) h13 h4
  have h15 := contribB_append (by norm_num) (by norm_num) h14 h5
  have h16 := contribB_append (by norm_num) (by norm_num) h15 h6
  have h := h16 k
  rw [if_pos ⟨Nat.zero_le k, hk⟩] at h
  exact h

theorem dualSixRows :
    (monoLists 6 0).all (dualRowOk dualSixDenB dualSixDenP dualSixTree) = true := by
  apply monoLists_all_of_first
  intro a ha
  interval_cases a
  exacts [dualSixRows0, dualSixRows1, dualSixRows2, dualSixRows3, dualSixRows4, dualSixRows5,
    dualSixRows6, dualSixRows7, dualSixRows8, dualSixRows9, dualSixRows10, dualSixRows11,
    dualSixRows12, dualSixRows13]

/-- The second-level program on six uses at the noise `23/100` has no solution: no label
coordinates `c` of frame P and `d` of frame B, nonnegative against every Gram family with
nonnegative weights, satisfy `c f + Σ_g d g ∏_i gammaB (f i) (g i) = lowFrameWeight f` at every
even-even label string `f` of six sites. -/
theorem labelDual_six (c d : (Fin 6 → Fin 14) → ℝ)
    (hc : ∀ (K : Type) [Fintype K] (ω : K → ℝ) (v : K → (Fin 6 → Fin 6) → ℝ),
      (∀ k, 0 ≤ ω k) → 0 ≤ ∑ f, c f * gramWeight ω v f)
    (hd : ∀ (K : Type) [Fintype K] (ω : K → ℝ) (v : K → (Fin 6 → Fin 6) → ℝ),
      (∀ k, 0 ≤ ω k) → 0 ≤ ∑ g, d g * gramWeight ω v g)
    (hid : ∀ f : Fin 6 → Fin 14, ∏ i, stateParity (rowState (f i)) = 1 →
      ∏ i, stateParity (colState (f i)) = 1 →
      c f + ∑ g, d g * ∏ i, (gammaB (f i) (g i) : ℝ) = lowFrameWeight f) : False :=
  labelDual_of_checks dualSixBlocks dualSixTree dualSixDenP dualSixDenB (by decide) (by decide)
    dualSixBlocks_ok dualSixTree_ok dualSixBlocks_P dualSixBlocks_B dualSixNodes_ok
    dualSixValue_neg dualSixRows c d hc hd hid

end DepolarizingThreshold

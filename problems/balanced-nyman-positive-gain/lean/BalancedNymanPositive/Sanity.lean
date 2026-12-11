import BalancedNymanPositive.Statement

/-!
# Satisfiability witnesses and degenerate objects of the statement

Fixed instances guard the definitions; they are not evidence for any claim.

* `admissible_dirac`: for every `N >= 1` the point mass `delta_1` (balance `1`,
  `q(t) = 1 - {t} >= 0`) belongs to the item's class, so `Admissible` and `Balanced` are
  satisfiable for every `N >= 1`.
* `dPlus_le_dirac`, `dSigned_le_dPlus`: `d_N^{2} <= d_N^{+,2} <= E(delta_1)` for `N >= 1`.
* `dPlus_eq_top`: for `N < 1` the class is empty (a measure on the empty set cannot have
  balance `1`), so `d_N^{+,2} = ⊤`; this does not affect the `liminf`.
* `log_one_mul`: the degenerate cutoff `N = 1` contributes `0`.
-/

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal

namespace BalancedNymanPositive

theorem residual_dirac (t : ℝ) :
    residual (Measure.dirac 1) 0 t = 1 - Int.fract t := by
  simp [residual]

theorem balanced_dirac {N : ℝ} (hN : 1 ≤ N) : Balanced N (Measure.dirac 1) 0 where
  finite_pos := inferInstance
  finite_neg := inferInstance
  support_pos := by
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp [hN]
  support_neg := by simp
  balance := by simp

theorem admissible_dirac {N : ℝ} (hN : 1 ≤ N) : Admissible N (Measure.dirac 1) 0 where
  balanced := balanced_dirac hN
  positive t _ := by
    rw [residual_dirac]
    linarith [Int.fract_lt_one t]

theorem dPlus_le_dirac {N : ℝ} (hN : 1 ≤ N) : dPlus N ≤ energy (Measure.dirac 1) 0 :=
  iInf₂_le_of_le (Measure.dirac 1) 0 (iInf_le_of_le (admissible_dirac hN) le_rfl)

theorem dSigned_le_dPlus (N : ℝ) : dSigned N ≤ dPlus N :=
  le_iInf₂ fun μp μn => le_iInf fun h =>
    iInf₂_le_of_le μp μn (iInf_le_of_le h.balanced le_rfl)

theorem dPlus_eq_top {N : ℝ} (hN : N < 1) : dPlus N = ⊤ := by
  refine iInf₂_eq_top.mpr fun μp μn => iInf_eq_top.mpr fun h => absurd h.balanced.balance ?_
  have he : (Icc (1 : ℝ) N)ᶜ = univ := by
    rw [Icc_eq_empty (not_le.mpr hN), compl_empty]
  have hp : μp = 0 := Measure.measure_univ_eq_zero.mp (he ▸ h.balanced.support_pos)
  have hn : μn = 0 := Measure.measure_univ_eq_zero.mp (he ▸ h.balanced.support_neg)
  simp [hp, hn]

theorem log_one_mul : ENNReal.ofReal (Real.log 1) * dPlus 1 = 0 := by simp

end BalancedNymanPositive

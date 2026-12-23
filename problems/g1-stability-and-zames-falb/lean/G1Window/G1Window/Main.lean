import G1Window.Five
import G1Window.Mono
import G1Window.Sound
import G1AbsExact.Main

set_option autoImplicit false

/-!
# `main : Statement`

* `κ_abs(G₁) = 73/34`: `G1AbsExact.main` (copied modules of the project of our note on that
  value).
* Upper bound for every window: `kappaWin_le` (soundness of the test and the period-three free
  oscillation).
* Lower bound from `N = 5` on: the family certificate (`windowTest_five`) on `[107/50, 73/34)` and
  the monotonicity of the hierarchy in the window length (`windowTest_mono`).
-/

namespace G1Window

open G1AbsStability

/-- `κ_N(G₁) = 73/34` for every window length `N ≥ 5`. -/
theorem kappaWin_eq {N : ℕ} (hN : 5 ≤ N) : kappaWin N = 73 / 34 := by
  refine le_antisymm (kappaWin_le N) (le_of_forall_lt fun c hc => ?_)
  set d : ℝ := max ((c + 73 / 34) / 2) (107 / 50) with hd
  have hcd : c < d := by
    rcases le_or_gt (107 / 50) c with h | h
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    · exact lt_of_lt_of_le h (le_max_right _ _)
  have hd1 : 107 / 50 ≤ d := le_max_right _ _
  have hd2 : d < 73 / 34 := max_lt (by linarith) (by norm_num)
  have hmem : d ∈ {κ : ℝ | 0 < κ ∧ WindowTest N κ} :=
    ⟨by linarith, windowTest_mono hN (windowTest_five hd1 hd2)⟩
  exact lt_of_lt_of_le hcd (le_csSup (bddAbove_win N) hmem)

/-- `sup_N κ_N(G₁) = 73/34`. -/
theorem iSup_kappaWin : (⨆ N : ℕ, kappaWin N) = 73 / 34 :=
  ciSup_eq_of_forall_le_of_forall_lt_exists_gt kappaWin_le
    fun w hw => ⟨5, by rw [kappaWin_eq le_rfl]; exact hw⟩

/-- **Kharitenko's window hierarchy reaches `κ_abs(G₁) = 73/34` at the window `N = 5`.** -/
theorem main : Statement := by
  have hk : kappaAbs = 73 / 34 := G1AbsExact.main.2
  exact ⟨hk, fun N hN => (kappaWin_eq hN).trans hk.symm, iSup_kappaWin.trans hk.symm⟩

end G1Window

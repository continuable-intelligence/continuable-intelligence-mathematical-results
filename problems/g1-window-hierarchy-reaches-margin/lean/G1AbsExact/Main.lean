import G1AbsExact.Statement
import G1AbsExact.Sanity
import G1AbsExact.Family.Lower

set_option autoImplicit false

/-!
# `main : Statement`

* `forward_direction` (copied modules): `RobustlyStable κ → κ < 73/34` and `κ_abs(G₁) ≤ 73/34`.
* `Family.robustlyStable_family`: robust stability on `[107/50, 73/34)` by one family of window
  certificates (Corollary 1 of arXiv:2607.23599v1 with (9), N = 5), affine in the parameter
  `s = (1/κ - 34/73)(7811/12)`; below `107/50` by `RobustlyStable.mono`.
* `κ_abs(G₁) ≥ 73/34`: every `c < 73/34` lies below some `d ∈ [107/50, 73/34)` with
  `d ≤ κ_abs(G₁)` (`le_kappaAbs`).
-/

namespace G1AbsExact

open G1AbsStability

/-- The loop of `G₁` is robustly stable for every `κ < 73/34`. -/
theorem robustlyStable_of_lt {κ : ℝ} (hκ : κ < 73 / 34) : RobustlyStable κ := by
  by_cases h : 107 / 50 ≤ κ
  · exact Family.robustlyStable_family h hκ
  · exact RobustlyStable.mono (Family.robustlyStable_family le_rfl (by norm_num)) (by linarith)

/-- **The absolute-stability margin of `G₁` is exactly `73/34`.** -/
theorem main : Statement := by
  refine ⟨fun κ => ⟨forward_direction.1 κ, robustlyStable_of_lt⟩,
    le_antisymm forward_direction.2 (le_of_forall_lt fun c hc => ?_)⟩
  set d : ℝ := max ((c + 73 / 34) / 2) (107 / 50) with hd
  have hcd : c < d := by
    rcases le_or_gt (107 / 50) c with h | h
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    · exact lt_of_lt_of_le h (le_max_right _ _)
  have hd1 : 107 / 50 ≤ d := le_max_right _ _
  have hd2 : d < 73 / 34 := max_lt (by linarith) (by norm_num)
  exact lt_of_lt_of_le hcd
    (le_kappaAbs (by linarith) (Family.robustlyStable_family hd1 hd2))

end G1AbsExact

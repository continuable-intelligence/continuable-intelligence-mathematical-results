import G1Window.Five
import G1Window.Sound

set_option autoImplicit false

/-!
# The definitions inside `Statement` are neither empty nor trivial

* `windowTest_satisfiable`: the window test is feasible at `N = 5`, `κ = 107/50`.
* `not_windowTest_boundary`: it is infeasible at `κ = 73/34` for every window length `N`, so
  `WindowTest` is not constant in `κ`, and the supremum `κ_N(G₁) = 73/34` (`N ≥ 5`) is not
  attained.
* `kappaWin_le_all`: `κ_N(G₁) ≤ 73/34` for every `N` (also `N ≤ 4`).
-/

namespace G1Window

open G1AbsStability

theorem windowTest_satisfiable : WindowTest 5 (107 / 50) :=
  windowTest_five le_rfl (by norm_num)

theorem not_windowTest_boundary (N : ℕ) : ¬ WindowTest N (73 / 34) := fun h =>
  not_robustlyStable le_rfl (robustlyStable_of_windowTest (by norm_num) h)

theorem kappaWin_le_all (N : ℕ) : kappaWin N ≤ 73 / 34 :=
  kappaWin_le N

end G1Window

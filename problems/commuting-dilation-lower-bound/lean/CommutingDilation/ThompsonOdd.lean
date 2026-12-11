import Mathlib

set_option autoImplicit false

/-!
# Comparison with the odd bound of Thompson

* `thompson_odd_gt`: for every odd `d = 2k + 1 ≤ 2797` the bound `√(1.1916 d - 0.1227)` is larger
  than the bound `√(k (4 / 2.591046794)² + 1)` of `thm:numbers`. The difference of the radicands is
  `0.0689 - (16 / 2.591046794² - 2.3832) k`, affine and decreasing in `k`, and positive at
  `k = 1398`.
* `thompson_odd_gt_witness`: an object for the side condition `2k + 1 ≤ 2797`.
-/

namespace CommutingDilation

theorem thompson_odd_gt :
    ∀ k : ℕ, 2 * k + 1 ≤ 2797 →
      Real.sqrt (1.1916 * (2 * k + 1) - 0.1227) > Real.sqrt (k * (4 / 2.591046794) ^ 2 + 1) := by
  intro k hk
  have hk' : (k : ℝ) ≤ 1398 := by exact_mod_cast (by omega : k ≤ 1398)
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  apply Real.sqrt_lt_sqrt (by positivity)
  norm_num
  linarith

theorem thompson_odd_gt_witness : ∃ k : ℕ, ∃ (_ : 2 * k + 1 ≤ 2797), True :=
  ⟨0, by norm_num, trivial⟩

end CommutingDilation

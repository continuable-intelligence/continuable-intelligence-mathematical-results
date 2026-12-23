import G1Window.Partner
import G1AbsExact.Family.Lower

set_option autoImplicit false

/-!
# The window `N = 5` is feasible at every `κ ∈ [107/50, 73/34)`

The family certificate of the project of our note on `κ_abs(G₁) = 73/34` (copied modules
`G1AbsExact.Family.*`): with the law `1/κ = 34/73 + (12/7811) s`, `s ∈ (0, 1]`, the matrices
`Π(s) = Π₀ + s Π₁`, `X(s) = X₀ + s X₁` satisfy the strict LMI (7) with the margin `c s`
(`hS_family`), `X(s) ⪰ 0` (`hX_family`), and (9) for the 360 representatives of the sign pairs
(`hcert_family`, `hSpairF`). `pre_of_forms` turns this into the test for the symmetric parts with
(9) for all `6! = 720` permutations, and `windowTest_of_pre` normalizes `tr X = 1`.
The certificate was found by a floating-point solver, rounded to exact rationals and checked by the
kernel (`decide +kernel` on the fixed data, copied modules).
-/

namespace G1Window

open Matrix G1AbsStability

/-- **The window test `N = 5` of Kharitenko is feasible on `[107/50, 73/34)`.** -/
theorem windowTest_five {κ : ℝ} (h1 : 107 / 50 ≤ κ) (h2 : κ < 73 / 34) : WindowTest 5 κ := by
  have hκ0 : 0 < κ := by linarith
  set s : ℝ := (κ⁻¹ - 34 / 73) * (7811 / 12) with hs
  have hinv1 : κ⁻¹ ≤ 50 / 107 := by
    rw [inv_le_comm₀ hκ0 (by norm_num)]
    linarith [show ((50 / 107 : ℝ))⁻¹ = 107 / 50 by norm_num]
  have hinv2 : 34 / 73 < κ⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hκ0]
    linarith [show ((34 / 73 : ℝ))⁻¹ = 73 / 34 by norm_num]
  have hs0 : 0 < s := by rw [hs]; nlinarith
  have hs1 : s ≤ 1 := by rw [hs]; nlinarith
  have hlaw : κ⁻¹ = 34 / 73 + (12 / 7811) * s := by rw [hs]; ring
  have hc : (0 : ℝ) < G1AbsExact.Family.cQ := by
    have := of_decide_eq_true G1AbsExact.Family.cOK_true
    exact_mod_cast this
  exact windowTest_of_pre (pre_of_forms (M := 4)
    (G1AbsExact.Family.rc G1AbsExact.Family.pi0Q + s • G1AbsExact.Family.rc G1AbsExact.Family.pi1Q)
    (G1AbsExact.Family.rc G1AbsExact.Family.x0Q + s • G1AbsExact.Family.rc G1AbsExact.Family.x1Q)
    (mul_pos hc hs0) (G1AbsExact.Family.hS_family hlaw hs0.le hs1)
    (G1AbsExact.Family.hX_family hs0.le hs1) G1AbsExact.Family.FS G1AbsExact.Family.hSpairF
    (G1AbsExact.Family.hcert_family hs0.le hs1))

end G1Window

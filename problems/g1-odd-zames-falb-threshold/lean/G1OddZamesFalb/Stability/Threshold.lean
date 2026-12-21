import G1OddZamesFalb.Stability.Linear
import G1OddZamesFalb.Stability.Lower

set_option autoImplicit false

/-!
# `κ_abs^odd(G₁) = 37/17 > 73/34 ≥ κ_abs(G₁)`

* `oddRobustlyStable_iff`: for `κ > 0` the loop of `G₁` is robustly stable over the odd members of
  `Δ₁(0, κ)` exactly when `κ < 37/17` (`oddRobustlyStable`, `not_oddRobustlyStable`).
* `oddRobustlyStable_iff_test`: for `κ > 0` this robust stability holds exactly when the odd
  O'Shea-Zames-Falb test holds (`oddOZFTest_threshold`); at `G₁` the odd test is not conservative.
* `kappaAbsOdd_eq`: `κ_abs^odd(G₁) = 37/17`.
* `a2_prime`: `κ_abs^odd(G₁) = 37/17`, `73/34 < 37/17`, `κ_abs(G₁) ≤ 73/34` (our note on the
  absolute-stability interval of `G₁`), and for every `73/34 ≤ κ < 37/17` the loop is robustly
  stable over the odd members of `Δ₁(0, κ)` and not over all of them.
-/

namespace G1OddZamesFalb

open G1AbsStability

theorem oddRobustlyStable_iff {κ : ℝ} (hκ0 : 0 < κ) : OddRobustlyStable κ ↔ κ < 37 / 17 :=
  ⟨fun h => lt_of_not_ge fun hk => not_oddRobustlyStable hk h, oddRobustlyStable hκ0⟩

theorem oddRobustlyStable_iff_test {κ : ℝ} (hκ0 : 0 < κ) :
    OddRobustlyStable κ ↔ OddOZFTest ZamesFalbDiscrete.G1 κ := by
  rw [oddRobustlyStable_iff hκ0]
  exact ⟨oddOZFTest_threshold.1 κ hκ0,
    fun h => lt_of_not_ge fun hk => oddOZFTest_threshold.2 κ hk h⟩

theorem kappaAbsOdd_eq : kappaAbsOdd = 37 / 17 := by
  have e : {κ : ℝ | 0 < κ ∧ OddRobustlyStable κ} = Set.Ioo 0 (37 / 17) := by
    ext κ
    exact ⟨fun h => ⟨h.1, (oddRobustlyStable_iff h.1).1 h.2⟩,
      fun h => ⟨h.1, (oddRobustlyStable_iff h.1).2 h.2⟩⟩
  rw [kappaAbsOdd, e, csSup_Ioo (by norm_num)]

/-- `κ_abs^odd(G₁) = 37/17 > 73/34 ≥ κ_abs(G₁)`, and on `[73/34, 37/17)` the loop is
robustly stable over the odd members of `Δ₁(0, κ)` and not over all members. -/
theorem a2_prime :
    kappaAbsOdd = 37 / 17 ∧ (73 / 34 : ℝ) < 37 / 17 ∧ kappaAbs ≤ 73 / 34 ∧
      ∀ κ : ℝ, 73 / 34 ≤ κ → κ < 37 / 17 → OddRobustlyStable κ ∧ ¬ RobustlyStable κ :=
  ⟨kappaAbsOdd_eq, by norm_num, kappaAbs_le, fun _ hk hk' =>
    ⟨oddRobustlyStable (lt_of_lt_of_le (by norm_num) hk) hk', not_robustlyStable hk⟩⟩

end G1OddZamesFalb

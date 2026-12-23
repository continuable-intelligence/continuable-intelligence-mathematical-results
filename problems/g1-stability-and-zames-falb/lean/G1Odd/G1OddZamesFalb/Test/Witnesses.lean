import G1OddZamesFalb.Dc

set_option autoImplicit false

/-!
# Witnesses for the odd test

The witnesses of the frequency-domain side of `Statement` (they were the sanity lemmas of the
threshold of the test, `oddOZFTest_threshold`).

* `isOddMultiplier_zero`, `multiplierResponse_zero`: the zero sequence (`M = 1`) is an odd
  multiplier with transfer function `1`.
* `isOddMultiplier_oneTap`: `h = -a δ₁` (`M = 1 + a e^{-iω}`) is an odd multiplier for every
  `|a| ≤ 1`, of either sign; for `a > 0` it is not in the monotone class (`h₁ < 0`).
* `isOddMultiplier_of_isMultiplier`: every multiplier of the monotone class is odd
  (`M ⊆ M_odd`), so the odd test is implied by the monotone one.
* `oddOZFTest_zero_plant`: the test is satisfiable (the zero plant at `κ = 2`, `M = 1`).
* `not_oddOZFTest_zero_plant_neg`: the test is not satisfied for trivial reasons (the zero plant at
  `κ = -2` fails it at `ω = 0`).
* `zero_mem_Icc`: the frequency range `[0, 2π]` under the existential of `OddOZFTest` is
  inhabited.
* `threshold_witness`: the slope ranges `0 < κ < 37/17` and `κ ≥ 37/17` of
  `oddOZFTest_threshold` are inhabited, by `κ = 2` and `κ = 37/17`.
-/

namespace G1OddZamesFalb

open Complex

theorem isOddMultiplier_zero : ZamesFalbFrequencies.IsOddMultiplier 0 :=
  ⟨rfl, by simp [summable_zero], by simp⟩

theorem multiplierResponse_zero (ω : ℝ) : ZamesFalbFrequencies.multiplierResponse 0 ω = 1 := by
  simp [ZamesFalbFrequencies.multiplierResponse]

/-- The one-tap sequence `h = -a δ₁`, with transfer function `M = 1 + a e^{-iω}`. -/
def oneTap (a : ℝ) : ℤ → ℝ := fun j => if j = 1 then -a else 0

theorem isOddMultiplier_oneTap {a : ℝ} (ha : |a| ≤ 1) :
    ZamesFalbFrequencies.IsOddMultiplier (oneTap a) := by
  refine ⟨by simp [oneTap], ?_, ?_⟩
  · exact summable_of_ne_finset_zero (s := {1}) fun j hj => by
      simp only [Finset.mem_singleton] at hj
      simp [oneTap, hj]
  · rw [tsum_eq_single 1 fun j hj => by simp [oneTap, hj]]
    simpa [oneTap] using ha

theorem isOddMultiplier_of_isMultiplier {h : ℤ → ℝ}
    (hh : ZamesFalbFrequencies.IsMultiplier h) : ZamesFalbFrequencies.IsOddMultiplier h := by
  obtain ⟨h0, hnn, hs, hle⟩ := hh
  have e : (fun i => |h i|) = h := funext fun i => abs_of_nonneg (hnn i)
  refine ⟨h0, ?_, ?_⟩
  · rw [e]
    exact hs
  · rw [e]
    exact hle

/-- The zero plant passes the odd test at `κ = 2` with `M = 1`. -/
theorem oddOZFTest_zero_plant : OddOZFTest (fun _ => 0) 2 := by
  refine ⟨0, isOddMultiplier_zero, fun ω _ => ?_⟩
  rw [multiplierResponse_zero]
  norm_num

/-- The zero plant fails the odd test at `κ = -2`. -/
theorem not_oddOZFTest_zero_plant_neg : ¬ OddOZFTest (fun _ => 0) (-2) :=
  not_oddOZFTest_of_dc (by norm_num)

theorem zero_mem_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
  ⟨le_rfl, by positivity⟩

/-- Both slope ranges of `oddOZFTest_threshold` are inhabited. -/
theorem threshold_witness :
    (∃ κ : ℝ, ∃ (_ : 0 < κ), ∃ (_ : κ < 37 / 17), True) ∧
      ∃ κ : ℝ, ∃ (_ : 37 / 17 ≤ κ), True :=
  ⟨⟨2, by norm_num, by norm_num, trivial⟩, ⟨37 / 17, le_rfl, trivial⟩⟩

end G1OddZamesFalb

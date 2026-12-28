import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A Padé bound for the logarithm and the mode gain of a flat density

For `x > 1` put `Λ(x) = (5x/18) log ((x + 1)/(x - 1))`.

* `log_one_add_le_pade`: `log (1 + u) ≤ u (6 + u)/(6 + 4u)` for `u ≥ 0`;
* `flatModeGain_lt_one`: `Λ(x) < 1` for every `x ≥ 13/10`.
-/

open Set Real

namespace LiebThirringSum

/-- The function `Λ(x) = (5x/18) log ((x + 1)/(x - 1))`. -/
noncomputable def flatModeGain (x : ℝ) : ℝ := 5 * x / 18 * Real.log ((x + 1) / (x - 1))

/-- The Padé bound `log (1 + u) ≤ u (6 + u)/(6 + 4u)` for `u ≥ 0`. -/
theorem log_one_add_le_pade {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u * (6 + u) / (6 + 4 * u) := by
  let g : ℝ → ℝ := fun v ↦ v * (6 + v) / (6 + 4 * v) - Real.log (1 + v)
  have hg : ∀ v, 0 ≤ v → HasDerivAt g (4 * v ^ 3 / ((6 + 4 * v) ^ 2 * (1 + v))) v := by
    intro v hv
    have h1 : HasDerivAt (fun y : ℝ ↦ y * (6 + y)) (1 * (6 + v) + v * 1) v :=
      (hasDerivAt_id' v).mul ((hasDerivAt_id' v).const_add 6)
    have h2 : HasDerivAt (fun y : ℝ ↦ 6 + 4 * y) (4 * 1) v :=
      ((hasDerivAt_id' v).const_mul 4).const_add 6
    have h6 : (6 + 4 * v) ≠ 0 := by positivity
    have h7 : (1 + v) ≠ 0 := by positivity
    have h3 := h1.div h2 h6
    have h4 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + v)) v := by
      have h5 := ((hasDerivAt_id' v).const_add 1).log h7
      simpa using h5
    refine (h3.sub h4).congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun v hv ↦ (hg v hv).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun v hv ↦ (hg v (le_of_lt hv)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro v hv
      rw [(hg v (le_of_lt hv)).deriv]
      have hv' : (0 : ℝ) < v := hv
      positivity
  have h0 : g 0 = 0 := by simp [g]
  have hle := hmono (mem_Ici.mpr le_rfl) hu hu
  rw [h0] at hle
  simp only [g] at hle
  linarith

/-- `Λ(x) < 1` for every `x ≥ 13/10`. -/
theorem flatModeGain_lt_one {x : ℝ} (hx : 13 / 10 ≤ x) : flatModeGain x < 1 := by
  have hx1 : 0 < x - 1 := by linarith
  have hx1' : x - 1 ≠ 0 := ne_of_gt hx1
  have h3 : 3 * x + 1 ≠ 0 := by positivity
  have hu : (0 : ℝ) ≤ 2 / (x - 1) := by positivity
  have e : (x + 1) / (x - 1) = 1 + 2 / (x - 1) := by
    field_simp
    ring
  have hl := log_one_add_le_pade hu
  have hpade : 2 / (x - 1) * (6 + 2 / (x - 1)) / (6 + 4 * (2 / (x - 1)))
      = 2 * (3 * x - 2) / ((x - 1) * (3 * x + 1)) := by
    have h8 : 6 * (x - 1) + 8 ≠ 0 := by positivity
    field_simp
    ring
  rw [hpade] at hl
  unfold flatModeGain
  rw [e]
  have hpos : 0 ≤ 5 * x / 18 := by positivity
  have hden : 0 < 9 * ((x - 1) * (3 * x + 1)) := by positivity
  have hrw : 5 * x / 18 * (2 * (3 * x - 2) / ((x - 1) * (3 * x + 1)))
      = 5 * x * (3 * x - 2) / (9 * ((x - 1) * (3 * x + 1))) := by
    field_simp
    ring
  calc 5 * x / 18 * Real.log (1 + 2 / (x - 1))
      ≤ 5 * x / 18 * (2 * (3 * x - 2) / ((x - 1) * (3 * x + 1))) :=
        mul_le_mul_of_nonneg_left hl hpos
    _ = 5 * x * (3 * x - 2) / (9 * ((x - 1) * (3 * x + 1))) := hrw
    _ < 1 := by
      rw [div_lt_one hden]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx)]

end LiebThirringSum

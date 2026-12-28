import LiebThirringSum.TwoLevelDensity

/-!
# The chord price of a partition and the tangent law of `u³/v²`

* `tangent_le_cube_div_sq`: `3 l² u - 2 l³ v ≤ u³/v²` for `0 ≤ u`, `0 < v`, `0 ≤ l`, because
  `u³ - (3 l² u - 2 l³ v) v² = (u - l v)² (u + 2 l v)`;
* `tangent_cube_div_sq_self`: equality at `l = u/v`, so `u³/v²` is the largest of these
  affine functions of `(u, v)` and its maximum over a box is taken at a vertex;
* `partition_chord_price`: for a continuously differentiable `1`-periodic partition
  `w₁² + w₂² = 1` and the extreme values `μ ≤ |w₁| ≤ M` on a period,
  `8 (1 - M μ - √(1 - M²) √(1 - μ²)) ≤ ∫₀¹ (w₁'² + w₂'²)`: the squared chord between the two
  extreme points of the circle-valued `(w₁, w₂)`, paid on both arcs of the period.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- `3 l² u - 2 l³ v ≤ u³/v²` for `0 ≤ u`, `0 < v`, `0 ≤ l`. -/
theorem tangent_le_cube_div_sq {u v l : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (hl : 0 ≤ l) :
    3 * l ^ 2 * u - 2 * l ^ 3 * v ≤ u ^ 3 / v ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have h : 0 ≤ (u - l * v) ^ 2 * (u + 2 * l * v) := by positivity
  nlinarith [h]

/-- Equality in `tangent_le_cube_div_sq` at `l = u/v`. -/
theorem tangent_cube_div_sq_self (u : ℝ) {v : ℝ} (hv : 0 < v) :
    3 * (u / v) ^ 2 * u - 2 * (u / v) ^ 3 * v = u ^ 3 / v ^ 2 := by
  field_simp
  ring

/-- The chord price of a partition: `8 (1 - M μ - √(1 - M²) √(1 - μ²)) ≤ ∫₀¹ (w₁'² + w₂'²)`
with `M`, `μ` the largest and the smallest value of `|w₁|` on a period. -/
theorem partition_chord_price {w₁ w₂ : ℝ → ℝ} (hw₁ : ContDiff ℝ 1 w₁) (hw₂ : ContDiff ℝ 1 w₂)
    (hp₁ : Function.Periodic w₁ 1) (hp₂ : Function.Periodic w₂ 1)
    (hpart : ∀ x, w₁ x ^ 2 + w₂ x ^ 2 = 1) :
    ∃ M μ : ℝ, 0 ≤ μ ∧ μ ≤ M ∧ M ≤ 1 ∧ (∀ x ∈ Icc (0 : ℝ) 1, μ ≤ |w₁ x| ∧ |w₁ x| ≤ M) ∧
      8 * (1 - M * μ - Real.sqrt (1 - M ^ 2) * Real.sqrt (1 - μ ^ 2))
        ≤ ∫ t in (0 : ℝ)..1, (deriv w₁ t ^ 2 + deriv w₂ t ^ 2) := by
  have hcont : Continuous fun x ↦ |w₁ x| := hw₁.continuous.abs
  obtain ⟨a, ha, hamax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hcont.continuousOn
  obtain ⟨b, hb, hbmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hcont.continuousOn
  have hmax : ∀ x ∈ Icc (0 : ℝ) 1, |w₁ x| ≤ |w₁ a| := fun x hx ↦ isMaxOn_iff.1 hamax x hx
  have hmin : ∀ x ∈ Icc (0 : ℝ) 1, |w₁ b| ≤ |w₁ x| := fun x hx ↦ isMinOn_iff.1 hbmin x hx
  have hM1 : |w₁ a| ≤ 1 := by
    have h : w₁ a ^ 2 ≤ 1 := by nlinarith [sq_nonneg (w₂ a), hpart a]
    exact (sq_le_one_iff_abs_le_one _).mp h
  have hvar : ∀ {w : ℝ → ℝ}, ContDiff ℝ 1 w → Function.Periodic w 1 →
      4 * (w a - w b) ^ 2 ≤ ∫ t in (0 : ℝ)..1, deriv w t ^ 2 := by
    intro w hw hp
    rcases le_total a b with hab | hba
    · have h := periodic_variation hw hp hab (by linarith [ha.1, hb.2])
      rw [show (w a - w b) ^ 2 = (w b - w a) ^ 2 by ring]
      exact h
    · exact periodic_variation hw hp hba (by linarith [hb.1, ha.2])
  have h1 := hvar hw₁ hp₁
  have h2 := hvar hw₂ hp₂
  have hsum : ∫ t in (0 : ℝ)..1, (deriv w₁ t ^ 2 + deriv w₂ t ^ 2)
      = (∫ t in (0 : ℝ)..1, deriv w₁ t ^ 2) + ∫ t in (0 : ℝ)..1, deriv w₂ t ^ 2 := by
    obtain ⟨_, hc₁⟩ := contDiff_one_iff_deriv.mp hw₁
    obtain ⟨_, hc₂⟩ := contDiff_one_iff_deriv.mp hw₂
    exact intervalIntegral.integral_add ((hc₁.pow 2).intervalIntegrable _ _)
      ((hc₂.pow 2).intervalIntegrable _ _)
  have hqa : Real.sqrt (1 - |w₁ a| ^ 2) = |w₂ a| := by
    rw [sq_abs, show 1 - w₁ a ^ 2 = w₂ a ^ 2 by linarith [hpart a], Real.sqrt_sq_eq_abs]
  have hpb : Real.sqrt (1 - |w₁ b| ^ 2) = |w₂ b| := by
    rw [sq_abs, show 1 - w₁ b ^ 2 = w₂ b ^ 2 by linarith [hpart b], Real.sqrt_sq_eq_abs]
  refine ⟨|w₁ a|, |w₁ b|, abs_nonneg _, hmin a ha, hM1, fun x hx ↦ ⟨hmin x hx, hmax x hx⟩, ?_⟩
  rw [hqa, hpb, hsum]
  have c1 : w₁ a * w₁ b ≤ |w₁ a| * |w₁ b| := by
    rw [← abs_mul]
    exact le_abs_self _
  have c2 : w₂ a * w₂ b ≤ |w₂ a| * |w₂ b| := by
    rw [← abs_mul]
    exact le_abs_self _
  nlinarith [hpart a, hpart b, h1, h2, c1, c2]

end LiebThirringSum

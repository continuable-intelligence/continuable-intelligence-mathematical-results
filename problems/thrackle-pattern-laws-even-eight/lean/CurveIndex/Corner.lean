import CurveIndex.Jump

/-!
# Small circles about a corner

A `C¹` arc `α` that reaches a point `y` at its end `t = 1`, and only there, with `α'(1) ≠ 0`, meets
every small circle `{z : ‖z - y‖ = r}` exactly once, at a parameter `t ∈ (0, 1)`, and transversally:
the circle's tangent at the meeting point is `i (α t - y)`, and `cross α'(t) (i (α t - y)) = ⟪α t -
y, α'(t)⟫ < 0` (the arc enters the disc). This is what `ind_sub_eq_sum` needs along arcs of the
circle `φ ↦ y + r e^{iφ}` at a corner of Definition 2.4 (Filkovic), and the same circle parameter
orders the leg ends at the corner.
-/

namespace CurveIndex

open Set Complex Filter Topology
open scoped Real ComplexConjugate InnerProductSpace

noncomputable section

/-- The real inner product of `w` and `z` is the cross product of `z` with `i w`. -/
theorem inner_eq_cross_I (w z : ℂ) : ⟪w, z⟫_ℝ = cross z (I * w) := by
  rw [Complex.inner]
  simp only [cross, mul_re, mul_im, conj_re, conj_im, I_re, I_im]
  ring

/-- **The arc enters every small circle about its end once, transversally.** -/
theorem exists_circle_once {α : ℝ → ℂ} (hα : ContDiff ℝ 1 α) {y : ℂ} (hend : α 1 = y)
    (hmiss : ∀ t ∈ Ico (0 : ℝ) 1, α t ≠ y) (hreg : deriv α 1 ≠ 0) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∃ t ∈ Ioo (0 : ℝ) 1, ‖α t - y‖ = r ∧
      (∀ t' ∈ Icc (0 : ℝ) 1, ‖α t' - y‖ = r → t' = t) ∧
      cross (deriv α t) (I * (α t - y)) < 0 := by
  set w := deriv α 1 with hwdef
  set a := ‖w‖ with hadef
  have ha : 0 < a := norm_pos_iff.2 hreg
  have hκ0 : 0 < a / 4 := by positivity
  have hdiff : Differentiable ℝ α := hα.differentiable one_ne_zero
  have hd1 : HasDerivAt α w 1 := (hdiff 1).hasDerivAt
  obtain ⟨η₁, hη₁, hest⟩ := exists_deriv_bound hd1 hκ0
  obtain ⟨η₂, hη₂, hcont⟩ := Metric.continuous_iff.1 (hα.continuous_deriv le_rfl) 1 (a / 4) hκ0
  set η := min (min η₁ η₂) (1 / 2) with hηdef
  have hη : 0 < η := lt_min (lt_min hη₁ hη₂) (by norm_num)
  have hη1 : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hηh : η ≤ 1 / 2 := min_le_right _ _
  -- the inner product is negative on `(1 - η, 1)`
  have hneg : ∀ t ∈ Ioo (1 - η) 1, ⟪α t - y, deriv α t⟫_ℝ < 0 := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    set d := t - 1 with hddef
    have hd0 : d < 0 := by linarith
    have habs : |d| = -d := abs_of_neg hd0
    have hdη : |d| < η₁ := by rw [habs]; linarith
    set E₁ := α t - α 1 - d • w with hE₁
    set E₂ := deriv α t - w with hE₂
    have hb₁ : ‖E₁‖ ≤ a / 4 * |d| := hest t hdη
    have hb₂ : ‖E₂‖ ≤ a / 4 := by
      have := hcont t (by rw [Real.dist_eq, ← hddef, habs]; linarith)
      rw [dist_eq_norm] at this; exact this.le
    have hsplit : α t - y = d • w + E₁ := by rw [hE₁, ← hend]; abel
    have hsplit2 : deriv α t = w + E₂ := by rw [hE₂]; abel
    clear_value E₁ E₂
    rw [hsplit, hsplit2, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    have i1 := abs_real_inner_le_norm w E₂
    have i2 := abs_real_inner_le_norm E₁ w
    have i3 := abs_real_inner_le_norm E₁ E₂
    have j1 : ‖w‖ * ‖E₂‖ ≤ a * (a / 4) := mul_le_mul_of_nonneg_left hb₂ ha.le
    have j2 : ‖E₁‖ * ‖w‖ ≤ a / 4 * |d| * a := mul_le_mul_of_nonneg_right hb₁ ha.le
    have j3 : ‖E₁‖ * ‖E₂‖ ≤ a / 4 * |d| * (a / 4) :=
      mul_le_mul hb₁ hb₂ (norm_nonneg _) (by positivity)
    have k1 : d * ⟪w, E₂⟫_ℝ ≤ |d| * (a * (a / 4)) := by
      have := mul_le_mul_of_nonneg_left (i1.trans j1) (abs_nonneg d)
      have h' := neg_abs_le (⟪w, E₂⟫_ℝ)
      nlinarith [abs_nonneg d]
    have k2 := (le_abs_self _).trans (i2.trans j2)
    have k3 := (le_abs_self _).trans (i3.trans j3)
    have hsq : d * a ^ 2 = -(|d| * a ^ 2) := by rw [habs]; ring
    have hpos : 0 < |d| * a ^ 2 := mul_pos (abs_pos.2 hd0.ne) (by positivity)
    nlinarith
  -- strict monotonicity of the squared distance on `[1 - η, 1]`
  set f : ℝ → ℝ := fun t => ‖α t - y‖ ^ 2 with hfdef
  have hfd : ∀ t, HasDerivAt f (2 * ⟪α t - y, deriv α t⟫_ℝ) t := fun t =>
    ((hdiff t).hasDerivAt.sub_const y).norm_sq
  have hfc : Continuous f := (hα.continuous.sub continuous_const).norm.pow 2
  have hanti : StrictAntiOn f (Icc (1 - η) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hfc.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hfd t).deriv]
    linarith [hneg t ht]
  -- the far part
  have hgc : Continuous fun t => ‖α t - y‖ := (hα.continuous.sub continuous_const).norm
  obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (show (0 : ℝ) ≤ 1 - η by linarith)) (hgc.continuousOn (s := Icc 0 (1 - η)))
  have hm : 0 < ‖α tm - y‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 (hmiss tm ⟨htm.1, by linarith [htm.2]⟩))
  refine ⟨‖α tm - y‖, hm, fun r hr => ?_⟩
  obtain ⟨hr0, hrm⟩ := hr
  have hfar : ∀ t ∈ Icc (0 : ℝ) (1 - η), r < ‖α t - y‖ := fun t ht => hrm.trans_le (hmin ht)
  -- existence by the intermediate value theorem
  have hIVT := intermediate_value_Icc' (show 1 - η ≤ 1 by linarith) (hgc.continuousOn)
  have hr' : r ∈ Icc ‖α 1 - y‖ ‖α (1 - η) - y‖ := by
    rw [hend, sub_self, norm_zero]
    exact ⟨hr0.le, (hfar (1 - η) ⟨by linarith, le_rfl⟩).le⟩
  obtain ⟨t, ht, htr⟩ := hIVT hr'
  dsimp only at htr
  have ht1 : t ≠ 1 := by
    rintro rfl; rw [hend, sub_self, norm_zero] at htr; linarith
  have ht0 : t ≠ 1 - η := by
    rintro rfl; linarith [hfar (1 - η) ⟨by linarith, le_rfl⟩]
  have htI : t ∈ Ioo (1 - η) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
  refine ⟨t, ⟨by linarith [htI.1], htI.2⟩, htr, fun t' ht' ht'r => ?_, ?_⟩
  · rcases le_or_gt t' (1 - η) with h | h
    · linarith [hfar t' ⟨ht'.1, h⟩]
    · refine hanti.injOn ⟨h.le, ht'.2⟩ ht ?_
      simp only [hfdef, ht'r, htr]
  · rw [← inner_eq_cross_I]; exact hneg t htI

end

end CurveIndex

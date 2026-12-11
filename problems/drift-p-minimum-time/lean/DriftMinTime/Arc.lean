import Mathlib

set_option autoImplicit false

/-!
# The angle between the endpoints of a curve on the unit sphere is at most its length

For a curve `X` on the unit sphere of a real inner product space with right derivatives of norm at
most `ρ` on `[a, b)`, `angle (X a) (X b) ≤ ρ (b - a)`. The proof compares the angle with the chord
near every point (`‖x - y‖ = 2 sin (angle x y / 2)`) and closes with the triangle inequality for
angles and the fencing theorem `image_le_of_liminf_slope_right_le_deriv_boundary`.
-/

namespace DriftMinTime

open Set Real InnerProductGeometry Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The chord of two unit vectors. -/
theorem norm_sub_eq_two_mul_sin {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ = 2 * Real.sin (angle x y / 2) := by
  have hlaw := norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle x y
  rw [hx, hy] at hlaw
  have hc2 := Real.cos_two_mul (angle x y / 2)
  have hsc := Real.sin_sq_add_cos_sq (angle x y / 2)
  rw [show 2 * (angle x y / 2) = angle x y by ring] at hc2
  have hs : 0 ≤ Real.sin (angle x y / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [angle_nonneg x y])
      (by linarith [angle_le_pi x y, Real.pi_pos])
  have hsq : ‖x - y‖ ^ 2 = (2 * Real.sin (angle x y / 2)) ^ 2 := by
    rw [sq, hlaw]; nlinarith
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- Jordan's inequality for the chord: `angle x y ≤ (π / 2) ‖x - y‖`. -/
theorem angle_le_pi_div_two_mul_norm_sub {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y ≤ π / 2 * ‖x - y‖ := by
  rw [norm_sub_eq_two_mul_sin hx hy]
  have h := Real.mul_le_sin (x := angle x y / 2) (by linarith [angle_nonneg x y])
    (by linarith [angle_le_pi x y])
  have hpi := Real.pi_pos
  have e : 2 / π * (angle x y / 2) * π = angle x y := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right h hpi.le]

/-- The cubic lower bound for the chord: `angle x y - angle x y ^ 3 / 24 ≤ ‖x - y‖`. -/
theorem angle_sub_cube_le_norm_sub {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y - angle x y ^ 3 / 24 ≤ ‖x - y‖ := by
  rw [norm_sub_eq_two_mul_sin hx hy]
  rcases (angle_nonneg x y).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · have h := Real.sin_gt_sub_cube (x := angle x y / 2) (by linarith)
    nlinarith

/-- The length bound on `[a, x]` for every `x ∈ [a, b]`. -/
theorem angle_le_of_speed {X X' : ℝ → E} {a b ρ : ℝ}
    (hcont : ContinuousOn X (Icc a b)) (hunit : ∀ s ∈ Icc a b, ‖X s‖ = 1)
    (hder : ∀ s ∈ Ico a b, HasDerivWithinAt X (X' s) (Ici s) s)
    (hbound : ∀ s ∈ Ico a b, ‖X' s‖ ≤ ρ) :
    ∀ x ∈ Icc a b, angle (X a) (X x) ≤ ρ * (x - a) := by
  intro x₀ hx₀
  have hab : a ≤ b := hx₀.1.trans hx₀.2
  have hXa : X a ≠ 0 := by
    intro h; have := hunit a ⟨le_rfl, hab⟩; rw [h, norm_zero] at this; exact zero_ne_one this
  refine image_le_of_liminf_slope_right_le_deriv_boundary (f := fun s => angle (X a) (X s))
    (B := fun s => ρ * (s - a)) (B' := fun _ => ρ) ?_ ?_ ?_ ?_ ?_ hx₀
  · intro s hs
    have hXs : X s ≠ 0 := by
      intro h; have := hunit s hs; rw [h, norm_zero] at this; exact zero_ne_one this
    exact ContinuousAt.comp_continuousWithinAt (g := fun y : E × E => angle y.1 y.2)
      (f := fun t => (X a, X t)) (continuousAt_angle (x := (X a, X s)) hXa hXs)
      ((continuousWithinAt_const (b := X a)).prodMk (hcont s hs))
  · simp [angle_self hXa]
  · exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  · intro x _
    have := ((hasDerivAt_id x).sub_const a).const_mul ρ
    simpa using this.hasDerivWithinAt
  · intro x hx r hr
    have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hbound x hx)
    set c := (r + ρ) / 2 with hc_def
    have hc : ‖X' x‖ < c := by have := hbound x hx; rw [hc_def]; linarith
    have h1 : ∀ᶠ z in 𝓝[>] x, ‖z - x‖⁻¹ * ‖X z - X x‖ < c :=
      nhdsWithin_mono _ Ioi_subset_Ici_self ((hder x hx).limsup_norm_slope_le hc)
    set C := π / 2 * c with hC_def
    have hc0 : 0 ≤ c := by rw [hc_def]; linarith
    have hC0 : 0 ≤ C := by rw [hC_def]; have := Real.pi_pos; positivity
    set δ := min 1 ((r - ρ) / (C ^ 3 + 1)) with hδ_def
    have hδ0 : 0 < δ := lt_min one_pos (div_pos (by linarith) (by positivity))
    have h2 : Ioo x (min b (x + δ)) ∈ 𝓝[>] x :=
      Ioo_mem_nhdsGT (lt_min hx.2 (by linarith))
    refine Filter.Eventually.frequently ?_
    filter_upwards [h1, h2] with z hz1 hz2
    have hw : 0 < z - x := by linarith [hz2.1]
    have hzb : z ≤ b := hz2.2.le.trans (min_le_left _ _)
    have hwδ : z - x < δ := by linarith [hz2.2.trans_le (min_le_right _ _)]
    have hw1 : z - x < 1 := hwδ.trans_le (min_le_left _ _)
    have hw2 : z - x < (r - ρ) / (C ^ 3 + 1) := hwδ.trans_le (min_le_right _ _)
    have hw3 : C ^ 3 * (z - x) < r - ρ := by
      rw [lt_div_iff₀ (by positivity)] at hw2; nlinarith [pow_nonneg hC0 3]
    have hXx := hunit x ⟨hx.1, hx.2.le⟩
    have hXz := hunit z ⟨by linarith [hx.1], hzb⟩
    rw [Real.norm_of_nonneg hw.le] at hz1
    have hchord : ‖X x - X z‖ < c * (z - x) := by
      rw [norm_sub_rev]; rw [inv_mul_lt_iff₀ hw] at hz1; linarith
    set α := angle (X x) (X z) with hα_def
    have hα0 : 0 ≤ α := angle_nonneg _ _
    have hαC : α ≤ C * (z - x) := by
      have := angle_le_pi_div_two_mul_norm_sub hXx hXz
      rw [hC_def]; nlinarith [Real.pi_pos]
    have hα3 : α ^ 3 ≤ (C * (z - x)) ^ 3 := pow_le_pow_left₀ hα0 hαC 3
    have hcube := angle_sub_cube_le_norm_sub hXx hXz
    have hkey : α < r * (z - x) := by
      have e1 : (C * (z - x)) ^ 3 = (z - x) ^ 2 * (C ^ 3 * (z - x)) := by ring
      have e2 : (z - x) ^ 2 * (C ^ 3 * (z - x)) ≤ (z - x) * (r - ρ) := by
        have : (z - x) ^ 2 ≤ z - x := by nlinarith
        nlinarith [pow_nonneg hC0 3, sq_nonneg (z - x)]
      have : c * (z - x) + (z - x) * (r - ρ) / 24 ≤ r * (z - x) := by
        rw [hc_def]; nlinarith
      linarith
    have htri := angle_le_angle_add_angle (X a) (X x) (X z)
    rw [slope_def_field, div_lt_iff₀ hw]
    linarith

end DriftMinTime

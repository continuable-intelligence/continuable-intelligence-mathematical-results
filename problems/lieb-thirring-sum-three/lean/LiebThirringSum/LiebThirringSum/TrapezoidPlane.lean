import LiebThirringSum.CompensatedBathtub
import LiebThirringSum.LatticeHolder
import LiebThirringSum.HeightLineCover

/-!
# The whole trapezoid plane

Every member `φ_{A,a}(y) = √A min(1, t/a, (1 - t)/a)`, `t = fract y`, of the trapezoid family
with `A ≥ 0` and `0 < a ≤ 1/2` satisfies `JointLattice`. With `p = 1 - 4a/3`, `q = 1 - 20a/13`,
`r = 1 - 8a/5` one has `N = A p`, `X = A^{5/3} q` and `∫₀¹ (φ²)² = A² r`.

* The profile member `g = φ_{1,a}` is the clipped distance to the integers,
  `g(y) = min(1, dist(y, ℤ)/a)`, hence `(1/a)`-Lipschitz; on `(0, a)`, `(a, 1 - a)`, `(1 - a, 1)`
  its derivative is `1/a`, `0`, `-1/a`, and `∫₀¹ g'² H(g) = (2/a) ∫₀¹ H`.
* For `A ≥ τ` the compensated bathtub with the weight `g`: `∫ g² φ² = A r`, `∫ g² = p`,
  `∫ (g'² φ² + g g' (φ²)') = 2A/a`, `∫ (1 - g²) ((√φ²)')² = 4A/(3a)`; the cover holds when
  `2 p² ≤ a τ² (π² r³ - K₃^cl q³)`.
* For `0 ≤ A ≤ τ` the stationary level; with `G = K₃^cl q³ - π² p⁵` and
  `Q(A) = π² (p³/2 + 3A p⁴/2) - G A²` one has `τ Q(A) = (τ - A) Q(0) + A Q(τ) + G A τ (τ - A)`,
  so the condition at `A = τ` suffices.
* With `τ = 1/a` both conditions are polynomials in `a`, linear in `π²` and `K₃^cl`; on
  `[0, 1/7]` they hold by Bernstein sums with positive coefficients. On `[1/7, 1/2]` the member
  lies outside the residual class: `K₃^cl q³ ≤ 9 p r²` (the Hölder cover).
-/

open MeasureTheory Set Real Filter Topology

namespace LiebThirringSum

/-- The trapezoid family is `√A` times its profile member. -/
theorem trapPhi_eq_sqrt_mul (A a y : ℝ) : trapPhi A a y = √A * trapPhi 1 a y := by
  simp only [trapPhi, Real.sqrt_one, one_mul]

/-- The distance from `y` to the integers is `min (fract y) (1 - fract y)`. -/
theorem infDist_int_eq (y : ℝ) :
    Metric.infDist y (range ((↑) : ℤ → ℝ)) = min (Int.fract y) (1 - Int.fract y) := by
  have hne : (range ((↑) : ℤ → ℝ)).Nonempty := ⟨0, 0, Int.cast_zero⟩
  have hfl := Int.floor_add_fract y
  have h0 := Int.fract_nonneg y
  have h1 := Int.fract_lt_one y
  apply le_antisymm
  · apply le_min
    · have h := Metric.infDist_le_dist_of_mem (x := y) (mem_range_self (f := ((↑) : ℤ → ℝ)) ⌊y⌋)
      have e : dist y ((⌊y⌋ : ℤ) : ℝ) = Int.fract y := by
        rw [Real.dist_eq, Int.self_sub_floor, abs_of_nonneg h0]
      linarith
    · have h := Metric.infDist_le_dist_of_mem (x := y)
        (mem_range_self (f := ((↑) : ℤ → ℝ)) (⌊y⌋ + 1))
      have e : dist y ((⌊y⌋ + 1 : ℤ) : ℝ) = 1 - Int.fract y := by
        rw [Real.dist_eq, Int.cast_add, Int.cast_one, abs_of_nonpos (by linarith)]
        linarith
      linarith
  · rw [Metric.le_infDist hne]
    rintro _ ⟨k, rfl⟩
    rw [Real.dist_eq]
    rcases le_or_gt k ⌊y⌋ with h | h
    · have hk : (k : ℝ) ≤ ⌊y⌋ := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      exact (min_le_left _ _).trans (by linarith)
    · have h' : ⌊y⌋ + 1 ≤ k := h
      have hk : (⌊y⌋ : ℝ) + 1 ≤ k := by exact_mod_cast h'
      rw [abs_of_nonpos (by linarith)]
      exact (min_le_right _ _).trans (by linarith)

/-- The profile member is the clipped distance to the integers. -/
theorem trapPhi_one_eq_clip {a : ℝ} (ha : 0 < a) (y : ℝ) :
    trapPhi 1 a y = min 1 (Metric.infDist y (range ((↑) : ℤ → ℝ)) / a) := by
  rw [trapPhi, Real.sqrt_one, one_mul, trapProfile, min_div_div_right ha.le, infDist_int_eq]

theorem trapPhi_one_nonneg {a : ℝ} (ha : 0 < a) (y : ℝ) : 0 ≤ trapPhi 1 a y := by
  rw [trapPhi_one_eq_clip ha]
  exact le_min zero_le_one (div_nonneg Metric.infDist_nonneg ha.le)

theorem trapPhi_one_le_one {a : ℝ} (ha : 0 < a) (y : ℝ) : trapPhi 1 a y ≤ 1 := by
  rw [trapPhi_one_eq_clip ha]
  exact min_le_left _ _

/-- The profile member is `(1/a)`-Lipschitz. -/
theorem trapPhi_one_lipschitz {a : ℝ} (ha : 0 < a) :
    LipschitzWith (Real.toNNReal a⁻¹) (trapPhi 1 a) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, trapPhi_one_eq_clip ha, trapPhi_one_eq_clip ha,
    Real.coe_toNNReal', max_eq_left (inv_nonneg.2 ha.le)]
  have h1 := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := range ((↑) : ℤ → ℝ))
  have h2 := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := range ((↑) : ℤ → ℝ))
  rw [Real.dist_eq] at h1 h2
  rw [abs_sub_comm y x] at h2
  have hd : |Metric.infDist x (range ((↑) : ℤ → ℝ)) - Metric.infDist y (range ((↑) : ℤ → ℝ))|
      ≤ |x - y| := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  calc |min 1 (Metric.infDist x (range ((↑) : ℤ → ℝ)) / a)
        - min 1 (Metric.infDist y (range ((↑) : ℤ → ℝ)) / a)|
      ≤ max |1 - 1| |Metric.infDist x (range ((↑) : ℤ → ℝ)) / a
          - Metric.infDist y (range ((↑) : ℤ → ℝ)) / a| := abs_min_sub_min_le_max _ _ _ _
    _ = a⁻¹ * |Metric.infDist x (range ((↑) : ℤ → ℝ))
          - Metric.infDist y (range ((↑) : ℤ → ℝ))| := by
        rw [sub_self, abs_zero, ← sub_div, abs_div, abs_of_pos ha,
          max_eq_right (div_nonneg (abs_nonneg _) ha.le)]
        ring
    _ ≤ a⁻¹ * |x - y| := mul_le_mul_of_nonneg_left hd (inv_nonneg.2 ha.le)

theorem abs_deriv_trapPhi_one_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |deriv (trapPhi 1 a) x| ≤ a⁻¹ := by
  have h := norm_deriv_le_of_lipschitz (x₀ := x) (trapPhi_one_lipschitz ha)
  rwa [Real.norm_eq_abs, Real.coe_toNNReal', max_eq_left (inv_nonneg.2 ha.le)] at h

/-- On an open interval inside `(0, 1)` the profile member agrees with the profile. -/
theorem trapPhi_one_eventuallyEq {a x α β : ℝ} {f : ℝ → ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1)
    (hx : x ∈ Ioo α β) (hf : ∀ y ∈ Ioo α β, trapProfile a y = f y) :
    trapPhi 1 a =ᶠ[𝓝 x] f :=
  eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
    rw [trapPhi, Real.sqrt_one, one_mul,
      Int.fract_eq_self.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩, hf y hy]

theorem hasDerivAt_trapPhi_one_left {a x : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    (hx : x ∈ Ioo 0 a) : HasDerivAt (trapPhi 1 a) (1 / a) x :=
  ((hasDerivAt_id' x).div_const a).congr_of_eventuallyEq
    (trapPhi_one_eventuallyEq le_rfl (by linarith) hx fun _ hy ↦
      trapProfile_left ha ha2 (Ioo_subset_Icc_self hy))

theorem hasDerivAt_trapPhi_one_mid {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo a (1 - a)) :
    HasDerivAt (trapPhi 1 a) 0 x :=
  (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
    (trapPhi_one_eventuallyEq ha.le (by linarith) hx fun _ hy ↦
      trapProfile_mid ha (Ioo_subset_Icc_self hy))

theorem hasDerivAt_trapPhi_one_right {a x : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    (hx : x ∈ Ioo (1 - a) 1) : HasDerivAt (trapPhi 1 a) (-1 / a) x :=
  (((hasDerivAt_id' x).const_sub 1).div_const a).congr_of_eventuallyEq
    (trapPhi_one_eventuallyEq (by linarith) le_rfl hx fun _ hy ↦
      trapProfile_right ha ha2 (Ioo_subset_Icc_self hy))

/-- Off the kinks `ℤ`, `ℤ + a`, `ℤ + (1 - a)` the profile member is differentiable. -/
theorem trapPhi_one_differentiableAt {a x : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    (hx : x ∉ range (fun k : ℤ ↦ (k : ℝ)) ∪ range (fun k : ℤ ↦ (k : ℝ) + a)
      ∪ range (fun k : ℤ ↦ (k : ℝ) + (1 - a))) :
    DifferentiableAt ℝ (trapPhi 1 a) x := by
  set m : ℤ := ⌊x⌋ with hm
  set t := Int.fract x with ht
  have hxt : x = (m : ℝ) + t := (Int.floor_add_fract x).symm
  have h0 : 0 ≤ t := Int.fract_nonneg x
  have h1 : t < 1 := Int.fract_lt_one x
  have hne : ∀ c : ℝ, t = c → x ∈ range (fun k : ℤ ↦ (k : ℝ) + c) := fun c hc ↦
    ⟨m, by rw [hxt, hc]⟩
  have t0 : t ≠ 0 := fun h ↦ hx (Or.inl (Or.inl ⟨m, by rw [hxt, h, add_zero]⟩))
  have ta : t ≠ a := fun h ↦ hx (Or.inl (Or.inr (hne a h)))
  have tb : t ≠ 1 - a := fun h ↦ hx (Or.inr (hne (1 - a) h))
  have hloc : DifferentiableAt ℝ (trapPhi 1 a) t := by
    rcases lt_or_gt_of_ne ta with h | h
    · exact (hasDerivAt_trapPhi_one_left ha ha2
        ⟨lt_of_le_of_ne h0 (Ne.symm t0), h⟩).differentiableAt
    · rcases lt_or_gt_of_ne tb with h' | h'
      · exact (hasDerivAt_trapPhi_one_mid ha ⟨h, h'⟩).differentiableAt
      · exact (hasDerivAt_trapPhi_one_right ha ha2 ⟨h', h1⟩).differentiableAt
  have hshift : (fun y ↦ trapPhi 1 a (y - m)) = trapPhi 1 a := funext fun y ↦ by
    simpa using (trapPhi_periodic 1 a).sub_int_mul_eq (x := y) m
  have hxm : x - m = t := by rw [hxt]; ring
  have hl : DifferentiableAt ℝ (trapPhi 1 a) (x - m) := by rw [hxm]; exact hloc
  have hf : DifferentiableAt ℝ (fun y : ℝ ↦ y - (m : ℝ)) x := differentiableAt_id.sub_const _
  have hc := DifferentiableAt.comp (g := trapPhi 1 a) (f := fun y : ℝ ↦ y - (m : ℝ)) x hl hf
  rw [← hshift]
  exact hc

/-- The integral of `g'² H(g)` for the profile member `g = φ_{1,a}`. -/
theorem integral_deriv_sq_trapPhi_one {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2) {H : ℝ → ℝ}
    (hH : Continuous H) :
    ∫ x in (0 : ℝ)..1, deriv (trapPhi 1 a) x ^ 2 * H (trapPhi 1 a x)
      = 2 / a * ∫ u in (0 : ℝ)..1, H u := by
  have hval : ∀ x ∈ Ioo (0 : ℝ) 1, trapPhi 1 a x = trapProfile a x := fun x hx ↦ by
    rw [trapPhi, Real.sqrt_one, one_mul, Int.fract_eq_self.2 ⟨hx.1.le, hx.2⟩]
  have eL : EqOn (fun x ↦ (1 / a) ^ 2 * H (x / a))
      (fun x ↦ deriv (trapPhi 1 a) x ^ 2 * H (trapPhi 1 a x)) (uIoo 0 a) := by
    intro x hx
    rw [uIoo_of_le ha.le] at hx
    dsimp only
    rw [(hasDerivAt_trapPhi_one_left ha ha2 hx).deriv, hval x ⟨hx.1, by linarith [hx.2]⟩,
      trapProfile_left ha ha2 (Ioo_subset_Icc_self hx)]
  have eM : EqOn (fun _ ↦ (0 : ℝ))
      (fun x ↦ deriv (trapPhi 1 a) x ^ 2 * H (trapPhi 1 a x)) (uIoo a (1 - a)) := by
    intro x hx
    rw [uIoo_of_le (by linarith)] at hx
    dsimp only
    rw [(hasDerivAt_trapPhi_one_mid ha hx).deriv]
    ring
  have eR : EqOn (fun x ↦ (1 / a) ^ 2 * H ((1 - x) / a))
      (fun x ↦ deriv (trapPhi 1 a) x ^ 2 * H (trapPhi 1 a x)) (uIoo (1 - a) 1) := by
    intro x hx
    rw [uIoo_of_le (by linarith)] at hx
    dsimp only
    rw [(hasDerivAt_trapPhi_one_right ha ha2 hx).deriv, hval x ⟨by linarith [hx.1], hx.2⟩,
      trapProfile_right ha ha2 (Ioo_subset_Icc_self hx)]
    ring
  have cL : Continuous fun x ↦ (1 / a) ^ 2 * H (x / a) := by fun_prop
  have cR : Continuous fun x ↦ (1 / a) ^ 2 * H ((1 - x) / a) := by fun_prop
  have iL : IntervalIntegrable (fun x ↦ deriv (trapPhi 1 a) x ^ 2 * H (trapPhi 1 a x)) volume 0 a :=
    (cL.intervalIntegrable 0 a).congr_uIoo eL
  have iM : IntervalIntegrable (fun x ↦ deriv (trapPhi 1 a) x ^ 2 * H (trapPhi 1 a x)) volume a
      (1 - a) := (continuous_const.intervalIntegrable a (1 - a)).congr_uIoo eM
  have iR : IntervalIntegrable (fun x ↦ deriv (trapPhi 1 a) x ^ 2 * H (trapPhi 1 a x)) volume
      (1 - a) 1 := (cR.intervalIntegrable (1 - a) 1).congr_uIoo eR
  have IL : ∫ x in (0 : ℝ)..a, deriv (trapPhi 1 a) x ^ 2 * H (trapPhi 1 a x)
      = (1 / a) ^ 2 * (a * ∫ u in (0 : ℝ)..1, H u) := by
    rw [← intervalIntegral.integral_congr_uIoo eL, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div H ha.ne', zero_div, div_self ha.ne', smul_eq_mul]
  have IM : ∫ x in a..1 - a, deriv (trapPhi 1 a) x ^ 2 * H (trapPhi 1 a x) = 0 := by
    rw [← intervalIntegral.integral_congr_uIoo eM, intervalIntegral.integral_zero]
  have IR : ∫ x in (1 - a)..1, deriv (trapPhi 1 a) x ^ 2 * H (trapPhi 1 a x)
      = (1 / a) ^ 2 * (a * ∫ u in (0 : ℝ)..1, H u) := by
    rw [← intervalIntegral.integral_congr_uIoo eR, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun s ↦ H (s / a)) 1, sub_self, sub_sub_cancel,
      intervalIntegral.integral_comp_div H ha.ne', zero_div, div_self ha.ne', smul_eq_mul]
  have h0 := intervalIntegral.integral_add_adjacent_intervals iL iM
  have h1 := intervalIntegral.integral_add_adjacent_intervals (iL.trans iM) iR
  have hk : (1 / a) ^ 2 * a = 1 / a := by
    rw [sq, mul_assoc, one_div_mul_cancel ha.ne', mul_one]
  rw [← h1, ← h0, IL, IM, IR]
  linear_combination (2 * ∫ u in (0 : ℝ)..1, H u) * hk

theorem trapPhi_sq_eq_mul {A a : ℝ} (hA : 0 ≤ A) (y : ℝ) :
    trapPhi A a y ^ 2 = A * trapPhi 1 a y ^ 2 := by
  rw [trapPhi_eq_sqrt_mul A a y, mul_pow, Real.sq_sqrt hA]

/-- The edge density of the profile weight on the trapezoid: `g'² φ² + g g' (φ²)' = 3A g² g'²`. -/
theorem trapPhi_edge_eq {A a : ℝ} (hA : 0 ≤ A) (x : ℝ) :
    deriv (trapPhi 1 a) x ^ 2 * trapPhi A a x ^ 2
        + trapPhi 1 a x * deriv (trapPhi 1 a) x * deriv (fun y ↦ trapPhi A a y ^ 2) x
      = deriv (trapPhi 1 a) x ^ 2 * (3 * A * trapPhi 1 a x ^ 2) := by
  have hfun : (fun y ↦ trapPhi A a y ^ 2) = fun y ↦ A * trapPhi 1 a y ^ 2 :=
    funext fun y ↦ trapPhi_sq_eq_mul hA y
  rw [hfun, deriv_const_mul_field, trapPhi_sq_eq_mul hA x]
  by_cases hd : DifferentiableAt ℝ (trapPhi 1 a) x
  · have h2 : deriv (fun y ↦ trapPhi 1 a y ^ 2) x
        = 2 * trapPhi 1 a x * deriv (trapPhi 1 a) x := by
      rw [(hd.hasDerivAt.fun_pow 2).deriv]
      norm_num
    rw [h2]
    ring
  · rw [deriv_zero_of_not_differentiableAt hd]
    ring

/-- The von Weizsäcker density of the profile weight on the trapezoid. -/
theorem trapPhi_weizsaecker_eq {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (x : ℝ) :
    (1 - trapPhi 1 a x ^ 2) * deriv (fun y ↦ √(trapPhi A a y ^ 2)) x ^ 2
      = deriv (trapPhi 1 a) x ^ 2 * (A * (1 - trapPhi 1 a x ^ 2)) := by
  have hfun : (fun y ↦ √(trapPhi A a y ^ 2)) = fun y ↦ √A * trapPhi 1 a y := funext fun y ↦ by
    have hn : 0 ≤ trapPhi A a y := by
      rw [trapPhi_eq_sqrt_mul]
      exact mul_nonneg (Real.sqrt_nonneg A) (trapPhi_one_nonneg ha y)
    rw [Real.sqrt_sq hn]
    exact trapPhi_eq_sqrt_mul A a y
  rw [hfun, deriv_const_mul_field, mul_pow, Real.sq_sqrt hA]
  ring

theorem trapPhi_weighted_sq_integral {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (ha2 : a ≤ 1 / 2) :
    ∫ x in (0 : ℝ)..1, trapPhi 1 a x ^ 2 * trapPhi A a x ^ 2 = A * (1 - 8 * a / 5) := by
  have e : ∫ x in (0 : ℝ)..1, trapPhi 1 a x ^ 2 * trapPhi A a x ^ 2
      = ∫ x in (0 : ℝ)..1, (1 * trapProfile a x ^ 2) * (A * trapProfile a x ^ 2) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    simp only [trapPhi_sq_of_mem zero_le_one ha hy, trapPhi_sq_of_mem hA ha hy]
  have hp := integral_trapProfile ha ha2 (H := fun s ↦ (1 * s ^ 2) * (A * s ^ 2)) (by fun_prop)
  have hu : ∫ u in (0 : ℝ)..1, (1 * u ^ 2) * (A * u ^ 2) = A / 5 := by
    have h : (fun u : ℝ ↦ (1 * u ^ 2) * (A * u ^ 2)) = fun u ↦ A * u ^ 4 :=
      funext fun u ↦ by ring
    rw [h, intervalIntegral.integral_const_mul, integral_pow]
    ring
  rw [e, hp, hu]
  ring

theorem trapPhi_sq_sq_integral {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (ha2 : a ≤ 1 / 2) :
    ∫ x in (0 : ℝ)..1, (trapPhi A a x ^ 2) ^ 2 = A ^ 2 * (1 - 8 * a / 5) := by
  have e : ∫ x in (0 : ℝ)..1, (trapPhi A a x ^ 2) ^ 2
      = ∫ x in (0 : ℝ)..1, (A * trapProfile a x ^ 2) ^ 2 := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    simp only [trapPhi_sq_of_mem hA ha hy]
  have hp := integral_trapProfile ha ha2 (H := fun s ↦ (A * s ^ 2) ^ 2) (by fun_prop)
  have hu : ∫ u in (0 : ℝ)..1, (A * u ^ 2) ^ 2 = A ^ 2 / 5 := by
    have h : (fun u : ℝ ↦ (A * u ^ 2) ^ 2) = fun u ↦ A ^ 2 * u ^ 4 := funext fun u ↦ by ring
    rw [h, intervalIntegral.integral_const_mul, integral_pow]
    ring
  rw [e, hp, hu]
  ring

theorem trapPhi_edge_integral {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (ha2 : a ≤ 1 / 2) :
    ∫ x in (0 : ℝ)..1, (deriv (trapPhi 1 a) x ^ 2 * trapPhi A a x ^ 2
        + trapPhi 1 a x * deriv (trapPhi 1 a) x * deriv (fun y ↦ trapPhi A a y ^ 2) x)
      = 2 * A / a := by
  have hu : ∫ u in (0 : ℝ)..1, 3 * A * u ^ 2 = A := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  rw [intervalIntegral.integral_congr fun x _ ↦ trapPhi_edge_eq hA x,
    integral_deriv_sq_trapPhi_one ha ha2 (H := fun u ↦ 3 * A * u ^ 2) (by fun_prop), hu]
  ring

theorem trapPhi_weizsaecker_integral {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (ha2 : a ≤ 1 / 2) :
    ∫ x in (0 : ℝ)..1, (1 - trapPhi 1 a x ^ 2) * deriv (fun y ↦ √(trapPhi A a y ^ 2)) x ^ 2
      = 4 * A / (3 * a) := by
  have hu : ∫ u in (0 : ℝ)..1, A * (1 - u ^ 2) = 2 * A / 3 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable 0 1), intervalIntegral.integral_const, integral_pow,
      smul_eq_mul]
    ring
  rw [intervalIntegral.integral_congr fun x _ ↦ trapPhi_weizsaecker_eq hA ha x,
    integral_deriv_sq_trapPhi_one ha ha2 (H := fun u ↦ A * (1 - u ^ 2)) (by fun_prop), hu]
  ring

/-- The compensated bathtub step on the trapezoid at `A ≥ τ`. -/
theorem compensated_trapezoid_step {A a τ p q r K P : ℝ} (ha : 0 < a) (hp : 0 < p) (hτ : 0 < τ)
    (hAτ : τ ≤ A) (hc : 2 * p ^ 2 ≤ a * τ ^ 2 * (P * r ^ 3 - K * q ^ 3)) :
    K * (A ^ 5 * q ^ 3)
      ≤ 3 * (A * p) ^ 2 * (P / 3 * ((A * r) ^ 3 / (1 * p) ^ 2) - 2 * A / a + 4 * A / (3 * a)) := by
  have hA : 0 < A := hτ.trans_le hAτ
  have hD : 0 ≤ P * r ^ 3 - K * q ^ 3 := by
    have hp2 : 0 < 2 * p ^ 2 := by have := pow_pos hp 2; linarith
    have h1 : 0 < a * τ ^ 2 * (P * r ^ 3 - K * q ^ 3) := lt_of_lt_of_le hp2 hc
    exact (pos_of_mul_pos_right h1 (by positivity)).le
  have h2 : 2 * p ^ 2 ≤ a * A ^ 2 * (P * r ^ 3 - K * q ^ 3) :=
    hc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ.le hAτ 2) ha.le) hD)
  have h3 : 2 * A ^ 3 * p ^ 2 / a ≤ A ^ 3 * (A ^ 2 * (P * r ^ 3 - K * q ^ 3)) := by
    rw [div_le_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_left h2 (pow_pos hA 3).le]
  have ha0 : a ≠ 0 := ha.ne'
  have hp0 : p ≠ 0 := hp.ne'
  have e : 3 * (A * p) ^ 2 * (P / 3 * ((A * r) ^ 3 / (1 * p) ^ 2) - 2 * A / a + 4 * A / (3 * a))
      = P * A ^ 5 * r ^ 3 - 2 * A ^ 3 * p ^ 2 / a := by
    field_simp
    ring
  rw [e]
  nlinarith [h3]

/-- The stationary level on `[0, τ]` from its value at `τ`, by concavity in `A`. -/
theorem stationary_trapezoid_step {A τ p q K P : ℝ} (hP : 0 ≤ P) (hp : 0 ≤ p) (hA : 0 ≤ A)
    (hτ : 0 < τ) (hAτ : A ≤ τ)
    (hd : K * τ ^ 2 * q ^ 3 ≤ P * (τ ^ 2 * p ^ 5 + 3 / 2 * τ * p ^ 4 + 1 / 2 * p ^ 3)) :
    K * A ^ 2 * q ^ 3 ≤ P * (A ^ 2 * p ^ 5 + 3 / 2 * A * p ^ 4 + 1 / 2 * p ^ 3) := by
  have h0 : 0 ≤ P * p ^ 3 := mul_nonneg hP (pow_nonneg hp 3)
  have h1 : 0 ≤ P * p ^ 4 * A := mul_nonneg (mul_nonneg hP (pow_nonneg hp 4)) hA
  by_cases hG : 0 ≤ K * q ^ 3 - P * p ^ 5
  · have key : τ * (P * (A ^ 2 * p ^ 5 + 3 / 2 * A * p ^ 4 + 1 / 2 * p ^ 3) - K * A ^ 2 * q ^ 3)
        = (τ - A) * (P * p ^ 3 / 2)
          + A * (P * (τ ^ 2 * p ^ 5 + 3 / 2 * τ * p ^ 4 + 1 / 2 * p ^ 3) - K * τ ^ 2 * q ^ 3)
          + (K * q ^ 3 - P * p ^ 5) * A * τ * (τ - A) := by ring
    have t1 : 0 ≤ (τ - A) * (P * p ^ 3 / 2) := mul_nonneg (by linarith) (by linarith)
    have t2 : 0 ≤ A * (P * (τ ^ 2 * p ^ 5 + 3 / 2 * τ * p ^ 4 + 1 / 2 * p ^ 3)
        - K * τ ^ 2 * q ^ 3) := mul_nonneg hA (by linarith)
    have t3 : 0 ≤ (K * q ^ 3 - P * p ^ 5) * A * τ * (τ - A) :=
      mul_nonneg (mul_nonneg (mul_nonneg hG hA) hτ.le) (by linarith)
    have hpos : 0 ≤ τ * (P * (A ^ 2 * p ^ 5 + 3 / 2 * A * p ^ 4 + 1 / 2 * p ^ 3)
        - K * A ^ 2 * q ^ 3) := by
      rw [key]
      linarith
    have := (mul_nonneg_iff_of_pos_left hτ).1 hpos
    linarith
  · have hG' : K * q ^ 3 - P * p ^ 5 < 0 := not_le.1 hG
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ P * p ^ 5 - K * q ^ 3) (sq_nonneg A)]

/-- The Hölder step on the trapezoid. -/
theorem holder_trapezoid_step {A p q r K : ℝ} (hA : 0 ≤ A) (h : K * q ^ 3 ≤ 9 * p * r ^ 2) :
    K * (A ^ 5 * q ^ 3) ≤ 9 * (A * p) * (A ^ 2 * r) ^ 2 := by
  nlinarith [mul_le_mul_of_nonneg_left h (pow_nonneg hA 5)]

/-- `2 a p² ≤ (9869/1000) r³ - (91157/10000) q³` on `[0, 1/7]`: in `s = 7a` the cubic has the
Bernstein coefficients `0.7533, 0.4057, 0.1697, 0.0139`. -/
theorem trapezoid_edge_margin {a : ℝ} (ha : 0 ≤ a) (ha7 : a ≤ 1 / 7) :
    2 * a * (1 - 4 * a / 3) ^ 2
      ≤ 9869 / 1000 * (1 - 8 * a / 5) ^ 3 - 91157 / 10000 * (1 - 20 * a / 13) ^ 3 := by
  have hs : 0 ≤ 7 * a := by linarith
  have ht : 0 ≤ 1 - 7 * a := by linarith
  nlinarith [pow_nonneg ht 3, mul_nonneg hs (pow_nonneg ht 2), mul_nonneg (pow_nonneg hs 2) ht,
    pow_nonneg hs 3]

/-- `2 (91157/10000) q³ ≤ (9869/1000) (3 a p⁴ + a² p³ + 2 p⁵)` on `[0, 1/7]`: in `s = 7a` the
quintic has positive Bernstein coefficients, the least `0.1262`. -/
theorem trapezoid_level_margin {a : ℝ} (ha : 0 ≤ a) (ha7 : a ≤ 1 / 7) :
    2 * (91157 / 10000) * (1 - 20 * a / 13) ^ 3
      ≤ 9869 / 1000 * (3 * a * (1 - 4 * a / 3) ^ 4 + a ^ 2 * (1 - 4 * a / 3) ^ 3
        + 2 * (1 - 4 * a / 3) ^ 5) := by
  have hs : 0 ≤ 7 * a := by linarith
  have ht : 0 ≤ 1 - 7 * a := by linarith
  nlinarith [pow_nonneg ht 5, mul_nonneg hs (pow_nonneg ht 4),
    mul_nonneg (pow_nonneg hs 2) (pow_nonneg ht 3), mul_nonneg (pow_nonneg hs 3) (pow_nonneg ht 2),
    mul_nonneg (pow_nonneg hs 4) ht, pow_nonneg hs 5]

/-- `(91157/10000) q³ ≤ 9 p r²` on `[1/7, 1/2]`: in `s = (14a - 2)/5` the cubic has the
Bernstein coefficients `0.0062, 0.0639, 0.0270, 0.0080`. -/
theorem trapezoid_holder_margin {a : ℝ} (ha7 : 1 / 7 ≤ a) (ha2 : a ≤ 1 / 2) :
    91157 / 10000 * (1 - 20 * a / 13) ^ 3 ≤ 9 * (1 - 4 * a / 3) * (1 - 8 * a / 5) ^ 2 := by
  have hs : 0 ≤ 14 * a - 2 := by linarith
  have ht : 0 ≤ 7 - 14 * a := by linarith
  nlinarith [pow_nonneg ht 3, mul_nonneg hs (pow_nonneg ht 2), mul_nonneg (pow_nonneg hs 2) ht,
    pow_nonneg hs 3]

/-- The two covers of the trapezoid with a threshold `τ`: the compensated bathtub with the
profile weight for `A ≥ τ` and the stationary level for `A ≤ τ`. -/
theorem jointLattice_trapPhi_of_threshold {A a τ : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (ha2 : a ≤ 1 / 2) (hτ : 0 < τ)
    (hc : 2 * (1 - 4 * a / 3) ^ 2
      ≤ a * τ ^ 2 * (π ^ 2 * (1 - 8 * a / 5) ^ 3 - Kcl3 * (1 - 20 * a / 13) ^ 3))
    (hd : Kcl3 * τ ^ 2 * (1 - 20 * a / 13) ^ 3
      ≤ π ^ 2 * (τ ^ 2 * (1 - 4 * a / 3) ^ 5 + 3 / 2 * τ * (1 - 4 * a / 3) ^ 4
        + 1 / 2 * (1 - 4 * a / 3) ^ 3)) :
    JointLattice (trapPhi A a) := by
  have hp : 0 < 1 - 4 * a / 3 := by linarith
  rcases le_or_gt A τ with hAτ | hAτ
  · exact jointLattice_trapezoid hA ha ha2
      (stationary_trapezoid_step (sq_nonneg π) hp.le hA hτ hAτ hd)
  · have hSg : (range (fun k : ℤ ↦ (k : ℝ)) ∪ range (fun k : ℤ ↦ (k : ℝ) + a)
        ∪ range (fun k : ℤ ↦ (k : ℝ) + (1 - a))).Countable :=
      ((countable_range _).union (countable_range _)).union (countable_range _)
    refine jointLattice_of_compensated (g := trapPhi 1 a) (C := a⁻¹) (trapPhi_periodic A a) hSg
      (trapPhi_one_lipschitz ha).continuous (trapPhi_periodic 1 a)
      (fun x hx ↦ trapPhi_one_differentiableAt ha ha2 hx)
      (fun x ↦ abs_le.2 ⟨by linarith [trapPhi_one_nonneg ha x], trapPhi_one_le_one ha x⟩)
      (abs_deriv_trapPhi_one_le ha) ?_
    rw [trapPhi_rpow_integral hA ha ha2, mul_pow, rpow_five_thirds_pow_three hA,
      trapPhi_sq_integral hA ha ha2, trapPhi_weighted_sq_integral hA ha ha2,
      trapPhi_sq_integral zero_le_one ha ha2, trapPhi_edge_integral hA ha ha2,
      trapPhi_weizsaecker_integral hA ha ha2]
    exact compensated_trapezoid_step ha hp hτ hAτ.le hc

/-- The trapezoid plane for `a ≤ 1/7`, through the threshold `τ = 1/a`. -/
theorem jointLattice_trapPhi_of_le_seventh {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (ha7 : a ≤ 1 / 7) : JointLattice (trapPhi A a) := by
  have ha2 : a ≤ 1 / 2 := by linarith
  have hpi : (31415 / 10000 : ℝ) < π := (by norm_num : (31415 / 10000 : ℝ) = 3.1415).trans_lt
    Real.pi_gt_d4
  have hπ : (9869 / 1000 : ℝ) ≤ π ^ 2 := by nlinarith [Real.pi_pos]
  have hK : Kcl3 ≤ 91157 / 10000 := Kcl3_lt_sharp.le
  have hp : 0 ≤ 1 - 4 * a / 3 := by linarith
  have hq : 0 ≤ (1 - 20 * a / 13) ^ 3 := pow_nonneg (by linarith) 3
  have hr : 0 ≤ (1 - 8 * a / 5) ^ 3 := pow_nonneg (by linarith) 3
  have m1 := trapezoid_edge_margin ha.le ha7
  have m2 := trapezoid_level_margin ha.le ha7
  refine jointLattice_trapPhi_of_threshold hA ha ha2 (inv_pos.2 ha) ?_ ?_
  · have hD : 2 * a * (1 - 4 * a / 3) ^ 2
        ≤ π ^ 2 * (1 - 8 * a / 5) ^ 3 - Kcl3 * (1 - 20 * a / 13) ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right hπ hr, mul_le_mul_of_nonneg_right hK hq]
    have e : a * a⁻¹ ^ 2 = a⁻¹ := by rw [sq, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    rw [e, ← div_eq_inv_mul, le_div_iff₀ ha]
    linarith
  · have hS : 0 ≤ 3 * a * (1 - 4 * a / 3) ^ 4 + a ^ 2 * (1 - 4 * a / 3) ^ 3
        + 2 * (1 - 4 * a / 3) ^ 5 :=
      add_nonneg (add_nonneg (mul_nonneg (by linarith) (pow_nonneg hp 4))
        (mul_nonneg (sq_nonneg a) (pow_nonneg hp 3))) (mul_nonneg (by norm_num) (pow_nonneg hp 5))
    have hL : 2 * Kcl3 * (1 - 20 * a / 13) ^ 3
        ≤ π ^ 2 * (3 * a * (1 - 4 * a / 3) ^ 4 + a ^ 2 * (1 - 4 * a / 3) ^ 3
          + 2 * (1 - 4 * a / 3) ^ 5) := by
      nlinarith [mul_le_mul_of_nonneg_right hπ hS, mul_le_mul_of_nonneg_right hK hq]
    have hab : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
    calc Kcl3 * a⁻¹ ^ 2 * (1 - 20 * a / 13) ^ 3
        = a⁻¹ ^ 2 * (2 * Kcl3 * (1 - 20 * a / 13) ^ 3) / 2 := by ring
      _ ≤ a⁻¹ ^ 2 * (π ^ 2 * (3 * a * (1 - 4 * a / 3) ^ 4 + a ^ 2 * (1 - 4 * a / 3) ^ 3
          + 2 * (1 - 4 * a / 3) ^ 5)) / 2 := by gcongr
      _ = π ^ 2 * (a⁻¹ ^ 2 * (1 - 4 * a / 3) ^ 5 + 3 / 2 * a⁻¹ * (1 - 4 * a / 3) ^ 4
          + 1 / 2 * (1 - 4 * a / 3) ^ 3) := by
        linear_combination (π ^ 2 * (3 * a⁻¹ * (1 - 4 * a / 3) ^ 4 / 2
          + (1 - 4 * a / 3) ^ 3 * (a * a⁻¹ + 1) / 2)) * hab

/-- The trapezoid plane outside the residual class, `K₃^cl q³ ≤ 9 p r²`, by the Hölder cover. -/
theorem jointLattice_trapPhi_of_holder {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    (h : Kcl3 * (1 - 20 * a / 13) ^ 3 ≤ 9 * (1 - 4 * a / 3) * (1 - 8 * a / 5) ^ 2) :
    JointLattice (trapPhi A a) := by
  refine jointLattice_of_holder (trapPhi_periodic A a) ?_
  rw [trapPhi_rpow_integral hA ha ha2, mul_pow, rpow_five_thirds_pow_three hA,
    trapPhi_sq_integral hA ha ha2, trapPhi_sq_sq_integral hA ha ha2]
  exact holder_trapezoid_step hA h

/-- The whole trapezoid plane: every member `φ_{A,a}` with `A ≥ 0` and `0 < a ≤ 1/2` satisfies
`JointLattice`. -/
theorem jointLattice_trapPhi {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (ha2 : a ≤ 1 / 2) :
    JointLattice (trapPhi A a) := by
  rcases le_or_gt a (1 / 7) with h7 | h7
  · exact jointLattice_trapPhi_of_le_seventh hA ha h7
  · refine jointLattice_trapPhi_of_holder hA ha ha2 ?_
    have hq : 0 ≤ (1 - 20 * a / 13) ^ 3 := pow_nonneg (by linarith) 3
    have m3 := trapezoid_holder_margin h7.le ha2
    nlinarith [mul_le_mul_of_nonneg_right Kcl3_lt_sharp.le hq]

end LiebThirringSum

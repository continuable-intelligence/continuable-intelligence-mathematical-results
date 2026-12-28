import LiebThirringSum.CompensatedBathtub

/-!
# Weights of nonpositive edge density

`jointLattice_of_compensated` bounds the kinetic energy per period of every state of the class
of `JointLattice` with density `φ²` from below by
`(π²/3) M³/A² - ∫₀¹ (g'² φ² + g g' (φ²)') + ∫₀¹ (1 - g²) ((√(φ²))')²`, `M = ∫₀¹ g² φ²`,
`A = ∫₀¹ g²`. With `f = √(φ²)` and `h = g f` the edge density
`g'² f² + g g' (f²)' - (1 - g²) f'²` equals `h'² - f'²`; for `g = G(f)` it is
`f'² ((f G'(f) + G(f))² - 1)`. A profile with `(v G'(v) + G(v))² ≤ 1` for `v ≥ 0` has
nonpositive edge density, and then `K₃^cl X³ ≤ π² N² M³/A²` gives `JointLattice φ`: the
condition is invariant under `φ² ↦ λ φ²`, so it covers every particle number at once.

The profile `G_t(v) = (1 - t/max(t, v))²`, `t > 0`, vanishes for `v ≤ t`, is differentiable
everywhere with `G_t'(t) = 0`, and `v G_t'(v) + G_t(v) = 1 - t²/v²` for `v > t`.

* `jointLattice_of_contraction`: the cover for a weight whose edge density lies below the
  von Weizsäcker remainder off a countable set;
* `contractionProfile`, `contractionSlope`, `contractionProfile_hasDerivAt`: the profile
  `G_t` and its derivative at every point;
* `contractionProfile_le_one`, `contractionSlope_abs_le`, `contractionProfile_contraction`;
* `jointLattice_of_contractionProfile`: the cover with `g = G_t ∘ φ` for a nonnegative
  continuous `1`-periodic `φ` differentiable off a countable set with a bounded derivative.
-/

open MeasureTheory Set Real Filter Topology Asymptotics

namespace LiebThirringSum

/-- The cover of the weights of nonpositive edge density: if off a countable set the edge density
`g'² φ² + g g' (φ²)'` lies below the von Weizsäcker remainder `(1 - g²) ((√(φ²))')²`, then
`K₃^cl X³ ≤ π² N² M³/A²` gives `JointLattice φ`. -/
theorem jointLattice_of_contraction {φ g : ℝ → ℝ} {C : ℝ} {Sg S : Set ℝ}
    (hper : Function.Periodic φ 1) (hSg : Sg.Countable) (hg : Continuous g)
    (hgp : Function.Periodic g 1) (hgd : ∀ x ∉ Sg, DifferentiableAt ℝ g x)
    (hg1 : ∀ x, |g x| ≤ 1) (hgC : ∀ x, |deriv g x| ≤ C) (hS : S.Countable)
    (hE : IntervalIntegrable (fun x ↦ deriv g x ^ 2 * φ x ^ 2
      + g x * deriv g x * deriv (fun y ↦ φ y ^ 2) x) volume 0 1)
    (hW : IntervalIntegrable (fun x ↦ (1 - g x ^ 2) * deriv (fun y ↦ √(φ y ^ 2)) x ^ 2)
      volume 0 1)
    (hpt : ∀ x ∉ S, deriv g x ^ 2 * φ x ^ 2 + g x * deriv g x * deriv (fun y ↦ φ y ^ 2) x
      ≤ (1 - g x ^ 2) * deriv (fun y ↦ √(φ y ^ 2)) x ^ 2)
    (h : Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
      ≤ π ^ 2 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2
        * ((∫ x in (0 : ℝ)..1, g x ^ 2 * φ x ^ 2) ^ 3 / (∫ x in (0 : ℝ)..1, g x ^ 2) ^ 2)) :
    JointLattice φ := by
  refine jointLattice_of_compensated hper hSg hg hgp hgd hg1 hgC ?_
  have hae : ∀ᵐ x ∂volume, x ∉ S := measure_eq_zero_iff_ae_notMem.1 (hS.measure_zero volume)
  have hmono := intervalIntegral.integral_mono_ae zero_le_one hE hW
    (hae.mono fun x hx ↦ hpt x hx)
  have hN : 0 ≤ (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2 := sq_nonneg _
  have hprod := mul_nonneg hN (sub_nonneg.2 hmono)
  refine h.trans ?_
  nlinarith [hprod]

/-- The profile `G_t(v) = (1 - t/max(t, v))²`. -/
noncomputable def contractionProfile (t v : ℝ) : ℝ := (1 - t / max t v) ^ 2

/-- The derivative of the profile, `2 (1 - t/max(t, v)) t/max(t, v)²`. -/
noncomputable def contractionSlope (t v : ℝ) : ℝ := 2 * (1 - t / max t v) * (t / max t v ^ 2)

theorem contractionProfile_of_le {t v : ℝ} (ht : 0 < t) (hv : v ≤ t) :
    contractionProfile t v = 0 := by
  rw [contractionProfile, max_eq_left hv, div_self ht.ne', sub_self]
  norm_num

theorem contractionSlope_of_le {t v : ℝ} (ht : 0 < t) (hv : v ≤ t) :
    contractionSlope t v = 0 := by
  rw [contractionSlope, max_eq_left hv, div_self ht.ne', sub_self]
  ring

theorem contractionProfile_nonneg (t v : ℝ) : 0 ≤ contractionProfile t v := sq_nonneg _

/-- `0 ≤ 1 - t/max(t, v) ≤ 1`. -/
theorem contraction_base {t v : ℝ} (ht : 0 < t) :
    0 ≤ 1 - t / max t v ∧ 1 - t / max t v ≤ 1 := by
  have hm : 0 < max t v := lt_max_of_lt_left ht
  have h1 : t / max t v ≤ 1 := (div_le_one hm).2 (le_max_left t v)
  have h2 : 0 ≤ t / max t v := div_nonneg ht.le hm.le
  constructor <;> linarith

theorem contractionProfile_le_one {t v : ℝ} (ht : 0 < t) : contractionProfile t v ≤ 1 := by
  obtain ⟨h1, h2⟩ := contraction_base (v := v) ht
  rw [contractionProfile]
  nlinarith

/-- `G_t(v) ≤ (v - t)²/t²`. -/
theorem contractionProfile_le_sq {t v : ℝ} (ht : 0 < t) :
    contractionProfile t v ≤ (v - t) ^ 2 / t ^ 2 := by
  rcases le_total v t with hv | hv
  · rw [contractionProfile_of_le ht hv]
    positivity
  · have hv0 : 0 < v := ht.trans_le hv
    have h1 : 0 ≤ (v - t) / v := div_nonneg (sub_nonneg.2 hv) hv0.le
    have h2 : (v - t) / v ≤ (v - t) / t := by
      rw [div_le_iff₀ hv0]
      have e : (v - t) / t * v = (v - t) + (v - t) * (v - t) / t := by
        field_simp
        ring
      rw [e]
      have : 0 ≤ (v - t) * (v - t) / t := div_nonneg (mul_self_nonneg _) ht.le
      linarith
    rw [contractionProfile, max_eq_right hv, one_sub_div hv0.ne', ← div_pow]
    exact pow_le_pow_left₀ h1 h2 2

/-- The derivative of `G_t` at every point. -/
theorem contractionProfile_hasDerivAt {t : ℝ} (ht : 0 < t) (v : ℝ) :
    HasDerivAt (contractionProfile t) (contractionSlope t v) v := by
  rcases lt_trichotomy v t with hv | hv | hv
  · have e : contractionProfile t =ᶠ[𝓝 v] fun _ ↦ (0 : ℝ) :=
      eventually_of_mem (Iio_mem_nhds hv) fun w hw ↦ contractionProfile_of_le ht (le_of_lt hw)
    rw [contractionSlope_of_le ht hv.le]
    exact (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq e
  · rw [hv]
    have hO : contractionProfile t =O[𝓝 t] fun w ↦ ‖w - t‖ ^ 2 := by
      refine IsBigO.of_bound (1 / t ^ 2) (Eventually.of_forall fun w ↦ ?_)
      have e1 : ‖contractionProfile t w‖ = contractionProfile t w := by
        rw [Real.norm_eq_abs, abs_of_nonneg (contractionProfile_nonneg t w)]
      have e2 : ‖‖w - t‖ ^ 2‖ = (w - t) ^ 2 := by
        rw [norm_pow, norm_norm, Real.norm_eq_abs, sq_abs]
      rw [e1, e2]
      calc contractionProfile t w ≤ (w - t) ^ 2 / t ^ 2 := contractionProfile_le_sq ht
        _ = 1 / t ^ 2 * (w - t) ^ 2 := by ring
    have hd := (hO.hasFDerivAt (by norm_num : 1 < 2)).hasDerivAt
    rw [contractionSlope_of_le ht le_rfl]
    simpa using hd
  · have hv0 : v ≠ 0 := (ht.trans hv).ne'
    have e : contractionProfile t =ᶠ[𝓝 v] fun w ↦ (1 - t * w⁻¹) ^ 2 :=
      eventually_of_mem (Ioi_mem_nhds hv) fun w hw ↦ by
        rw [contractionProfile, max_eq_right (le_of_lt hw), div_eq_mul_inv]
    have hd := (((hasDerivAt_inv hv0).const_mul t).const_sub 1).pow 2
    refine (hd.congr_of_eventuallyEq e).congr_deriv ?_
    rw [contractionSlope, max_eq_right hv.le]
    field_simp
    linear_combination (2 * v - 2 * t) * mul_inv_cancel₀ hv0

/-- `|G_t'(v)| ≤ 2/t`. -/
theorem contractionSlope_abs_le {t v : ℝ} (ht : 0 < t) : |contractionSlope t v| ≤ 2 / t := by
  have hm : t ≤ max t v := le_max_left t v
  have hm0 : 0 < max t v := ht.trans_le hm
  obtain ⟨h1, h2⟩ := contraction_base (v := v) ht
  have h3 : 0 ≤ t / max t v ^ 2 := by positivity
  have h4 : t / max t v ^ 2 ≤ 1 / t := by
    rw [div_le_iff₀ (by positivity)]
    have e : 1 / t * max t v ^ 2 = max t v ^ 2 / t := by ring
    rw [e, le_div_iff₀ ht]
    nlinarith
  have h5 := mul_le_mul h2 h4 h3 zero_le_one
  rw [contractionSlope, abs_of_nonneg (by positivity)]
  calc 2 * (1 - t / max t v) * (t / max t v ^ 2) = 2 * ((1 - t / max t v) * (t / max t v ^ 2)) :=
        by ring
    _ ≤ 2 * (1 * (1 / t)) := by linarith
    _ = 2 / t := by ring

/-- The contraction law of the profile: `(v G_t'(v) + G_t(v))² ≤ 1` for `v ≥ 0`; for `v > t` the
base is `1 - t²/v²`. -/
theorem contractionProfile_contraction {t v : ℝ} (ht : 0 < t) (hv : 0 ≤ v) :
    (v * contractionSlope t v + contractionProfile t v) ^ 2 ≤ 1 := by
  rcases le_total v t with hvt | hvt
  · rw [contractionSlope_of_le ht hvt, contractionProfile_of_le ht hvt]
    norm_num
  · have hv0 : 0 < v := ht.trans_le hvt
    have e : v * contractionSlope t v + contractionProfile t v = 1 - (t / v) ^ 2 := by
      rw [contractionSlope, contractionProfile, max_eq_right hvt]
      field_simp
      ring
    have hu0 : 0 ≤ t / v := div_nonneg ht.le hv
    have hu1 : t / v ≤ 1 := (div_le_one hv0).2 hvt
    rw [e]
    nlinarith [pow_nonneg hu0 2, mul_le_mul hu1 hu1 hu0 zero_le_one]

/-- The cover with the weight `g = G_t ∘ φ`: for a nonnegative continuous `1`-periodic `φ`,
differentiable off a countable set with `|φ'| ≤ C₀`, and `t > 0`,
`K₃^cl X³ ≤ π² N² (∫₀¹ G_t(φ)² φ²)³/(∫₀¹ G_t(φ)²)²` gives `JointLattice φ`. -/
theorem jointLattice_of_contractionProfile {φ : ℝ → ℝ} {C₀ t : ℝ} {S : Set ℝ}
    (hper : Function.Periodic φ 1) (hc : Continuous φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hS : S.Countable) (hd : ∀ x ∉ S, DifferentiableAt ℝ φ x) (hC : ∀ x, |deriv φ x| ≤ C₀)
    (ht : 0 < t)
    (h : Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
      ≤ π ^ 2 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2
        * ((∫ x in (0 : ℝ)..1, contractionProfile t (φ x) ^ 2 * φ x ^ 2) ^ 3
          / (∫ x in (0 : ℝ)..1, contractionProfile t (φ x) ^ 2) ^ 2)) :
    JointLattice φ := by
  have hG := contractionProfile_hasDerivAt ht
  have hGc : Continuous (contractionProfile t) :=
    continuous_iff_continuousAt.2 fun v ↦ (hG v).continuousAt
  have hsq : (fun y ↦ √(φ y ^ 2)) = φ := funext fun y ↦ Real.sqrt_sq (hφ0 y)
  have hgder : ∀ x, DifferentiableAt ℝ φ x →
      HasDerivAt (fun y ↦ contractionProfile t (φ y)) (contractionSlope t (φ x) * deriv φ x) x :=
    fun x hx ↦ (hG (φ x)).comp x hx.hasDerivAt
  have hg : Continuous fun y ↦ contractionProfile t (φ y) := hGc.comp hc
  have hgp : Function.Periodic (fun y ↦ contractionProfile t (φ y)) 1 := fun x ↦ by
    simp only [hper x]
  have hg1 : ∀ x, |contractionProfile t (φ x)| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (contractionProfile_nonneg t _)]
    exact contractionProfile_le_one ht
  have hgC : ∀ x, |deriv (fun y ↦ contractionProfile t (φ y)) x| ≤ 2 / t * C₀ := by
    intro x
    have hC0 : 0 ≤ C₀ := (abs_nonneg _).trans (hC x)
    by_cases hx : DifferentiableAt ℝ φ x
    · rw [(hgder x hx).deriv, abs_mul]
      exact mul_le_mul (contractionSlope_abs_le ht) (hC x) (abs_nonneg _) (by positivity)
    · by_cases hgx : DifferentiableAt ℝ (fun y ↦ contractionProfile t (φ y)) x
      · rcases le_or_gt (φ x) t with hle | hlt
        · have hmin : IsLocalMin (fun y ↦ contractionProfile t (φ y)) x :=
            Eventually.of_forall fun y ↦ by
              change contractionProfile t (φ x) ≤ contractionProfile t (φ y)
              rw [contractionProfile_of_le ht hle]
              exact contractionProfile_nonneg t (φ y)
          rw [hmin.deriv_eq_zero, abs_zero]
          positivity
        · exfalso
          apply hx
          have hx0 : 0 < φ x := ht.trans hlt
          have hev : ∀ᶠ y in 𝓝 x, t < φ y :=
            continuousAt_const.eventually_lt hc.continuousAt hlt
          have e : φ =ᶠ[𝓝 x] fun y ↦ t / (1 - √(contractionProfile t (φ y))) :=
            hev.mono fun y hy ↦ by
              have hy0 : 0 < φ y := ht.trans hy
              have hb : 0 ≤ 1 - t / φ y := by
                rw [sub_nonneg, div_le_one hy0]
                exact hy.le
              dsimp only
              rw [contractionProfile, max_eq_right hy.le, Real.sqrt_sq hb, sub_sub_cancel,
                div_div_eq_mul_div, mul_comm t (φ y), mul_div_assoc, div_self ht.ne', mul_one]
          have hb : 0 < 1 - t / φ x := by
            rw [sub_pos, div_lt_one hx0]
            exact hlt
          have hpos : contractionProfile t (φ x) ≠ 0 := by
            rw [contractionProfile, max_eq_right hlt.le]
            positivity
          have hden : 1 - √(contractionProfile t (φ x)) ≠ 0 := by
            rw [contractionProfile, max_eq_right hlt.le, Real.sqrt_sq hb.le]
            have : 0 < t / φ x := div_pos ht hx0
            linarith
          exact e.differentiableAt_iff.2
            ((differentiableAt_const t).div ((hgx.sqrt hpos).const_sub 1) hden)
      · rw [deriv_zero_of_not_differentiableAt hgx, abs_zero]
        positivity
  have hae : ∀ᵐ x ∂volume, x ∉ S := measure_eq_zero_iff_ae_notMem.1 (hS.measure_zero volume)
  have hpoint : ∀ x ∉ S,
      deriv (fun y ↦ contractionProfile t (φ y)) x ^ 2 * φ x ^ 2
        + contractionProfile t (φ x) * deriv (fun y ↦ contractionProfile t (φ y)) x
          * deriv (fun y ↦ φ y ^ 2) x
      = deriv φ x ^ 2 * ((φ x * contractionSlope t (φ x) + contractionProfile t (φ x)) ^ 2
          - contractionProfile t (φ x) ^ 2) := by
    intro x hx
    have hφd := (hd x hx).hasDerivAt
    have e2 : (fun y ↦ φ y ^ 2) = φ * φ := funext fun y ↦ by rw [Pi.mul_apply, sq]
    rw [(hgder x (hd x hx)).deriv, e2, (hφd.mul hφd).deriv]
    ring
  have hbound : ∀ x ∉ S, |deriv (fun y ↦ contractionProfile t (φ y)) x ^ 2 * φ x ^ 2
        + contractionProfile t (φ x) * deriv (fun y ↦ contractionProfile t (φ y)) x
          * deriv (fun y ↦ φ y ^ 2) x| ≤ C₀ ^ 2 := by
    intro x hx
    rw [hpoint x hx]
    have hc1 := contractionProfile_contraction ht (hφ0 x)
    have hG0 := contractionProfile_nonneg t (φ x)
    have hG1 : contractionProfile t (φ x) ≤ 1 := contractionProfile_le_one ht
    have hG2 : contractionProfile t (φ x) ^ 2 ≤ 1 := by nlinarith
    have hd2 : deriv φ x ^ 2 ≤ C₀ ^ 2 := by
      have h1 := hC x
      have h2 := abs_nonneg (deriv φ x)
      rw [← sq_abs (deriv φ x)]
      nlinarith
    have a1 := mul_le_mul_of_nonneg_left hc1 (sq_nonneg (deriv φ x))
    have a2 := mul_le_mul_of_nonneg_left hG2 (sq_nonneg (deriv φ x))
    have a3 := mul_nonneg (sq_nonneg (deriv φ x))
      (sq_nonneg (φ x * contractionSlope t (φ x) + contractionProfile t (φ x)))
    have a4 := mul_nonneg (sq_nonneg (deriv φ x)) (sq_nonneg (contractionProfile t (φ x)))
    rw [abs_le]
    constructor <;> nlinarith [a1, a2, a3, a4, hd2]
  have hE : IntervalIntegrable (fun x ↦ deriv (fun y ↦ contractionProfile t (φ y)) x ^ 2
      * φ x ^ 2 + contractionProfile t (φ x) * deriv (fun y ↦ contractionProfile t (φ y)) x
        * deriv (fun y ↦ φ y ^ 2) x) volume 0 1 := by
    refine (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ C₀ ^ 2) volume 0 1).mono_fun'
      ?_ ?_
    · exact ((((measurable_deriv (fun y ↦ contractionProfile t (φ y))).pow_const 2).mul
        (hc.measurable.pow_const 2)).add ((hg.measurable.mul
        (measurable_deriv (fun y ↦ contractionProfile t (φ y)))).mul
        (measurable_deriv (fun y ↦ φ y ^ 2)))).aestronglyMeasurable
    · exact (ae_restrict_of_ae hae).mono fun x hx ↦ by
        dsimp only
        rw [Real.norm_eq_abs]
        exact hbound x hx
  have hW : IntervalIntegrable (fun x ↦ (1 - contractionProfile t (φ x) ^ 2)
      * deriv (fun y ↦ √(φ y ^ 2)) x ^ 2) volume 0 1 := by
    rw [hsq]
    refine (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ C₀ ^ 2) volume 0 1).mono_fun'
      ?_ ?_
    · exact (((hg.measurable.pow_const 2).const_sub 1).mul
        ((measurable_deriv φ).pow_const 2)).aestronglyMeasurable
    · refine Eventually.of_forall fun x ↦ ?_
      have hG0 := contractionProfile_nonneg t (φ x)
      have hG1 : contractionProfile t (φ x) ≤ 1 := contractionProfile_le_one ht
      have hd2 : deriv φ x ^ 2 ≤ C₀ ^ 2 := by
        have h1 := hC x
        have h2 := abs_nonneg (deriv φ x)
        rw [← sq_abs (deriv φ x)]
        nlinarith
      have h3 : 0 ≤ 1 - contractionProfile t (φ x) ^ 2 := by nlinarith
      have h4 : 1 - contractionProfile t (φ x) ^ 2 ≤ 1 := by nlinarith
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h3 (sq_nonneg _))]
      nlinarith [mul_le_mul h4 hd2 (sq_nonneg _) zero_le_one]
  have hpt : ∀ x ∉ S, deriv (fun y ↦ contractionProfile t (φ y)) x ^ 2 * φ x ^ 2
      + contractionProfile t (φ x) * deriv (fun y ↦ contractionProfile t (φ y)) x
        * deriv (fun y ↦ φ y ^ 2) x
      ≤ (1 - contractionProfile t (φ x) ^ 2) * deriv (fun y ↦ √(φ y ^ 2)) x ^ 2 := by
    intro x hx
    rw [hpoint x hx, hsq]
    have hc1 := contractionProfile_contraction ht (hφ0 x)
    have a1 := mul_le_mul_of_nonneg_left hc1 (sq_nonneg (deriv φ x))
    nlinarith [a1]
  exact jointLattice_of_contraction hper hS hg hgp
    (fun x hx ↦ (hgder x (hd x hx)).differentiableAt) hg1 hgC hS hE hW hpt h

end LiebThirringSum

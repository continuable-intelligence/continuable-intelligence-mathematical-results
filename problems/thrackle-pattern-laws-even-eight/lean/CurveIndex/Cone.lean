import CurveIndex.Jump

/-!
# Cones at a point of a regular arc

Notation: `ρ : ℝ → ℂ` is an arc, `v = ρ'(s₀)`, and for `θ > 0` the closed cone at `ρ s₀` on the side
`ε ∈ {1, -1}` of the tangent is `{z : θ ‖z - ρ s₀‖ ≤ ε · cross v (z - ρ s₀)}`.

* `exists_cone_avoid`: near `ρ s₀`, the only point of the arc `ρ[0, 1]` in the double cone `θ ‖z - ρ
  s₀‖ ≤ |cross v (z - ρ s₀)|` is the apex (the local collar of Filkovic's Lemma 2.6).
* `exists_arrival`: a curve `α` through a point at `t₀`, transverse there to `v` (`cross v α'(t₀) ≠
  0`), lies near `t₀` in the double cone, on the side of the sign of `(t - t₀) · cross v α'(t₀)`.
* `exists_collar_cone`: the one-sided collar `{ρ s + u · i ρ'(s) : ε u ≤ 0}` near `s₀` meets the
  cone on the side `ε` only at the apex.
-/

namespace CurveIndex

open Set Complex Filter Topology
open scoped Real

noncomputable section

/-- **Cone lemma.** In a small ball about `ρ s₀`, the only point of the arc `ρ[0, 1]` in the cone
`θ ‖z - ρ s₀‖ ≤ |cross ρ'(s₀) (z - ρ s₀)|` is the apex. -/
theorem exists_cone_avoid {ρ : ℝ → ℂ} (hρ : ContinuousOn ρ (Icc 0 1)) (hinj : InjOn ρ (Icc 0 1))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) {v : ℂ} (hd : HasDerivAt ρ v s₀) (hv : v ≠ 0)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ r₀ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ‖ρ s - ρ s₀‖ < r₀ →
      θ * ‖ρ s - ρ s₀‖ ≤ |cross v (ρ s - ρ s₀)| → s = s₀ := by
  have ha : 0 < ‖v‖ := norm_pos_iff.2 hv
  set κ := min (‖v‖ / 2) (θ / 4) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ1 : κ ≤ ‖v‖ / 2 := min_le_left _ _
  have hκ2 : κ ≤ θ / 4 := min_le_right _ _
  obtain ⟨η, hη, hest⟩ := exists_deriv_bound hd hκ0
  obtain ⟨m, hm, hfar⟩ := exists_far hρ hη
    (fun t ht h => hinj ht hs₀ h)
  refine ⟨m, hm, fun s hs hlt hcone => ?_⟩
  have hclose : |s - s₀| < η := by
    by_contra hge
    exact absurd (hfar s hs (not_lt.1 hge)) (not_le.2 hlt)
  have hE := hest s hclose
  set E := ρ s - ρ s₀ - (s - s₀) • v with hEdef
  have hsplit : ρ s - ρ s₀ = (s - s₀) • v + E := by rw [hEdef]; abel
  have hcross : cross v (ρ s - ρ s₀) = cross v E := by
    rw [hsplit, cross_add, real_smul, cross_ofReal_mul, cross_self, mul_zero, zero_add]
  have hc1 : |cross v (ρ s - ρ s₀)| ≤ ‖v‖ * (κ * |s - s₀|) := by
    rw [hcross]; exact (abs_cross_le v E).trans (mul_le_mul_of_nonneg_left hE (norm_nonneg v))
  have hlow : (‖v‖ - κ) * |s - s₀| ≤ ‖ρ s - ρ s₀‖ := by
    have h1 : ‖(s - s₀) • v‖ = |s - s₀| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h2 : ‖(s - s₀) • v‖ ≤ ‖ρ s - ρ s₀‖ + ‖E‖ := by
      have : (s - s₀) • v = (ρ s - ρ s₀) - E := by rw [hsplit]; abel
      rw [this]; exact norm_sub_le _ _
    nlinarith
  have hfinal : θ * ((‖v‖ - κ) * |s - s₀|) ≤ ‖v‖ * (κ * |s - s₀|) :=
    (mul_le_mul_of_nonneg_left hlow hθ.le).trans (hcone.trans hc1)
  -- the coefficient of `|s - s₀|` on the left exceeds the one on the right by at least `θ ‖v‖ / 4`
  have h3 : θ * κ ≤ θ * (‖v‖ / 2) := mul_le_mul_of_nonneg_left hκ1 hθ.le
  have h4 : ‖v‖ * κ ≤ ‖v‖ * (θ / 4) := mul_le_mul_of_nonneg_left hκ2 (norm_nonneg v)
  have h7 : 0 < θ * (‖v‖ - κ) - ‖v‖ * κ := by nlinarith [mul_pos hθ ha]
  have h6 : (θ * (‖v‖ - κ) - ‖v‖ * κ) * |s - s₀| ≤ 0 := by nlinarith
  have habs : |s - s₀| ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) h7
  linarith [abs_nonneg (s - s₀), abs_eq_zero.1 (le_antisymm habs (abs_nonneg _))]

/-- The cross product of `v` with `(d + u i) v` is `u ‖v‖²`. -/
theorem cross_mul_self (v : ℂ) (d u : ℝ) :
    cross v (((d : ℂ) + (u : ℂ) * I) * v) = u * ‖v‖ ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]
  simp only [cross, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

/-- **Arrival at a transverse crossing.** A curve `α` with `HasDerivAt α w t₀` and
`cross v w ≠ 0` lies, for `t` near `t₀`, in the double cone `θ ‖z - α t₀‖ ≤ |cross v (z - α t₀)|`,
on the side of the sign of `(t - t₀) · cross v w`. The opening is
`θ = |cross v w| / (2 (‖w‖ + 1))`. -/
theorem exists_arrival {α : ℝ → ℂ} {v w : ℂ} {t₀ : ℝ} (hd : HasDerivAt α w t₀)
    (htr : cross v w ≠ 0) :
    ∃ θ > 0, ∃ η > 0, ∀ t, 0 < |t - t₀| → |t - t₀| < η →
      θ * ‖α t - α t₀‖ ≤ |cross v (α t - α t₀)| ∧
        0 < (t - t₀) * cross v w * cross v (α t - α t₀) := by
  set c := cross v w with hc
  have hc0 : 0 < |c| := abs_pos.2 htr
  set κ := min 1 (|c| / (2 * (‖v‖ + 1))) with hκ
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκ2 : κ ≤ |c| / (2 * (‖v‖ + 1)) := min_le_right _ _
  have hvκ : ‖v‖ * κ ≤ |c| / 2 := by
    have h1 : ‖v‖ * κ ≤ (‖v‖ + 1) * (|c| / (2 * (‖v‖ + 1))) :=
      mul_le_mul (by linarith) hκ2 hκ0.le (by positivity)
    have h2 : (‖v‖ + 1) * (|c| / (2 * (‖v‖ + 1))) = |c| / 2 := by
      field_simp
    linarith
  obtain ⟨η, hη, hest⟩ := exists_deriv_bound hd hκ0
  refine ⟨|c| / (2 * (‖w‖ + 1)), by positivity, η, hη, fun t ht0 htη => ?_⟩
  have hE := hest t htη
  set d := t - t₀ with hd'
  set E := α t - α t₀ - d • w with hEdef
  have hsplit : α t - α t₀ = d • w + E := by rw [hEdef]; abel
  have hcross : cross v (α t - α t₀) = d * c + cross v E := by
    rw [hsplit, cross_add, real_smul, cross_ofReal_mul]
  have hcE : |cross v E| ≤ |c| / 2 * |d| := by
    refine (abs_cross_le v E).trans ?_
    calc ‖v‖ * ‖E‖ ≤ ‖v‖ * (κ * |d|) := mul_le_mul_of_nonneg_left hE (norm_nonneg v)
      _ = (‖v‖ * κ) * |d| := by ring
      _ ≤ |c| / 2 * |d| := mul_le_mul_of_nonneg_right hvκ (abs_nonneg d)
  have hnorm : ‖α t - α t₀‖ ≤ (‖w‖ + 1) * |d| := by
    rw [hsplit]
    calc ‖d • w + E‖ ≤ ‖d • w‖ + ‖E‖ := norm_add_le _ _
      _ ≤ |d| * ‖w‖ + κ * |d| := by rw [norm_smul, Real.norm_eq_abs]; linarith
      _ ≤ (‖w‖ + 1) * |d| := by nlinarith [abs_nonneg d]
  have hdc : |d * c| = |d| * |c| := abs_mul d c
  have hlow : |c| / 2 * |d| ≤ |cross v (α t - α t₀)| := by
    rw [hcross]
    have := abs_sub_abs_le_abs_sub (d * c) (-cross v E)
    rw [sub_neg_eq_add, abs_neg] at this
    nlinarith
  constructor
  · calc |c| / (2 * (‖w‖ + 1)) * ‖α t - α t₀‖
        ≤ |c| / (2 * (‖w‖ + 1)) * ((‖w‖ + 1) * |d|) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = |c| / 2 * |d| := by field_simp
      _ ≤ |cross v (α t - α t₀)| := hlow
  · rw [hcross]
    have hdc2 : 0 < (d * c) ^ 2 := by
      have : 0 < |d * c| := by rw [hdc]; positivity
      rw [← sq_abs]; positivity
    have hb : |d * c * cross v E| ≤ |d * c| * (|c| / 2 * |d|) := by
      rw [abs_mul (d * c)]; exact mul_le_mul_of_nonneg_left hcE (abs_nonneg _)
    have hsq : |d * c| * (|c| / 2 * |d|) = (d * c) ^ 2 / 2 := by
      rw [← sq_abs (d * c), hdc]; ring
    have := neg_abs_le (d * c * cross v E)
    nlinarith

/-- **The one-sided collar avoids the opposite cone.** For a `C¹` map `ρ` with `ρ'(s₀) ≠ 0` and an
opening `θ > 0` there is `δ₀ > 0` such that for `|s - s₀| < δ₀`, a side `ε ∈ {1, -1}` and
any `u` with `ε u ≤ 0`, the point `z = ρ s + u · i ρ'(s)` lies in the cone
`θ ‖z - ρ s₀‖ ≤ ε · cross ρ'(s₀) (z - ρ s₀)` only if `s = s₀` and `u = 0`.
No bound on `u` and no injectivity of `ρ` is needed. -/
theorem exists_collar_cone {ρ : ℝ → ℂ} (hρ : ContDiff ℝ 1 ρ) {s₀ : ℝ} (hv : deriv ρ s₀ ≠ 0)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ₀ > 0, ∀ s, |s - s₀| < δ₀ → ∀ ε u : ℝ, |ε| = 1 → ε * u ≤ 0 →
      θ * ‖ρ s + u * I * deriv ρ s - ρ s₀‖ ≤
        ε * cross (deriv ρ s₀) (ρ s + u * I * deriv ρ s - ρ s₀) → s = s₀ ∧ u = 0 := by
  set v := deriv ρ s₀ with hvdef
  set a := ‖v‖ with hadef
  have ha : 0 < a := norm_pos_iff.2 hv
  set κ := min (a / 2) (min (θ / 4) (a ^ 2 / (4 * θ))) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hκ1 : κ ≤ a / 2 := min_le_left _ _
  have hκ2 : κ ≤ θ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ3 : κ ≤ a ^ 2 / (4 * θ) := (min_le_right _ _).trans (min_le_right _ _)
  have hθκ : θ * κ ≤ a ^ 2 / 4 := by
    have := mul_le_mul_of_nonneg_left hκ3 hθ.le
    rwa [show θ * (a ^ 2 / (4 * θ)) = a ^ 2 / 4 by field_simp] at this
  have hd : HasDerivAt ρ v s₀ := (hρ.differentiable one_ne_zero s₀).hasDerivAt
  obtain ⟨η₁, hη₁, hest⟩ := exists_deriv_bound hd hκ0
  obtain ⟨η₂, hη₂, hcont⟩ := Metric.continuous_iff.1 (hρ.continuous_deriv le_rfl) s₀ κ hκ0
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun s hs ε u hε hεu hcone => ?_⟩
  have hs1 : |s - s₀| < η₁ := hs.trans_le (min_le_left _ _)
  have hs2 : dist s s₀ < η₂ := by rw [Real.dist_eq]; exact hs.trans_le (min_le_right _ _)
  set d := s - s₀ with hddef
  set E₁ := ρ s - ρ s₀ - d • v with hE₁
  set E₂ := deriv ρ s - v with hE₂
  have hb₁ : ‖E₁‖ ≤ κ * |d| := hest s hs1
  have hb₂ : ‖E₂‖ ≤ κ := by
    have := hcont s hs2; rw [dist_eq_norm] at this; exact this.le
  have hz : ρ s + u * I * deriv ρ s - ρ s₀ =
      ((d : ℂ) + (u : ℂ) * I) * v + E₁ + (u : ℂ) * I * E₂ := by
    rw [hE₁, hE₂, real_smul]; ring
  rw [hz] at hcone
  -- upper bound of the signed cross product
  have hcr : cross v (((d : ℂ) + (u : ℂ) * I) * v + E₁ + (u : ℂ) * I * E₂) =
      u * a ^ 2 + cross v E₁ + cross v ((u : ℂ) * I * E₂) := by
    rw [cross_add, cross_add, cross_mul_self]
  have hX : |cross v E₁| ≤ a * (κ * |d|) :=
    (abs_cross_le v E₁).trans (mul_le_mul_of_nonneg_left hb₁ ha.le)
  have hnY : ‖(u : ℂ) * I * E₂‖ = |u| * ‖E₂‖ := by
    rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  have hY : |cross v ((u : ℂ) * I * E₂)| ≤ a * (|u| * κ) := by
    refine (abs_cross_le v _).trans (mul_le_mul_of_nonneg_left ?_ ha.le)
    rw [hnY]; exact mul_le_mul_of_nonneg_left hb₂ (abs_nonneg u)
  have hεu' : ε * u = -|u| := by
    have h1 : |ε * u| = |u| := by rw [abs_mul, hε, one_mul]
    rw [abs_of_nonpos hεu] at h1; linarith
  have hεX : ε * cross v E₁ ≤ |cross v E₁| := by
    have := le_abs_self (ε * cross v E₁); rwa [abs_mul, hε, one_mul] at this
  have hεY : ε * cross v ((u : ℂ) * I * E₂) ≤ |cross v ((u : ℂ) * I * E₂)| := by
    have := le_abs_self (ε * cross v ((u : ℂ) * I * E₂)); rwa [abs_mul, hε, one_mul] at this
  have hup : ε * cross v (((d : ℂ) + (u : ℂ) * I) * v + E₁ + (u : ℂ) * I * E₂) ≤
      -(|u| * a ^ 2) + a * (κ * |d|) + a * (|u| * κ) := by
    rw [hcr, mul_add, mul_add, ← mul_assoc, hεu']
    linarith
  -- lower bound of the norm
  have hmain : |d| * a ≤ ‖((d : ℂ) + (u : ℂ) * I) * v‖ := by
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ ha.le
    have h' := abs_re_le_norm ((d : ℂ) + (u : ℂ) * I)
    simpa using h'
  have hlow : |d| * a - κ * |d| - |u| * κ ≤
      ‖((d : ℂ) + (u : ℂ) * I) * v + E₁ + (u : ℂ) * I * E₂‖ := by
    have h1 := norm_sub_le (((d : ℂ) + (u : ℂ) * I) * v + E₁ + (u : ℂ) * I * E₂)
      (E₁ + (u : ℂ) * I * E₂)
    have h2 := norm_add_le E₁ ((u : ℂ) * I * E₂)
    have h3 : ((d : ℂ) + (u : ℂ) * I) * v + E₁ + (u : ℂ) * I * E₂ - (E₁ + (u : ℂ) * I * E₂) =
        ((d : ℂ) + (u : ℂ) * I) * v := by ring
    rw [h3] at h1
    have h4 : ‖(u : ℂ) * I * E₂‖ ≤ |u| * κ := by
      rw [hnY]; exact mul_le_mul_of_nonneg_left hb₂ (abs_nonneg u)
    linarith
  have hkey : θ * (|d| * a - κ * |d| - |u| * κ) ≤
      -(|u| * a ^ 2) + a * (κ * |d|) + a * (|u| * κ) :=
    ((mul_le_mul_of_nonneg_left hlow hθ.le).trans hcone).trans hup
  -- both coefficients are positive
  have hA : θ * a / 4 ≤ θ * a - θ * κ - a * κ := by
    have h1 : θ * κ ≤ θ * (a / 2) := mul_le_mul_of_nonneg_left hκ1 hθ.le
    have h2 : a * κ ≤ a * (θ / 4) := mul_le_mul_of_nonneg_left hκ2 ha.le
    nlinarith
  have hB : a ^ 2 / 4 ≤ a ^ 2 - a * κ - θ * κ := by
    have h1 : a * κ ≤ a * (a / 2) := mul_le_mul_of_nonneg_left hκ1 ha.le
    nlinarith
  have hsum : (θ * a - θ * κ - a * κ) * |d| + (a ^ 2 - a * κ - θ * κ) * |u| ≤ 0 := by
    nlinarith
  have hApos : 0 < θ * a - θ * κ - a * κ := lt_of_lt_of_le (by positivity) hA
  have hBpos : 0 < a ^ 2 - a * κ - θ * κ := lt_of_lt_of_le (by positivity) hB
  have hdu : 0 ≤ (θ * a - θ * κ - a * κ) * |d| := mul_nonneg hApos.le (abs_nonneg d)
  have huu : 0 ≤ (a ^ 2 - a * κ - θ * κ) * |u| := mul_nonneg hBpos.le (abs_nonneg u)
  have hd0 : |d| ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hApos
  have hu0 : |u| ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hBpos
  exact ⟨by linarith [abs_nonneg d, abs_eq_zero.1 (le_antisymm hd0 (abs_nonneg d))],
    abs_eq_zero.1 (le_antisymm hu0 (abs_nonneg u))⟩

end

end CurveIndex

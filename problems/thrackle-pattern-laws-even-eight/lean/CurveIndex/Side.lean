import CurveIndex.Tube
import CurveIndex.Cone

/-!
# Sides of the arc away from the legs

* `exists_side_const`: along a stretch `ρ[s₁, s₂]` near which the closed curve `γ` has only points
  of the arc `ρ`, the index on either side, `ρ s + u i ρ'(s)` with `0 < |u| ≤ h₀`, is the same at
  `s₁` and `s₂`.
* `exists_end_side`: a curve `B` that crosses the arc transversally at `Q = ρ s_Q = B t_Q`, where
  `γ` has near `Q` only points of the arc, has at `B (t_Q + τ η)` (`τ = ±1`, small `η`) the index of
  the normal point `Q + ε h i ρ'(s_Q)` on the side `ε` with `ε τ cross ρ'(s_Q) B'(t_Q) > 0`: both
  lie in an open cone at `Q` that `γ` misses, and the cone is convex.
-/

namespace CurveIndex

open Set Complex Filter Topology
open scoped Real

noncomputable section

/-- **The index is constant along a side of a stretch of the arc free of other parts of `γ`.** -/
theorem exists_side_const {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1)
    {ρ : ℝ → ℂ} (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) {s₁ s₂ : ℝ} (h1 : 0 ≤ s₁) (h12 : s₁ ≤ s₂)
    (h2 : s₂ ≤ 1) {R : ℝ} (hR : 0 < R)
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc s₁ s₂, ‖γ t - ρ s‖ < R →
      ∃ s' ∈ Icc (0 : ℝ) 1, γ t = ρ s') :
    ∃ h₀ > 0, ∀ u : ℝ, 0 < |u| → |u| ≤ h₀ →
      ind γ (ρ s₁ + u * I * deriv ρ s₁) = ind γ (ρ s₂ + u * I * deriv ρ s₂) := by
  obtain ⟨hT, hT0, htube⟩ := exists_tube hρ hinj hreg
  obtain ⟨m, hm, M, hmM⟩ := exists_deriv_norm_bounds hρ hreg
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hmM 0 (left_mem_Icc.2 zero_le_one)).2
  refine ⟨min hT (R / (2 * (M + 1))), lt_min hT0 (by positivity), fun u hu0 hu => ?_⟩
  have huT : |u| ≤ hT := hu.trans (min_le_left _ _)
  have huR : |u| ≤ R / (2 * (M + 1)) := hu.trans (min_le_right _ _)
  have hmiss : ∀ s ∈ Icc s₁ s₂, ∀ u' ∈ ({u} : Set ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      γ t ≠ ρ s + u' * I * deriv ρ s := by
    intro s hs u' hu' t ht heq
    rw [mem_singleton_iff] at hu'
    subst hu'
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨h1.trans hs.1, hs.2.trans h2⟩
    have hnear : ‖γ t - ρ s‖ < R := by
      rw [heq, add_sub_cancel_left, norm_mul, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_eq_abs]
      calc |u'| * ‖deriv ρ s‖ ≤ R / (2 * (M + 1)) * M :=
            mul_le_mul huR (hmM s hs01).2 (norm_nonneg _) (by positivity)
        _ < R := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
    obtain ⟨s', hs', hγs'⟩ := hloc t ht s hs hnear
    obtain ⟨h0, -⟩ := htube s hs01 s' hs' u' huT (heq.symm.trans hγs')
    rw [h0, abs_zero] at hu0
    exact lt_irrefl 0 hu0
  exact ind_eq_on_strip hγ hcl hρ isPreconnected_singleton hmiss ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩
    (mem_singleton u) (mem_singleton u)

/-- An open cone at `Q` on the side `ε` of `v`, intersected with a ball, is convex: a point of the
segment between two of its points is in it. -/
theorem mem_cone_of_mem_segment {Q v a b z : ℂ} {θ ε m : ℝ}
    (ha : θ * ‖a - Q‖ < ε * cross v (a - Q)) (hb : θ * ‖b - Q‖ < ε * cross v (b - Q))
    (ham : ‖a - Q‖ < m) (hbm : ‖b - Q‖ < m) (hz : z ∈ segment ℝ a b) (hθ : 0 ≤ θ) :
    θ * ‖z - Q‖ < ε * cross v (z - Q) ∧ ‖z - Q‖ < m := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hz
  have hzQ : p • a + q • b - Q = (p : ℂ) * (a - Q) + (q : ℂ) * (b - Q) := by
    rw [real_smul, real_smul]
    have : (p : ℂ) + q = 1 := by exact_mod_cast hpq
    linear_combination Q * this
  rw [hzQ]
  have hn : ‖(p : ℂ) * (a - Q) + (q : ℂ) * (b - Q)‖ ≤ p * ‖a - Q‖ + q * ‖b - Q‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hp, abs_of_nonneg hq]
  have hc : cross v ((p : ℂ) * (a - Q) + (q : ℂ) * (b - Q)) =
      p * cross v (a - Q) + q * cross v (b - Q) := by
    rw [cross_add, cross_ofReal_mul, cross_ofReal_mul]
  rw [hc]
  constructor
  · have e1 := mul_le_mul_of_nonneg_left hn hθ
    have e2 : p * (θ * ‖a - Q‖) ≤ p * (ε * cross v (a - Q)) :=
      mul_le_mul_of_nonneg_left ha.le hp
    have e3 : q * (θ * ‖b - Q‖) ≤ q * (ε * cross v (b - Q)) :=
      mul_le_mul_of_nonneg_left hb.le hq
    rcases eq_or_lt_of_le hp with hp0 | hp0
    · have hq1 : q = 1 := by linarith
      subst hq1
      rw [← hp0] at e1 ⊢
      nlinarith
    · have e2' : p * (θ * ‖a - Q‖) < p * (ε * cross v (a - Q)) := mul_lt_mul_of_pos_left ha hp0
      nlinarith
  · calc ‖(p : ℂ) * (a - Q) + (q : ℂ) * (b - Q)‖ ≤ p * ‖a - Q‖ + q * ‖b - Q‖ := hn
      _ < m := by
        rcases eq_or_lt_of_le hp with hp0 | hp0
        · have hq1 : q = 1 := by linarith
          rw [← hp0, hq1]; linarith
        · have e1 := mul_lt_mul_of_pos_left ham hp0
          have e2 := mul_le_mul_of_nonneg_left hbm.le hq
          have e3 : p * m + q * m = m := by rw [← add_mul, hpq, one_mul]
          linarith

/-- **The end of a crossing curve and the normal point on its side have the same index.** -/
theorem exists_end_side {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1)
    {ρ : ℝ → ℂ} (hρc : ContinuousOn ρ (Icc 0 1)) (hinj : InjOn ρ (Icc 0 1)) {sQ : ℝ}
    (hsQ : sQ ∈ Icc (0 : ℝ) 1) {v : ℂ} (hd : HasDerivAt ρ v sQ) (hv : v ≠ 0) {R : ℝ}
    (hR : 0 < R)
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - ρ sQ‖ < R → ∃ s' ∈ Icc (0 : ℝ) 1, γ t = ρ s')
    {B : ℝ → ℂ} {tQ : ℝ} {w : ℂ} (hB : B tQ = ρ sQ) (hBd : HasDerivAt B w tQ)
    (htr : cross v w ≠ 0) {ε τ : ℝ} (hε : |ε| = 1) (hτ : |τ| = 1) (hετ : 0 < ε * τ * cross v w) :
    ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀,
      ind γ (B (tQ + τ * η)) = ind γ (ρ sQ + ((ε * h : ℝ) : ℂ) * I * v) := by
  obtain ⟨θB, hθB, ηB, hηB, harr⟩ := exists_arrival (v := v) hBd htr
  have ha : 0 < ‖v‖ := norm_pos_iff.2 hv
  set θ := min (θB / 2) (‖v‖ / 2) with hθdef
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  have hθ1 : θ ≤ θB / 2 := min_le_left _ _
  have hθ2 : θ ≤ ‖v‖ / 2 := min_le_right _ _
  obtain ⟨r₀, hr₀, havoid⟩ := exists_cone_avoid hρc hinj hsQ hd hv hθ
  set m := min R r₀ with hmdef
  have hm : 0 < m := lt_min hR hr₀
  obtain ⟨ηc, hηc, hcont⟩ := Metric.continuousAt_iff.1 hBd.continuousAt m hm
  have hττ : τ * τ = 1 := by rw [← abs_mul_abs_self τ, hτ, one_mul]
  have hεε : ε * ε = 1 := by rw [← abs_mul_abs_self ε, hε, one_mul]
  refine ⟨min ηB ηc, lt_min hηB hηc, fun η hη => ?_⟩
  obtain ⟨hη0, hη'⟩ := hη
  refine ⟨m / (2 * (‖v‖ + 1)), by positivity, fun h hh => ?_⟩
  obtain ⟨hh0, hh'⟩ := hh
  set Q := ρ sQ with hQ
  set a := B (tQ + τ * η) with hadef
  set b := Q + ((ε * h : ℝ) : ℂ) * I * v with hbdef
  -- the end of `B` is in the open cone
  have hdt : |tQ + τ * η - tQ| = η := by
    rw [add_sub_cancel_left, abs_mul, hτ, one_mul, abs_of_pos hη0]
  obtain ⟨hcone, hsign⟩ := harr (tQ + τ * η) (by rw [hdt]; exact hη0)
    (by rw [hdt]; exact hη'.trans_le (min_le_left _ _))
  rw [hB] at hcone hsign
  rw [add_sub_cancel_left] at hsign
  rw [← hadef] at hcone hsign
  have hpos : 0 < ε * cross v (a - Q) := by
    have key : 0 < (ε * τ * cross v w) * (τ * η * cross v w * cross v (a - Q)) :=
      mul_pos hετ hsign
    have e : (ε * τ * cross v w) * (τ * η * cross v w * cross v (a - Q)) =
        (ε * cross v (a - Q)) * (cross v w * cross v w * η) * (τ * τ) := by ring
    rw [e, hττ, mul_one] at key
    have hcc : 0 < cross v w * cross v w * η := by
      have := mul_self_pos.2 htr; positivity
    by_contra hn
    rw [not_lt] at hn
    have := mul_nonpos_of_nonpos_of_nonneg hn hcc.le
    linarith
  have habs : ε * cross v (a - Q) = |cross v (a - Q)| := by
    rw [← abs_of_pos hpos, abs_mul, hε, one_mul]
  have haQ : 0 < ‖a - Q‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    rw [h0, cross_zero_right, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hca : θ * ‖a - Q‖ < ε * cross v (a - Q) := by
    rw [habs]
    calc θ * ‖a - Q‖ ≤ θB / 2 * ‖a - Q‖ := mul_le_mul_of_nonneg_right hθ1 (norm_nonneg _)
      _ < θB * ‖a - Q‖ := by linarith [mul_pos hθB haQ]
      _ ≤ |cross v (a - Q)| := hcone
  have ham : ‖a - Q‖ < m := by
    have := hcont (show dist (tQ + τ * η) tQ < ηc by
      rw [Real.dist_eq, hdt]; exact hη'.trans_le (min_le_right _ _))
    rwa [dist_eq_norm, hB] at this
  -- the normal point is in the open cone
  have hbQ : b - Q = (((0 : ℝ) : ℂ) + ((ε * h : ℝ) : ℂ) * I) * v := by
    rw [hbdef]; push_cast; ring
  have hnb : ‖b - Q‖ = h * ‖v‖ := by
    rw [hbQ, norm_mul, ofReal_zero, zero_add, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_eq_abs, abs_mul, hε, one_mul, abs_of_pos hh0]
  have hcb : θ * ‖b - Q‖ < ε * cross v (b - Q) := by
    rw [hbQ, cross_mul_self, ← hbQ, hnb]
    have e : ε * (ε * h * ‖v‖ ^ 2) = h * ‖v‖ * ‖v‖ := by
      have : ε * (ε * h * ‖v‖ ^ 2) = (ε * ε) * h * ‖v‖ ^ 2 := by ring
      rw [this, hεε]; ring
    rw [e]
    have : θ * (h * ‖v‖) ≤ ‖v‖ / 2 * (h * ‖v‖) := mul_le_mul_of_nonneg_right hθ2 (by positivity)
    nlinarith [mul_pos hh0 ha]
  have hbm : ‖b - Q‖ < m := by
    rw [hnb]
    calc h * ‖v‖ ≤ m / (2 * (‖v‖ + 1)) * ‖v‖ := mul_le_mul_of_nonneg_right hh' ha.le
      _ < m := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  -- the segment from `a` to `b` misses `γ`
  refine ind_eq_of_segment hγ hcl fun z hz t ht heq => ?_
  obtain ⟨hzc, hzm⟩ := mem_cone_of_mem_segment hca hcb ham hbm hz hθ.le
  rw [← heq] at hzc hzm
  obtain ⟨s', hs', hγs'⟩ := hloc t ht (hzm.trans_le (min_le_left _ _))
  rw [hγs'] at hzc hzm
  have hle : θ * ‖ρ s' - Q‖ ≤ |cross v (ρ s' - Q)| := by
    refine hzc.le.trans ?_
    have := le_abs_self (ε * cross v (ρ s' - Q))
    rwa [abs_mul, hε, one_mul] at this
  have hs'Q := havoid s' hs' (hzm.trans_le (min_le_right _ _)) hle
  rw [hs'Q, sub_self, norm_zero, mul_zero, cross_zero_right, mul_zero] at hzc
  exact lt_irrefl 0 hzc

end

end CurveIndex

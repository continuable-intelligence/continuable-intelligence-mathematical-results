import CurveIndex.KTwo

/-!
Filković (arXiv:2612.01414v1), condition (K), (K2), equation (1), at the instances of a thrackled
cycle where `z` and `w` are adjacent: the edge `g` joining them is one leg of `A` and one leg of
`B`, and its two legs leave the cut arc `ρ` at the same point `ρ s₁`, on opposite sides. This is the
configuration excluded by contract C4 of `k2_hat_sides` (`u₁ ≠ s₁`). The positions of the two leg
ends in the cyclic order of Definition 2.4 still differ (`kpos s₁ ε` and `kpos s₁ (-ε)`), and the
count is the same law (`k2_hat_tie`); no tie-break of `<_r` is involved.

* `exists_end_side_cone`: `exists_end_side` when the closed curve has, near the end point, arc
  points and the points of a cone on the side opposite to the end of `B` (the leg of `A` at its
  foot);
* `exists_offset_const`: on the side opposite to that cone the index at the normal point at the foot
  equals the index at the normal point at `s₁ + δ` (the offset strip misses the curve);
* `cycInd_tie_window`: no position of Definition 2.4 lies between `kpos s₁ ε` and `kpos (s₁ + δ) ε`;
* `k2_hat_tie`: the signed crossing count of `σ` with `Â` is `cycInd p₁ p₂ q₁ - cycInd p₁ p₂ q₂`
  when `σ` starts at the foot `ρ s₁` of `ℓ₁` on the side opposite to `ℓ₁` (`q₁ ≠ p₁`).
-/

namespace ConwayThrackle.Draw

open Set Complex CurveIndex
open scoped Real

noncomputable section

/-- **The end of a crossing curve at a foot: arc points and a cone on the other side.** As
`exists_end_side`, with the cone `θL ‖z - Q‖ ≤ -ε cross v (z - Q)` of a leg on the side opposite to
the end of `B` allowed near `Q`. -/
theorem exists_end_side_cone {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1)
    {ρ : ℝ → ℂ} (hρc : ContinuousOn ρ (Icc 0 1)) (hinj : InjOn ρ (Icc 0 1)) {sQ : ℝ}
    (hsQ : sQ ∈ Icc (0 : ℝ) 1) {v : ℂ} (hd : HasDerivAt ρ v sQ) (hv : v ≠ 0) {R : ℝ}
    (hR : 0 < R)
    {B : ℝ → ℂ} {tQ : ℝ} {w : ℂ} (hB : B tQ = ρ sQ) (hBd : HasDerivAt B w tQ)
    (htr : cross v w ≠ 0) {ε τ : ℝ} (hε : |ε| = 1) (hτ : |τ| = 1) (hετ : 0 < ε * τ * cross v w)
    {θL : ℝ} (hθL : 0 ≤ θL)
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - ρ sQ‖ < R →
      (∃ s' ∈ Icc (0 : ℝ) 1, γ t = ρ s') ∨ θL * ‖γ t - ρ sQ‖ ≤ -ε * cross v (γ t - ρ sQ)) :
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
  rcases hloc t ht (hzm.trans_le (min_le_left _ _)) with ⟨s', hs', hγs'⟩ | hL
  · rw [hγs'] at hzc hzm
    have hle : θ * ‖ρ s' - Q‖ ≤ |cross v (ρ s' - Q)| := by
      refine hzc.le.trans ?_
      have := le_abs_self (ε * cross v (ρ s' - Q))
      rwa [abs_mul, hε, one_mul] at this
    have hs'Q := havoid s' hs' (hzm.trans_le (min_le_right _ _)) hle
    rw [hs'Q, sub_self, norm_zero, mul_zero, cross_zero_right, mul_zero] at hzc
    exact lt_irrefl 0 hzc
  · have e : -ε * cross v (γ t - Q) = -(ε * cross v (γ t - Q)) := by ring
    rw [e] at hL
    nlinarith [mul_nonneg hθL (norm_nonneg (γ t - Q)), mul_nonneg hθ.le (norm_nonneg (γ t - Q))]

/-- **The side opposite to a cone at the foot.** Near `P = ρ s_P` the closed curve `γ` has only
points of the arc and points of the cone `θ ‖z - P‖ ≤ -ε cross ρ'(s_P) (z - P)`. Then for small
`δ` and smaller `h` the normal points `ρ s + ε h i ρ'(s)`, `s ∈ [s_P, s_P + δ]`, miss `γ`, so the
index at the foot's normal point equals the index at `s_P + δ`. -/
theorem exists_offset_const {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1)
    {ρ : ℝ → ℂ} (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) {sP : ℝ} (hsP : sP ∈ Ioo (0 : ℝ) 1)
    {ε : ℝ} (hε : |ε| = 1) {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R)
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - ρ sP‖ < R →
      (∃ s ∈ Icc (0 : ℝ) 1, γ t = ρ s) ∨
        θ * ‖γ t - ρ sP‖ ≤ -ε * cross (deriv ρ sP) (γ t - ρ sP)) :
    ∃ δ₀ > 0, δ₀ ≤ 1 - sP ∧ ∀ δ ∈ Ioo 0 δ₀, ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀,
      ind γ (ρ sP + ((ε * h : ℝ) : ℂ) * I * deriv ρ sP) =
        ind γ (ρ (sP + δ) + ((ε * h : ℝ) : ℂ) * I * deriv ρ (sP + δ)) := by
  obtain ⟨hT, hT0, htube⟩ := exists_tube hρ hinj hreg
  have hv := hreg sP (Ioo_subset_Icc_self hsP)
  obtain ⟨δc, hδc, hcc⟩ := exists_collar_cone hρ hv hθ
  obtain ⟨m, hm, M, hmM⟩ := exists_deriv_norm_bounds hρ hreg
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hmM 0 (left_mem_Icc.2 zero_le_one)).2
  obtain ⟨δR, hδR, hcR⟩ := Metric.continuous_iff.1 hρ.continuous sP (R / 2) (by positivity)
  have hεε : ε * ε = 1 := by rw [← abs_mul_abs_self ε, hε, one_mul]
  refine ⟨min δc (min δR (1 - sP)), lt_min hδc (lt_min hδR (by linarith [hsP.2])),
    (min_le_right _ _).trans (min_le_right _ _), fun δ hδ => ?_⟩
  obtain ⟨hδ0, hδ'⟩ := hδ
  have hδc' : δ < δc := hδ'.trans_le (min_le_left _ _)
  have hδR' : δ < δR := hδ'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ1 : δ < 1 - sP := hδ'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨min hT (R / (2 * (M + 1))), lt_min hT0 (by positivity), fun h hh => ?_⟩
  obtain ⟨hh0, hh'⟩ := hh
  have hhT : h ≤ hT := hh'.trans (min_le_left _ _)
  have hhR : h ≤ R / (2 * (M + 1)) := hh'.trans (min_le_right _ _)
  have hεh : |ε * h| = h := by rw [abs_mul, hε, one_mul, abs_of_pos hh0]
  refine ind_eq_on_strip hγ hcl hρ (s₁ := sP) (s₂ := sP + δ) (U := {ε * h})
    isPreconnected_singleton ?_ ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ rfl rfl
  intro s hs u hu t ht he
  rw [mem_singleton_iff] at hu
  subst hu
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1, hsP.1], by linarith [hs.2]⟩
  have hsd : |s - sP| ≤ δ := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hnear : ‖ρ s + ((ε * h : ℝ) : ℂ) * I * deriv ρ s - ρ sP‖ < R := by
    have h1 : ‖ρ s - ρ sP‖ < R / 2 := by
      have := hcR s (by rw [Real.dist_eq]; exact hsd.trans_lt hδR')
      rwa [dist_eq_norm] at this
    have h2 : ‖((ε * h : ℝ) : ℂ) * I * deriv ρ s‖ ≤ h * M := by
      rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, hεh]
      exact mul_le_mul_of_nonneg_left (hmM s hsI).2 hh0.le
    have h3 : h * M < R / 2 := by
      calc h * M ≤ R / (2 * (M + 1)) * M := mul_le_mul_of_nonneg_right hhR hM0
        _ < R / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
    have e : ρ s + ((ε * h : ℝ) : ℂ) * I * deriv ρ s - ρ sP =
        (ρ s - ρ sP) + ((ε * h : ℝ) : ℂ) * I * deriv ρ s := by ring
    rw [e]
    linarith [norm_add_le (ρ s - ρ sP) (((ε * h : ℝ) : ℂ) * I * deriv ρ s)]
  rw [← he] at hnear
  rcases hloc t ht hnear with ⟨s', hs', hγs⟩ | hL
  · have := (htube s hsI s' hs' (ε * h) (by rw [hεh]; exact hhT) (he.symm.trans hγs)).1
    rw [this, abs_zero] at hεh
    linarith
  · rw [he] at hL
    have hc := hcc s (hsd.trans_lt hδc') (-ε) (ε * h) (by rw [abs_neg, hε])
      (by nlinarith) hL
    have := hc.2
    rw [this, abs_zero] at hεh
    linarith

/-- **No position between the foot and `s₁ + δ` on one side.** The other leg end `p₁` at the foot
lies on the other side, and the end `p₂` (an interior end at `s₂` with `|s₂ - s₁| > δ`, or a corner)
is outside the window. -/
theorem cycInd_tie_window {ρ ℓ : ℝ → ℂ} {s₁ s₂ δ ε p₂ : ℝ} (hs₁ : s₁ ∈ Ioo (0 : ℝ) 1)
    (hε : |ε| = 1) (hδ : 0 < δ) (hδ1 : s₁ + δ < 1) (hδ2 : δ < |s₂ - s₁|)
    (hP₂ : EndPos ρ ℓ 1 (-1) s₂ p₂) :
    cycInd (kpos s₁ (-ε)) p₂ (kpos (s₁ + δ) ε) = cycInd (kpos s₁ (-ε)) p₂ (kpos s₁ ε) := by
  have hs₂ : s₂ < s₁ ∨ s₁ + δ < s₂ := by
    rcases lt_abs.1 hδ2 with h | h
    · right; linarith
    · left; linarith
  have hp₂ : (∃ ε₂ : ℝ, |ε₂| = 1 ∧ p₂ = kpos s₂ ε₂ ∧ s₂ ∈ Ioo (0 : ℝ) 1) ∨
      p₂ ∈ Ioo (1 : ℝ) 2 ∨ p₂ ∈ Ioo (3 : ℝ) 4 := by
    rcases hP₂ with ⟨hs, -, ε₂, -, hε₂, -, rfl⟩ | ⟨-, hp⟩ | ⟨-, hp⟩
    · exact Or.inl ⟨ε₂, hε₂, rfl, hs⟩
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr hp)
  rcases (abs_eq zero_le_one).1 hε with rfl | rfl
  · rw [kpos_neg_one, kpos_one, kpos_one]
    refine (cycInd_eq_of_gap (by linarith) (Or.inr (by linarith [hs₁.2])) ?_).symm
    rcases hp₂ with ⟨ε₂, hε₂, rfl, hs⟩ | hp | hp
    · rcases (abs_eq zero_le_one).1 hε₂ with rfl | rfl
      · rw [kpos_one]; rcases hs₂ with h | h
        · exact Or.inl h
        · exact Or.inr h
      · rw [kpos_neg_one]; exact Or.inr (by linarith [hs.2])
    · exact Or.inr (by linarith [hp.1])
    · exact Or.inr (by linarith [hp.1])
  · rw [neg_neg, kpos_one, kpos_neg_one, kpos_neg_one]
    refine cycInd_eq_of_gap (by linarith) (Or.inl (by linarith [hs₁.2])) ?_
    rcases hp₂ with ⟨ε₂, hε₂, rfl, hs⟩ | hp | hp
    · rcases (abs_eq zero_le_one).1 hε₂ with rfl | rfl
      · rw [kpos_one]; exact Or.inl (by linarith [hs.2])
      · rw [kpos_neg_one]; rcases hs₂ with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
    · exact Or.inl (by linarith [hp.2])
    · exact Or.inr (by linarith [hp.1, hs₁.1])

/-- **(K2) when `B` starts at the foot of `ℓ₁` on the other side.**
`Â = hatCurve ℓ₁ ℓ₂ ρ s₁ s₂` with the hypotheses of `hat_ind_sides_all`, `ℓ₁` leaving the
interior point `ρ s₁`; the path `σ` leaves the same point `ρ s₁` with position `q₁ ≠ p₁` (the
side opposite to `ℓ₁`) and arrives at an
interior point `ρ u₂`, `u₂ ∉ {s₁, s₂}`; it meets `Â` at interior parameters as in contract C5.
Then the signed count of the crossings is `[q₁ ∈ (p₁, p₂)] - [q₂ ∈ (p₁, p₂)]`. -/
theorem k2_hat_tie {ℓ₁ ℓ₂ ρ σ : ℝ → ℂ} {s₁ s₂ p₁ p₂ u₂ q₁ q₂ : ℝ}
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1))
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs : s₁ ≠ s₂) (hs₁ : s₁ ∈ Ioo (0 : ℝ) 1)
    (h1 : ℓ₁ 0 = ρ s₁) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ s₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    (hP₁ : EndPos ρ ℓ₁ 0 1 s₁ p₁) (hP₂ : EndPos ρ ℓ₂ 1 (-1) s₂ p₂)
    (hσ : ContinuousOn σ (Icc 0 1)) (hu₂ : u₂ ∈ Ioo (0 : ℝ) 1) (hu₂s : u₂ ≠ s₁ ∧ u₂ ≠ s₂)
    (hσ0 : σ 0 = ρ s₁) (hσ1 : σ 1 = ρ u₂)
    (hQ₁ : EndPos ρ σ 0 1 s₁ q₁) (hpq : q₁ ≠ p₁) (hQ₂ : EndPos ρ σ 1 (-1) u₂ q₂)
    {τ : ℝ → ℝ} {v w : ℝ → ℂ} (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1)
    (hmeet : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      σ s = hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t → s ∈ S ∧ t = τ s)
    (hcross : ∀ s ∈ S, τ s ∈ Ioo (0 : ℝ) 1 ∧ σ s = hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ (τ s) ∧
      HasDerivAt (hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (v s) (τ s) ∧ HasDerivAt σ (w s) s ∧
      cross (v s) (w s) ≠ 0) :
    (∑ s ∈ S, if 0 < cross (v s) (w s) then (1 : ℤ) else -1) =
      cycInd p₁ p₂ q₁ - cycInd p₁ p₂ q₂ := by
  have hs₁I : s₁ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs₁
  have hs₂I := EndPos.mem_Icc hP₂
  have hγ := continuousOn_hatCurve hℓ₁ hℓ₂ hρ.continuous.continuousOn hs₁I hs₂I hz h2
  have hcl := hatCurve_closed (ℓ₂ := ℓ₂) (s₂ := s₂) h1
  obtain ⟨W, hW⟩ := hat_ind_sides_all hℓ₁ hℓ₂ hρ hinj hreg hs h1 hz h2 hm₁ hm₂ hP₁ hP₂
  refine k2_core hγ hcl hσ S hS hmeet hcross (W := W) ?_ ?_
  · -- the start of `σ` at the foot of `ℓ₁`
    have hnc : ∀ {ℓ : ℝ → ℂ} {p : ℝ}, EndPos ρ ℓ 0 1 s₁ p → s₁ ∈ Ioo (0 : ℝ) 1 ∧
        ∃ w : ℂ, ∃ ε : ℝ, HasDerivAt ℓ w 0 ∧ |ε| = 1 ∧ 0 < 1 * ε * cross (deriv ρ s₁) w ∧
          p = kpos s₁ ε := fun hP => by
      rcases hP with h | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact h
      · exact absurd hs₁.2 (lt_irrefl 1)
      · exact absurd hs₁.1 (lt_irrefl 0)
    obtain ⟨-, w₁, ε₁, hd₁, hε₁, hside₁, rfl⟩ := hnc hP₁
    obtain ⟨-, wσ, ε', hdσ, hε', hsideσ, rfl⟩ := hnc hQ₁
    have hεε : ε' = -ε₁ := by
      rcases (abs_eq zero_le_one).1 hε₁ with rfl | rfl <;>
        rcases (abs_eq zero_le_one).1 hε' with rfl | rfl
      · exact absurd rfl hpq
      · norm_num
      · norm_num
      · exact absurd rfl hpq
    rw [one_mul] at hside₁ hsideσ
    have htr₁ : cross (deriv ρ s₁) w₁ ≠ 0 := fun h => by
      rw [h, mul_zero] at hside₁; exact lt_irrefl 0 hside₁
    have htrσ : cross (deriv ρ s₁) wσ ≠ 0 := fun h => by
      rw [h, mul_zero] at hsideσ; exact lt_irrefl 0 hsideσ
    have hsd₁ : ∀ u ∈ Icc (0 : ℝ) 1, u ≠ 0 → 0 < ε₁ * (u - 0) * cross (deriv ρ s₁) w₁ := by
      intro u hu hne
      have hu0 : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hne)
      rw [sub_zero, mul_comm ε₁ u, mul_assoc]
      exact mul_pos hu0 hside₁
    have hℓ₁once : ∀ u ∈ Icc (0 : ℝ) 1, ℓ₁ u = ρ s₁ → u = 0 := fun u hu h => hm₁ u hu s₁ hs₁I h
    have hℓ₂miss : ∀ u ∈ Icc (0 : ℝ) 1, ℓ₂ u ≠ ρ s₁ := fun u hu h => by
      have e := hm₂ u hu s₁ hs₁I h
      rw [e, h2] at h
      exact hs (hinj hs₂I hs₁I h).symm
    obtain ⟨θ, hθ, R, hR, hloc⟩ := exists_hloc_junction
      (γ := hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (σ := s₂ - s₁) hℓ₁ hℓ₂ h1 hℓ₁once hℓ₂miss hd₁ htr₁ hsd₁ hε₁
      (fun t ht => by
        obtain ⟨u, hu, he | he | he⟩ :=
          hatCurve_cases (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ρ := ρ) (s₁ := s₁) (s₂ := s₂) ht
        · exact Or.inr (Or.inl ⟨u, hu, he⟩)
        · exact Or.inr (Or.inr ⟨u, hu, he⟩)
        · refine Or.inl ⟨_, subarc_param_mem hs₂I hs₁I hu, ?_, he⟩
          have e : (s₂ - s₁) * (s₂ + u * (s₁ - s₂) - s₁) = (1 - u) * (s₂ - s₁) ^ 2 := by ring
          rw [e]
          exact mul_nonneg (by linarith [hu.2]) (sq_nonneg _))
    have hloc' : ∀ t ∈ Icc (0 : ℝ) 1, ‖hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t - ρ s₁‖ < R →
        (∃ s ∈ Icc (0 : ℝ) 1, hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t = ρ s) ∨
          θ * ‖hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t - ρ s₁‖ ≤
            -ε' * cross (deriv ρ s₁) (hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t - ρ s₁) := by
      intro t ht hR'
      rcases hloc t ht hR' with ⟨s, hs', -, he⟩ | hc
      · exact Or.inl ⟨s, hs', he⟩
      · right
        rw [hεε, neg_neg]
        exact hc
    have hdρ : HasDerivAt ρ (deriv ρ s₁) s₁ := (hρ.differentiable one_ne_zero s₁).hasDerivAt
    obtain ⟨ηA, hηA, HA⟩ := exists_end_side_cone hγ hcl hρ.continuous.continuousOn hinj hs₁I hdρ
      (hreg s₁ hs₁I) hR hσ0 hdσ htrσ hε' abs_one (by rw [mul_one]; exact hsideσ) hθ.le hloc'
    obtain ⟨δ₀, hδ₀, hδ₀1, HB⟩ := exists_offset_const hγ hcl hρ hinj hreg hs₁ hε' hθ hR hloc'
    have hd12 : 0 < |s₂ - s₁| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hs))
    set δ := min (δ₀ / 2) (|s₂ - s₁| / 2) with hδdef
    have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
    have hδa : δ < δ₀ := (min_le_left _ _).trans_lt (by linarith)
    have hδb : δ < |s₂ - s₁| := (min_le_right _ _).trans_lt (by linarith)
    have hδ1 : s₁ + δ < 1 := by linarith
    have hsd : s₁ + δ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs₁.1], hδ1⟩
    have hsd₁ : s₁ + δ ≠ s₁ := by linarith
    have hsd₂ : s₁ + δ ≠ s₂ := fun h => by
      have : |s₂ - s₁| = δ := by rw [← h]; simp [abs_of_pos hδ0]
      linarith
    obtain ⟨hB₀, hhB₀, HB'⟩ := HB δ ⟨hδ0, hδa⟩
    obtain ⟨hC₀, hhC₀, HC⟩ := hW (s₁ + δ) hsd hsd₁ hsd₂ ε' hε'
    have hwin := cycInd_tie_window (ρ := ρ) hs₁ hε' hδ0 hδ1 hδb hP₂
    rw [hεε, neg_neg] at hwin
    refine ⟨ηA, hηA, fun η hη => ?_⟩
    obtain ⟨hA₀, hhA₀, HA'⟩ := HA η hη
    refine ⟨min hA₀ (min hB₀ hC₀), lt_min hhA₀ (lt_min hhB₀ hhC₀), fun h hh => ?_⟩
    have ha : h ∈ Ioc 0 hA₀ := ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
    have hb : h ∈ Ioc 0 hB₀ := ⟨hh.1, hh.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hc : h ∈ Ioc 0 hC₀ := ⟨hh.1, hh.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    have e : (0 : ℝ) + 1 * η = η := by ring
    have := HA' h ha
    rw [e] at this
    rw [this, HB' h hb, HC h hc, hεε, hwin]
  · rcases hQ₂ with ⟨-, w₂, ε₂, hd₂, hε₂, hside₂, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · obtain ⟨R, hR, hloc⟩ := hat_loc_point hℓ₁ hℓ₂ hinj hs₁I hs₂I (Ioo_subset_Icc_self hu₂)
        hu₂s.1 hu₂s.2 h1 h2 hm₁ hm₂
      obtain ⟨η₀, hη₀, H⟩ := end_value_side hγ hcl hρ hinj hreg (Ioo_subset_Icc_self hu₂) hR hloc
        hσ1 hd₂ (τ := -1) hε₂ (by norm_num) (by linarith) (hW u₂ hu₂ hu₂s.1 hu₂s.2 ε₂ hε₂)
      refine ⟨η₀, hη₀, fun η hη => ?_⟩
      have e : (1 : ℝ) + -1 * η = 1 - η := by ring
      rw [← e]
      exact H η hη
    · exact absurd hu₂.2 (lt_irrefl 1)
    · exact absurd hu₂.1 (lt_irrefl 0)

end

end ConwayThrackle.Draw

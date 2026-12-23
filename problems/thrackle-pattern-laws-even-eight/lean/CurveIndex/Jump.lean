import CurveIndex.Index

/-!
# The jump of the index at a transverse crossing

`ind_jump`: let `γ` be a closed curve, continuous on `[0, 1]`, and `σ` a path, continuous on `[a,
b]`, that meet at exactly one pair of parameters `(s₀, t₀)` with `s₀ ∈ (a, b)` and `t₀ ∈ (0, 1)`. If
`γ` has derivative `v` at `t₀`, `σ` has derivative `w` at `s₀`, and `v, w` are linearly independent
(`cross v w ≠ 0`), then `ind γ (σ b) - ind γ (σ a) = sign (cross v w)`.

Only differentiability at the crossing is used; no smoothness of `γ` or `σ` elsewhere.

* `ind_jump_segment_neg`, `ind_jump_segment_pos`: for the segment from `c - u` to `c + u` through `c
  = γ t₀`, the quotient loop `t ↦ (γ t - (c + u)) / (γ t - (c - u))` lies on the closed negative
  real axis exactly when `γ t` lies on the segment, and its imaginary part has the sign of `cross u
  (γ t - c)` (`quot_re`, `quot_im`); `loopDeg_eq_neg_one` gives `∓ 1`.
* `exists_ind_jump_line`: the derivative of `γ` at `t₀` makes a short segment through `γ t₀` in a
  direction `u` transverse to `v` meet the curve only at `t₀`, with the right signs on both sides.
-/

namespace CurveIndex

open Set Complex Filter Topology
open scoped Real

noncomputable section

variable {γ : ℝ → ℂ}

theorem cross_neg_left (a b : ℂ) : cross (-a) b = -cross a b := by
  simp only [cross, neg_re, neg_im]; ring

theorem cross_neg_right (a b : ℂ) : cross a (-b) = -cross a b := by
  simp only [cross, neg_re, neg_im]; ring

theorem cross_zero_left (b : ℂ) : cross 0 b = 0 := by
  simp only [cross, zero_re, zero_im]; ring

theorem cross_zero_right (a : ℂ) : cross a 0 = 0 := by
  simp only [cross, zero_re, zero_im]; ring

theorem quot_re (w u : ℂ) :
    ((w - u) / (w + u)).re = (normSq w - normSq u) / normSq (w + u) := by
  rw [div_re]; simp only [normSq_apply, sub_re, sub_im, add_re, add_im]; ring

theorem quot_im (w u : ℂ) :
    ((w - u) / (w + u)).im = 2 * cross u w / normSq (w + u) := by
  rw [div_im]; simp only [cross, normSq_apply, sub_re, sub_im, add_re, add_im]; ring

theorem quot_eq (z c u : ℂ) :
    (z - (c + u)) / (z - (c - u)) = ((z - c) - u) / ((z - c) + u) := by
  congr 1 <;> ring

/-- Segment form of the jump, orientation `-1`: the curve passes through the centre `c` of the
segment `[c - u, c + u]` at `t₀` and nowhere else on it, from the side where `cross u (· - c) < 0`
to the side where it is positive. -/
theorem ind_jump_segment_neg (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1) {t₀ δ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) {c u : ℂ} (hu : u ≠ 0) (hc : γ t₀ = c)
    (hline : ∀ t ∈ Icc (0 : ℝ) 1, cross u (γ t - c) = 0 → normSq (γ t - c) ≤ normSq u → t = t₀)
    (hδ : 0 < δ) (hbefore : ∀ t ∈ Ioo (t₀ - δ) t₀, cross u (γ t - c) < 0)
    (hafter : ∀ t ∈ Ioo t₀ (t₀ + δ), 0 < cross u (γ t - c)) :
    ind γ (c + u) - ind γ (c - u) = -1 := by
  have hcu : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ c + u := by
    intro t ht h
    have h1 := hline t ht (by rw [h, add_sub_cancel_left, cross_self])
      (by rw [h, add_sub_cancel_left])
    rw [h1, hc] at h
    exact hu (by linear_combination -h)
  have hcu' : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ c - u := by
    intro t ht h
    have h1 := hline t ht (by rw [h, sub_sub_cancel_left, cross_neg_right, cross_self, neg_zero])
      (by rw [h, sub_sub_cancel_left, normSq_neg])
    rw [h1, hc] at h
    exact hu (by linear_combination h)
  rw [ind_sub_ind hγ hcl hcu' hcu]
  have hden : ∀ t, cross u (γ t - c) ≠ 0 → γ t - c + u ≠ 0 := by
    intro t ht h
    apply ht
    rw [show γ t - c = -u by linear_combination h, cross_neg_right, cross_self, neg_zero]
  refine loopDeg_eq_neg_one ((continuousOn_sub_const hγ _).div (continuousOn_sub_const hγ _)
    (fun t ht => sub_ne_zero.2 (hcu' t ht))) (by simp only [hcl]) ht₀ ?_ ?_ hδ ?_ ?_
  · rw [hc, show c - (c + u) = -u by ring, show c - (c - u) = u by ring, neg_div, div_self hu]
    simp
  · intro t ht hne
    by_contra hns
    rw [mem_slitPlane_iff, not_or, not_lt, not_not, quot_eq] at hns
    obtain ⟨hre, him⟩ := hns
    have hw : γ t - c + u ≠ 0 := by
      rw [show γ t - c + u = γ t - (c - u) by ring]; exact sub_ne_zero.2 (hcu' t ht)
    have hN : 0 < normSq (γ t - c + u) := normSq_pos.2 hw
    rw [quot_re] at hre
    rw [quot_im] at him
    have h1 : normSq (γ t - c) ≤ normSq u := by
      have := (div_nonpos_iff.1 hre)
      rcases this with ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd h (not_le.2 hN)
      · linarith
    have h2 : cross u (γ t - c) = 0 := by
      rcases div_eq_zero_iff.1 him with h | h
      · linarith
      · exact absurd h hN.ne'
    exact hne (hline t ht h2 h1)
  · intro t ht
    rw [quot_eq, quot_im]
    have hx := hbefore t ht
    exact div_neg_of_neg_of_pos (by linarith) (normSq_pos.2 (hden t hx.ne))
  · intro t ht
    rw [quot_eq, quot_im]
    have hx := hafter t ht
    exact div_pos (by linarith) (normSq_pos.2 (hden t hx.ne'))

/-- Segment form of the jump, orientation `+1` (the reflection `u ↦ -u` of
`ind_jump_segment_neg`). -/
theorem ind_jump_segment_pos (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1) {t₀ δ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) {c u : ℂ} (hu : u ≠ 0) (hc : γ t₀ = c)
    (hline : ∀ t ∈ Icc (0 : ℝ) 1, cross u (γ t - c) = 0 → normSq (γ t - c) ≤ normSq u → t = t₀)
    (hδ : 0 < δ) (hbefore : ∀ t ∈ Ioo (t₀ - δ) t₀, 0 < cross u (γ t - c))
    (hafter : ∀ t ∈ Ioo t₀ (t₀ + δ), cross u (γ t - c) < 0) :
    ind γ (c + u) - ind γ (c - u) = 1 := by
  have := ind_jump_segment_neg hγ hcl ht₀ (neg_ne_zero.2 hu) hc
    (fun t ht h1 h2 => hline t ht (by rw [cross_neg_left] at h1; linarith)
      (by rwa [normSq_neg] at h2)) hδ
    (fun t ht => by rw [cross_neg_left]; linarith [hbefore t ht])
    (fun t ht => by rw [cross_neg_left]; linarith [hafter t ht])
  rw [← sub_eq_add_neg, sub_neg_eq_add] at this
  linarith

/-- Points of the curve far (in parameter) from `t₀` stay at a positive distance from `γ t₀`
(compactness of `[0, 1]`). -/
theorem exists_far (hγ : ContinuousOn γ (Icc 0 1)) {t₀ η : ℝ} (hη : 0 < η)
    (honce : ∀ t ∈ Icc (0 : ℝ) 1, γ t = γ t₀ → t = t₀) :
    ∃ m > 0, ∀ t ∈ Icc (0 : ℝ) 1, η ≤ |t - t₀| → m ≤ ‖γ t - γ t₀‖ := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ∩ {t | η ≤ |t - t₀|}) :=
    isCompact_Icc.inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  rcases (Icc (0 : ℝ) 1 ∩ {t | η ≤ |t - t₀|}).eq_empty_or_nonempty with hE | hne
  · refine ⟨1, one_pos, fun t ht hη' => ?_⟩
    have hmem : t ∈ Icc (0 : ℝ) 1 ∩ {t | η ≤ |t - t₀|} := ⟨ht, hη'⟩
    rw [hE] at hmem
    exact absurd hmem (notMem_empty t)
  · obtain ⟨t', ht', hmin⟩ := hK.exists_isMinOn hne
      ((hγ.mono inter_subset_left).sub continuousOn_const).norm
    refine ⟨‖γ t' - γ t₀‖, norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_),
      fun t ht hη' => hmin ⟨ht, hη'⟩⟩
    have h1 := honce t' ht'.1 h
    have h2 : η ≤ |t' - t₀| := ht'.2
    rw [h1, sub_self, abs_zero] at h2
    linarith

/-- The derivative at `t₀` as an estimate with a given constant `κ`. -/
theorem exists_deriv_bound {f : ℝ → ℂ} {v : ℂ} {t₀ : ℝ} (hd : HasDerivAt f v t₀) {κ : ℝ}
    (hκ : 0 < κ) : ∃ η > 0, ∀ t, |t - t₀| < η → ‖f t - f t₀ - (t - t₀) • v‖ ≤ κ * |t - t₀| := by
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 ((hasDerivAt_iff_isLittleO.1 hd).def hκ)
  refine ⟨η, hη, fun t ht => ?_⟩
  have := h (show dist t t₀ < η by rwa [Real.dist_eq])
  rwa [Real.norm_eq_abs] at this

/-- **The line through the crossing.** For a direction `u` transverse to `v = γ'(t₀)`, short
segments `[γ t₀ - r u, γ t₀ + r u]` meet the curve only at `t₀`, and the index jumps across them by
`sign (cross v u)`. -/
theorem exists_ind_jump_line (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) {v u : ℂ} (hd : HasDerivAt γ v t₀)
    (honce : ∀ t ∈ Icc (0 : ℝ) 1, γ t = γ t₀ → t = t₀) (htr : cross v u ≠ 0) :
    ∃ ε > 0, ∀ r ∈ Ioc (0 : ℝ) ε,
      ind γ (γ t₀ + r * u) - ind γ (γ t₀ - r * u) = if 0 < cross v u then 1 else -1 := by
  have hu : u ≠ 0 := by rintro rfl; exact htr (cross_zero_right v)
  have hc : 0 < |cross v u| := abs_pos.2 htr
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  obtain ⟨η, hη, hηd⟩ := exists_deriv_bound hd
    (show 0 < |cross v u| / (2 * (‖u‖ + 1)) by positivity)
  have hκu : ‖u‖ * (|cross v u| / (2 * (‖u‖ + 1))) ≤ |cross v u| / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- the estimate `cross u (γ t - γ t₀) ≈ -(t - t₀) · cross v u`
  have hE : ∀ t, |t - t₀| < η →
      |cross u (γ t - γ t₀) + (t - t₀) * cross v u| ≤ |cross v u| / 2 * |t - t₀| := by
    intro t ht
    have heq : cross u (γ t - γ t₀) + (t - t₀) * cross v u =
        cross u (γ t - γ t₀ - (t - t₀) • v) := by
      rw [cross_sub u (γ t - γ t₀), real_smul, cross_ofReal_mul, cross_anti v u]; ring
    rw [heq]
    calc _ ≤ ‖u‖ * ‖γ t - γ t₀ - (t - t₀) • v‖ := abs_cross_le _ _
      _ ≤ ‖u‖ * (|cross v u| / (2 * (‖u‖ + 1)) * |t - t₀|) := by gcongr; exact hηd t ht
      _ = (‖u‖ * (|cross v u| / (2 * (‖u‖ + 1)))) * |t - t₀| := by ring
      _ ≤ |cross v u| / 2 * |t - t₀| := by gcongr
  obtain ⟨m, hm, hfar⟩ := exists_far hγ hη honce
  refine ⟨m / (2 * (‖u‖ + 1)), by positivity, fun r hr => ?_⟩
  have hr0 : 0 < r := hr.1
  have hrm : r * ‖u‖ < m := by
    have h1 : r * ‖u‖ ≤ m / (2 * (‖u‖ + 1)) * ‖u‖ := by gcongr; exact hr.2
    have h2 : m / (2 * (‖u‖ + 1)) * ‖u‖ < m := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hru : (r : ℂ) * u ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hr0.ne') hu
  -- on the segment only `t₀`
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, cross ((r : ℂ) * u) (γ t - γ t₀) = 0 →
      normSq (γ t - γ t₀) ≤ normSq ((r : ℂ) * u) → t = t₀ := by
    intro t ht h1 h2
    rw [ofReal_mul_cross] at h1
    have h1' : cross u (γ t - γ t₀) = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hr0.ne'
      · exact h
    have hn : ‖γ t - γ t₀‖ ≤ r * ‖u‖ := by
      rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at h2
      have := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
      rwa [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr0] at this
    have htη : |t - t₀| < η := by
      by_contra hcon
      have := hfar t ht (not_lt.1 hcon)
      linarith
    have := hE t htη
    rw [h1', zero_add, abs_mul] at this
    have h3 : |t - t₀| * |cross v u| ≤ 0 := by nlinarith [abs_nonneg (t - t₀)]
    have h4 : |t - t₀| = 0 := by
      nlinarith [abs_nonneg (t - t₀), mul_nonneg (abs_nonneg (t - t₀)) hc.le]
    have := abs_eq_zero.1 h4
    linarith
  -- signs on both sides
  have hside : ∀ t, |t - t₀| < η →
      cross ((r : ℂ) * u) (γ t - γ t₀) = r * cross u (γ t - γ t₀) := fun t _ =>
    ofReal_mul_cross _ _ _
  have hlt : ∀ t, (t ∈ Ioo (t₀ - η) t₀ ∨ t ∈ Ioo t₀ (t₀ + η)) → |t - t₀| < η := by
    intro t ht
    rw [abs_lt]
    rcases ht with ht | ht <;> constructor <;> linarith [ht.1, ht.2]
  split_ifs with hpos
  · refine ind_jump_segment_pos hγ hcl ht₀ hru rfl hline hη (fun t ht => ?_) (fun t ht => ?_)
    · have h5 := (abs_le.1 (hE t (hlt t (Or.inl ht)))).1
      rw [abs_of_neg (show t - t₀ < 0 by linarith [ht.2]), abs_of_pos hpos] at h5
      rw [hside t (hlt t (Or.inl ht))]
      have h6 : 0 < cross u (γ t - γ t₀) := by
        nlinarith [mul_pos hpos (sub_pos.2 ht.2)]
      exact mul_pos hr0 h6
    · have h5 := (abs_le.1 (hE t (hlt t (Or.inr ht)))).2
      rw [abs_of_pos (show 0 < t - t₀ by linarith [ht.1]), abs_of_pos hpos] at h5
      rw [hside t (hlt t (Or.inr ht))]
      have h6 : cross u (γ t - γ t₀) < 0 := by
        nlinarith [mul_pos hpos (sub_pos.2 ht.1)]
      exact mul_neg_of_pos_of_neg hr0 h6
  · have hneg : cross v u < 0 := lt_of_le_of_ne (not_lt.1 hpos) htr
    refine ind_jump_segment_neg hγ hcl ht₀ hru rfl hline hη (fun t ht => ?_) (fun t ht => ?_)
    · have h5 := (abs_le.1 (hE t (hlt t (Or.inl ht)))).2
      rw [abs_of_neg (show t - t₀ < 0 by linarith [ht.2]), abs_of_neg hneg] at h5
      rw [hside t (hlt t (Or.inl ht))]
      have h6 : cross u (γ t - γ t₀) < 0 := by
        nlinarith [mul_pos (neg_pos.2 hneg) (sub_pos.2 ht.2)]
      exact mul_neg_of_pos_of_neg hr0 h6
    · have h5 := (abs_le.1 (hE t (hlt t (Or.inr ht)))).1
      rw [abs_of_pos (show 0 < t - t₀ by linarith [ht.1]), abs_of_neg hneg] at h5
      rw [hside t (hlt t (Or.inr ht))]
      have h6 : 0 < cross u (γ t - γ t₀) := by
        nlinarith [mul_pos (neg_pos.2 hneg) (sub_pos.2 ht.1)]
      exact mul_pos hr0 h6

/-- **The bridge.** For small `h ≠ 0` the segment from `σ (s₀ + h)` to `γ t₀ + h w` misses the
curve: both ends lie within `o(h)` of `γ t₀ + h w`, at distance `≈ |h| · |cross v w| / ‖v‖` from the
tangent line of `γ` at `t₀`, near which the curve stays. -/
theorem exists_bridge (hγ : ContinuousOn γ (Icc 0 1)) {t₀ : ℝ} {v w : ℂ}
    (hd : HasDerivAt γ v t₀) (honce : ∀ t ∈ Icc (0 : ℝ) 1, γ t = γ t₀ → t = t₀)
    (htr : cross v w ≠ 0) {σ : ℝ → ℂ} {s₀ : ℝ} (hσd : HasDerivAt σ w s₀)
    (hσ0 : σ s₀ = γ t₀) :
    ∃ ε > 0, ∀ h : ℝ, h ≠ 0 → |h| < ε →
      ∀ z ∈ segment ℝ (σ (s₀ + h)) (γ t₀ + h * w), ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ z := by
  have hv : v ≠ 0 := by rintro rfl; exact htr (cross_zero_left w)
  have hc : 0 < |cross v w| := abs_pos.2 htr
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  set κ₁ := min 1 (|cross v w| / (4 * (‖v‖ + 1))) with hκ₁
  have hκ₁0 : 0 < κ₁ := lt_min one_pos (by positivity)
  have hκ₁1 : κ₁ ≤ 1 := min_le_left _ _
  have hκ₁v : ‖v‖ * κ₁ ≤ |cross v w| / 4 := by
    have h1 : κ₁ ≤ |cross v w| / (4 * (‖v‖ + 1)) := min_le_right _ _
    calc ‖v‖ * κ₁ ≤ ‖v‖ * (|cross v w| / (4 * (‖v‖ + 1))) := by gcongr
      _ ≤ |cross v w| / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  set κ := min (‖v‖ / 2) (|cross v w| / (8 * (‖w‖ + 1))) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  have hκv : κ ≤ ‖v‖ / 2 := min_le_left _ _
  have hκw : 2 * κ * (‖w‖ + 1) ≤ |cross v w| / 4 := by
    have h1 : κ ≤ |cross v w| / (8 * (‖w‖ + 1)) := min_le_right _ _
    have h2 : 2 * κ * (‖w‖ + 1) ≤ 2 * (|cross v w| / (8 * (‖w‖ + 1))) * (‖w‖ + 1) := by
      gcongr
    have h3 : 2 * (|cross v w| / (8 * (‖w‖ + 1))) * (‖w‖ + 1) = |cross v w| / 4 := by
      field_simp; ring
    linarith
  obtain ⟨η, hη, hηd⟩ := exists_deriv_bound hd hκ0
  obtain ⟨η₁, hη₁, hη₁d⟩ := exists_deriv_bound hσd hκ₁0
  obtain ⟨m, hm, hfar⟩ := exists_far hγ hη honce
  refine ⟨min η₁ (m / (‖w‖ + 1)), lt_min hη₁ (by positivity), fun h hh0 hh z hz t ht hγz => ?_⟩
  have hhpos : 0 < |h| := abs_pos.2 hh0
  have hh1 : |h| < η₁ := hh.trans_le (min_le_left _ _)
  have hh2 : |h| * (‖w‖ + 1) < m := by
    have := hh.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity)] at this
  -- `z` is close to `γ t₀ + h w`
  have hz1 : ‖z - (γ t₀ + h * w)‖ ≤ κ₁ * |h| := by
    have hσend : σ (s₀ + h) ∈ Metric.closedBall (γ t₀ + h * w) (κ₁ * |h|) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have := hη₁d (s₀ + h) (by rwa [add_sub_cancel_left])
      rw [add_sub_cancel_left, hσ0, real_smul] at this
      rwa [show σ (s₀ + h) - (γ t₀ + h * w) = σ (s₀ + h) - γ t₀ - (h : ℂ) * w by ring]
    have hctr : γ t₀ + h * w ∈ Metric.closedBall (γ t₀ + h * w) (κ₁ * |h|) :=
      Metric.mem_closedBall_self (by positivity)
    have := (convex_closedBall _ _).segment_subset hσend hctr hz
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  have hz2 : ‖z - γ t₀‖ ≤ |h| * (‖w‖ + 1) := by
    calc ‖z - γ t₀‖ = ‖(z - (γ t₀ + h * w)) + (h : ℂ) * w‖ := by ring_nf
      _ ≤ ‖z - (γ t₀ + h * w)‖ + ‖(h : ℂ) * w‖ := norm_add_le _ _
      _ ≤ κ₁ * |h| + |h| * ‖w‖ := by
        gcongr; rw [norm_mul, norm_real, Real.norm_eq_abs]
      _ ≤ |h| * (‖w‖ + 1) := by nlinarith
  rw [← hγz] at hz1 hz2
  have htη : |t - t₀| < η := by
    by_contra hcon
    have := hfar t ht (not_lt.1 hcon)
    linarith
  -- the two estimates of `cross v (γ t - γ t₀)`
  have hA : |cross v (γ t - γ t₀) - h * cross v w| ≤ |cross v w| / 4 * |h| := by
    have heq : cross v (γ t - γ t₀) - h * cross v w = cross v (γ t - (γ t₀ + h * w)) := by
      rw [show γ t - (γ t₀ + h * w) = (γ t - γ t₀) - (h : ℂ) * w by ring,
        cross_sub v (γ t - γ t₀) ((h : ℂ) * w), cross_ofReal_mul]
    rw [heq]
    calc _ ≤ ‖v‖ * ‖γ t - (γ t₀ + h * w)‖ := abs_cross_le _ _
      _ ≤ ‖v‖ * (κ₁ * |h|) := by gcongr
      _ = (‖v‖ * κ₁) * |h| := by ring
      _ ≤ |cross v w| / 4 * |h| := by gcongr
  have he := hηd t htη
  have hB : |cross v (γ t - γ t₀)| ≤ ‖v‖ * (κ * |t - t₀|) := by
    have heq : cross v (γ t - γ t₀) = cross v (γ t - γ t₀ - (t - t₀) • v) := by
      rw [cross_sub v (γ t - γ t₀) ((t - t₀) • v), real_smul, cross_ofReal_mul, cross_self,
        mul_zero, sub_zero]
    rw [heq]
    calc _ ≤ ‖v‖ * ‖γ t - γ t₀ - (t - t₀) • v‖ := abs_cross_le _ _
      _ ≤ ‖v‖ * (κ * |t - t₀|) := by gcongr
  have hT : ‖v‖ * |t - t₀| ≤ 2 * (|h| * (‖w‖ + 1)) := by
    have h1 : ‖(t - t₀) • v‖ ≤ ‖γ t - γ t₀‖ + ‖γ t - γ t₀ - (t - t₀) • v‖ := by
      calc ‖(t - t₀) • v‖ = ‖(γ t - γ t₀) - (γ t - γ t₀ - (t - t₀) • v)‖ := by
            congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs] at h1
    have h2 : κ * |t - t₀| ≤ ‖v‖ / 2 * |t - t₀| := by gcongr
    nlinarith [abs_nonneg (t - t₀)]
  have hB' : |cross v (γ t - γ t₀)| ≤ |cross v w| / 4 * |h| := by
    calc |cross v (γ t - γ t₀)| ≤ ‖v‖ * (κ * |t - t₀|) := hB
      _ = κ * (‖v‖ * |t - t₀|) := by ring
      _ ≤ κ * (2 * (|h| * (‖w‖ + 1))) := by gcongr
      _ = (2 * κ * (‖w‖ + 1)) * |h| := by ring
      _ ≤ |cross v w| / 4 * |h| := by gcongr
  have hfin : |h| * |cross v w| ≤ |cross v w| / 2 * |h| := by
    calc |h| * |cross v w| = |h * cross v w| := (abs_mul _ _).symm
      _ = |cross v (γ t - γ t₀) - (cross v (γ t - γ t₀) - h * cross v w)| := by ring_nf
      _ ≤ |cross v (γ t - γ t₀)| + |cross v (γ t - γ t₀) - h * cross v w| := abs_sub _ _
      _ ≤ |cross v w| / 4 * |h| + |cross v w| / 4 * |h| := add_le_add hB' hA
      _ = |cross v w| / 2 * |h| := by ring
  nlinarith [mul_pos hhpos hc]

/-- If `γ` has derivative `v` at `t₀` and `σ` has derivative `w` at `s₀`, with `cross v w ≠ 0` (`v, w`
 linearly independent), then the index about the end of `σ` exceeds the index about its start by
 `sign (cross v w)`. -/
theorem ind_jump (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) {σ : ℝ → ℂ} {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    (hσ : ContinuousOn σ (Icc a b)) (hmeet : σ s₀ = γ t₀)
    (honce : ∀ s ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, σ s = γ t → s = s₀ ∧ t = t₀)
    {v w : ℂ} (hγd : HasDerivAt γ v t₀) (hσd : HasDerivAt σ w s₀) (htr : cross v w ≠ 0) :
    ind γ (σ b) - ind γ (σ a) = if 0 < cross v w then 1 else -1 := by
  have hs₀' : s₀ ∈ Icc a b := Ioo_subset_Icc_self hs₀
  have honceγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t = γ t₀ → t = t₀ :=
    fun t ht h => (honce s₀ hs₀' t ht (hmeet.trans h.symm)).2
  obtain ⟨ε₁, hε₁, hline⟩ := exists_ind_jump_line hγ hcl ht₀ hγd honceγ htr
  obtain ⟨ε₂, hε₂, hbridge⟩ := exists_bridge hγ hγd honceγ htr hσd hmeet
  set δ := min (min ε₁ (ε₂ / 2)) (min ((s₀ - a) / 2) ((b - s₀) / 2)) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hε₁ (by positivity))
    (lt_min (by linarith [hs₀.1]) (by linarith [hs₀.2]))
  have hδ1 : δ ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ ε₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδa : δ ≤ (s₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ ≤ (b - s₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- along `σ` from `s₀ + δ` to `b`, and from `a` to `s₀ - δ`
  have hR : ind γ (σ (s₀ + δ)) = ind γ (σ b) :=
    ind_eq_of_path hγ hcl (by linarith) (hσ.mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun s hs t ht h => by
        have := (honce s ⟨by linarith [hs.1], hs.2⟩ t ht h.symm).1
        linarith [hs.1])
  have hL : ind γ (σ a) = ind γ (σ (s₀ - δ)) :=
    ind_eq_of_path hγ hcl (by linarith) (hσ.mono (Icc_subset_Icc le_rfl (by linarith)))
      (fun s hs t ht h => by
        have := (honce s ⟨hs.1, by linarith [hs.2]⟩ t ht h.symm).1
        linarith [hs.2])
  -- the bridges at `+δ` and `-δ`
  have hBR : ind γ (σ (s₀ + δ)) = ind γ (γ t₀ + δ * w) :=
    ind_eq_of_segment hγ hcl fun z hz t ht =>
      hbridge δ hδ0.ne' (by rw [abs_of_pos hδ0]; linarith) z hz t ht
  have hBL : ind γ (σ (s₀ - δ)) = ind γ (γ t₀ - δ * w) := by
    have := ind_eq_of_segment hγ hcl fun z hz t ht =>
      hbridge (-δ) (neg_ne_zero.2 hδ0.ne') (by rw [abs_neg, abs_of_pos hδ0]; linarith) z hz t ht
    rwa [← sub_eq_add_neg, ofReal_neg, neg_mul, ← sub_eq_add_neg] at this
  have hJ := hline δ ⟨hδ0, hδ1⟩
  rw [← hR, hL, hBR, hBL]
  exact hJ

end

end CurveIndex

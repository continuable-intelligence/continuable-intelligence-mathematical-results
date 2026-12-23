import CurveIndex.Jump

/-!
# The collar of a regular arc

For a `C¹` arc `ρ : ℝ → ℂ`, injective on `[0, 1]` with nowhere vanishing derivative there, the
normal segments `u ↦ ρ s + u · i ρ'(s)`, `|u| ≤ h₀`, meet the arc `ρ[0, 1]` only at their centre `u
= 0` (`exists_tube`). This is the collar of Filkovic's Lemma 2.6 in the smooth form: a thin
neighbourhood of the arc swept by normal segments.

Consequences for the index of a closed curve `γ`:
* `ind_eq_on_strip`: on a one-sided strip `{ρ s + u · i ρ'(s) : s ∈ [s₁, s₂], 0 < u ≤ h}` (or `-h ≤
  u < 0`) that misses `γ`, the index is constant;
* `ind_normal_jump`: where `γ` crosses the arc once, transversally, at `ρ s`, the index jumps by
  `sign (cross γ' (i ρ'(s)))` from the right side `ρ s - h i ρ'(s)` to the left side `ρ s + h i
  ρ'(s)`;
* `exists_far_strip`: a curve that misses the arc piece `ρ[s₁, s₂]` misses a whole two-sided strip
  along it.
-/

namespace CurveIndex

open Set Complex Filter Topology
open scoped Real

noncomputable section

/-- A uniform first-order estimate for a `C¹` map on `[0, 1]`. -/
theorem exists_unif_deriv_bound {ρ : ℝ → ℂ} (hρ : ContDiff ℝ 1 ρ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ η > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, |s' - s| < η →
      ‖ρ s' - ρ s - (s' - s) • deriv ρ s‖ ≤ κ * |s' - s| := by
  have hd : Continuous (deriv ρ) := hρ.continuous_deriv le_rfl
  have hdiff : Differentiable ℝ ρ := hρ.differentiable one_ne_zero
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hd.continuousOn) κ hκ
  refine ⟨η, hη, fun s hs s' hs' hss => ?_⟩
  have hg : ∀ u ∈ uIcc s s', HasDerivWithinAt (fun u => ρ u - u • deriv ρ s)
      (deriv ρ u - deriv ρ s) (uIcc s s') u := fun u _ => by
    have h2 : HasDerivAt (fun u => ρ u - u • deriv ρ s) (deriv ρ u - (1 : ℝ) • deriv ρ s) u :=
      (hdiff u).hasDerivAt.sub ((hasDerivAt_id u).smul_const (deriv ρ s))
    rw [one_smul] at h2
    exact h2.hasDerivWithinAt
  have hsub : uIcc s s' ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hs hs'
  have hbound : ∀ u ∈ uIcc s s', ‖deriv ρ u - deriv ρ s‖ ≤ κ := fun u hu' => by
    have hdist : dist u s < η := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (abs_sub_left_of_mem_uIcc hu') hss
    have := hu u (hsub hu') s hs hdist
    rw [dist_eq_norm] at this
    exact this.le
  have key := (convex_uIcc s s').norm_image_sub_le_of_norm_hasDerivWithin_le hg hbound
    left_mem_uIcc right_mem_uIcc
  have heq : (ρ s' - s' • deriv ρ s) - (ρ s - s • deriv ρ s) =
      ρ s' - ρ s - (s' - s) • deriv ρ s := by rw [sub_smul]; abel
  rw [heq, Real.norm_eq_abs] at key
  exact key

/-- Positive minimum and maximum of `‖ρ'‖` on `[0, 1]`. -/
theorem exists_deriv_norm_bounds {ρ : ℝ → ℂ} (hρ : ContDiff ℝ 1 ρ)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) :
    ∃ m > 0, ∃ M, ∀ s ∈ Icc (0 : ℝ) 1, m ≤ ‖deriv ρ s‖ ∧ ‖deriv ρ s‖ ≤ M := by
  have hd : ContinuousOn (fun s => ‖deriv ρ s‖) (Icc 0 1) :=
    (hρ.continuous_deriv le_rfl).norm.continuousOn
  obtain ⟨s₁, hs₁, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hd
  obtain ⟨s₂, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hd
  exact ⟨‖deriv ρ s₁‖, norm_pos_iff.2 (hreg s₁ hs₁), ‖deriv ρ s₂‖,
    fun s hs => ⟨hmin hs, hmax hs⟩⟩

/-- Points of an arc injective on `[0, 1]` whose parameters differ by at least `η` are at a
positive distance. -/
theorem exists_sep {ρ : ℝ → ℂ} (hρ : ContinuousOn ρ (Icc 0 1)) (hinj : InjOn ρ (Icc 0 1))
    {η : ℝ} (hη : 0 < η) :
    ∃ d > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, η ≤ |s' - s| → d ≤ ‖ρ s' - ρ s‖ := by
  set K : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p | η ≤ |p.2 - p.1|} with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_snd.sub continuous_fst).abs)
  have hcont : ContinuousOn (fun p : ℝ × ℝ => ‖ρ p.2 - ρ p.1‖) K := by
    refine ((hρ.comp continuousOn_snd ?_).sub (hρ.comp continuousOn_fst ?_)).norm
    · exact fun p hp => hp.1.2
    · exact fun p hp => hp.1.1
  rcases K.eq_empty_or_nonempty with hE | hne
  · refine ⟨1, one_pos, fun s hs s' hs' h => ?_⟩
    have hmem : (s, s') ∈ K := ⟨⟨hs, hs'⟩, h⟩
    rw [hE] at hmem
    exact absurd hmem (notMem_empty _)
  · obtain ⟨p, hp, hmin⟩ := hKc.exists_isMinOn hne hcont
    refine ⟨‖ρ p.2 - ρ p.1‖, norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_),
      fun s hs s' hs' h => hmin (show (s, s') ∈ K from ⟨⟨hs, hs'⟩, h⟩)⟩
    have h1 := hinj hp.1.2 hp.1.1 h
    have h2 : η ≤ |p.2 - p.1| := hp.2
    rw [h1, sub_self, abs_zero] at h2
    linarith

/-- **The collar of a regular arc.** For a `C¹` map `ρ`, injective on `[0, 1]` with nowhere
vanishing derivative there, there is `h₀ > 0` such that the normal segment of half-length `h₀`
at every point `ρ s` meets the arc `ρ[0, 1]` only at its centre: `ρ s + u · i ρ'(s) = ρ s'` with
`|u| ≤ h₀` forces `u = 0` and `s' = s`. -/
theorem exists_tube {ρ : ℝ → ℂ} (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) :
    ∃ h₀ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, ∀ u : ℝ, |u| ≤ h₀ →
      ρ s + u * I * deriv ρ s = ρ s' → u = 0 ∧ s' = s := by
  obtain ⟨m, hm, M, hmM⟩ := exists_deriv_norm_bounds hρ hreg
  obtain ⟨η, hη, hest⟩ := exists_unif_deriv_bound hρ (show 0 < m / 2 by positivity)
  obtain ⟨d, hd, hsep⟩ := exists_sep (hρ.continuous.continuousOn) hinj hη
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hmM 0 (left_mem_Icc.2 zero_le_one)).2
  refine ⟨d / (2 * (M + 1)), by positivity, fun s hs s' hs' u hu heq => ?_⟩
  have hmρ := (hmM s hs).1
  have hMρ := (hmM s hs).2
  rcases lt_or_ge |s' - s| η with hlt | hge
  · -- near: the first-order estimate
    have hE := hest s hs s' hs' hlt
    set z : ℂ := (u : ℂ) * I - ((s' - s : ℝ) : ℂ) with hz
    have hEz : ρ s' - ρ s - (s' - s) • deriv ρ s = z * deriv ρ s := by
      rw [← heq, real_smul, hz]; push_cast; ring
    rw [hEz, norm_mul] at hE
    have hzre : |s' - s| ≤ ‖z‖ := by
      have h' := abs_re_le_norm z
      have hre : z.re = -(s' - s) := by simp [hz]
      rwa [hre, abs_neg] at h'
    have hzim : |u| ≤ ‖z‖ := by
      have h' := abs_im_le_norm z
      have him : z.im = u := by simp [hz]
      rwa [him] at h'
    have h1 : m * ‖z‖ ≤ m / 2 * |s' - s| :=
      (mul_le_mul_of_nonneg_left hmρ (norm_nonneg z)).trans_eq' (mul_comm _ _) |>.trans hE
    have hs0 : |s' - s| = 0 := by
      have : m * |s' - s| ≤ m / 2 * |s' - s| :=
        (mul_le_mul_of_nonneg_left hzre hm.le).trans h1
      nlinarith [abs_nonneg (s' - s)]
    have hu0 : |u| = 0 := by
      have : m * |u| ≤ m / 2 * |s' - s| := (mul_le_mul_of_nonneg_left hzim hm.le).trans h1
      rw [hs0, mul_zero] at this
      nlinarith [abs_nonneg u]
    exact ⟨abs_eq_zero.1 hu0, by linarith [abs_eq_zero.1 hs0]⟩
  · -- far: separation
    exfalso
    have h1 := hsep s hs s' hs' hge
    have h2 : ρ s' - ρ s = u * I * deriv ρ s := by rw [← heq]; ring
    rw [h2, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs] at h1
    have h3 : |u| * ‖deriv ρ s‖ ≤ d / (2 * (M + 1)) * M :=
      mul_le_mul hu hMρ (norm_nonneg _) (by positivity)
    have h4 : d / (2 * (M + 1)) * M < d := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith

/-- The normal map `(s, u) ↦ ρ s + u · i ρ'(s)` of a `C¹` map is continuous. -/
theorem continuous_normalMap {ρ : ℝ → ℂ} (hρ : ContDiff ℝ 1 ρ) :
    Continuous fun p : ℝ × ℝ => ρ p.1 + (p.2 : ℂ) * I * deriv ρ p.1 :=
  (hρ.continuous.comp continuous_fst).add
    (((continuous_ofReal.comp continuous_snd).mul continuous_const).mul
      ((hρ.continuous_deriv le_rfl).comp continuous_fst))

/-- **Constancy on a one-sided strip.** If the closed curve `γ` misses the points
`ρ s + u · i ρ'(s)` for `s ∈ [s₁, s₂]` and `u` in a preconnected set `U` of reals, the index of `γ`
is the same at all of them. -/
theorem ind_eq_on_strip {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1)
    {ρ : ℝ → ℂ} (hρ : ContDiff ℝ 1 ρ) {s₁ s₂ : ℝ} {U : Set ℝ} (hU : IsPreconnected U)
    (hmiss : ∀ s ∈ Icc s₁ s₂, ∀ u ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ ρ s + u * I * deriv ρ s)
    {s s' u u' : ℝ} (hs : s ∈ Icc s₁ s₂) (hs' : s' ∈ Icc s₁ s₂) (hu : u ∈ U) (hu' : u' ∈ U) :
    ind γ (ρ s + u * I * deriv ρ s) = ind γ (ρ s' + u' * I * deriv ρ s') := by
  refine ind_eq_of_isPreconnected hγ hcl
    ((isPreconnected_Icc.prod hU).image _ (continuous_normalMap hρ).continuousOn)
    ?_ ⟨(s, u), ⟨hs, hu⟩, rfl⟩ ⟨(s', u'), ⟨hs', hu'⟩, rfl⟩
  rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩ t ht
  exact hmiss p.1 hp1 p.2 hp2 t ht

/-- **The jump across the arc along a normal segment.** If the closed curve `γ` meets the normal
segment `{ρ s + u · i ρ'(s) : |u| ≤ h}` only at its centre `ρ s = γ t₀`, `t₀ ∈ (0, 1)`, and only
at the parameter `t₀`, with `HasDerivAt γ v t₀` transverse to `i ρ'(s)`, then the index at the left
point `ρ s + h i ρ'(s)` exceeds the index at the right point `ρ s - h i ρ'(s)` by
`sign (cross v (i ρ'(s)))`. -/
theorem ind_normal_jump {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1)
    {ρ : ℝ → ℂ} {s h t₀ : ℝ} (hh : 0 < h) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hmeet : γ t₀ = ρ s)
    (honce : ∀ u ∈ Icc (-h) h, ∀ t ∈ Icc (0 : ℝ) 1,
      γ t = ρ s + u * I * deriv ρ s → u = 0 ∧ t = t₀)
    {v : ℂ} (hγd : HasDerivAt γ v t₀) (htr : cross v (I * deriv ρ s) ≠ 0) :
    ind γ (ρ s + (h : ℂ) * I * deriv ρ s) - ind γ (ρ s + ((-h : ℝ) : ℂ) * I * deriv ρ s) =
      if 0 < cross v (I * deriv ρ s) then 1 else -1 := by
  have hσd : HasDerivAt (fun u : ℝ => ρ s + (u : ℂ) * I * deriv ρ s) (I * deriv ρ s) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (I * deriv ρ s)).const_add (ρ s)
    simpa [mul_assoc] using this
  have hcont : ContinuousOn (fun u : ℝ => ρ s + (u : ℂ) * I * deriv ρ s) (Icc (-h) h) :=
    (continuous_const.add ((continuous_ofReal.mul continuous_const).mul
      continuous_const)).continuousOn
  exact ind_jump hγ hcl ht₀ ⟨by linarith, hh⟩ hcont (by simp [hmeet])
    (fun u hu t ht h' => honce u hu t ht h'.symm) hγd hσd htr

/-- **The far part.** A curve continuous on `[0, 1]` that misses the arc piece `ρ[s₁, s₂]` misses
the two-sided strip `{ρ s + u · i ρ'(s) : s ∈ [s₁, s₂], |u| ≤ h₁}` for some `h₁ > 0`. -/
theorem exists_far_strip {α ρ : ℝ → ℂ} (hα : ContinuousOn α (Icc 0 1)) (hρ : ContDiff ℝ 1 ρ)
    {s₁ s₂ : ℝ} (hmiss : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc s₁ s₂, α t ≠ ρ s) :
    ∃ h₁ > 0, ∀ s ∈ Icc s₁ s₂, ∀ u : ℝ, |u| ≤ h₁ → ∀ t ∈ Icc (0 : ℝ) 1,
      α t ≠ ρ s + u * I * deriv ρ s := by
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc s₁ s₂ with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn (fun p : ℝ × ℝ => ‖α p.1 - ρ p.2‖) K :=
    ((hα.comp continuousOn_fst fun p hp => hp.1).sub
      (hρ.continuous.comp continuous_snd).continuousOn).norm
  have hdc : ContinuousOn (fun s => ‖deriv ρ s‖) (Icc s₁ s₂) :=
    (hρ.continuous_deriv le_rfl).norm.continuousOn
  rcases (Icc s₁ s₂).eq_empty_or_nonempty with hE | hne
  · refine ⟨1, one_pos, fun s hs => ?_⟩
    rw [hE] at hs; exact absurd hs (notMem_empty s)
  obtain ⟨p, hp, hmin⟩ := hKc.exists_isMinOn
    ((nonempty_Icc.2 zero_le_one).prod hne) hcont
  obtain ⟨s₃, -, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hdc
  have hd : 0 < ‖α p.1 - ρ p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 (hmiss p.1 hp.1 p.2 hp.2))
  set d := ‖α p.1 - ρ p.2‖
  set M := ‖deriv ρ s₃‖
  refine ⟨d / (2 * (M + 1)), by positivity, fun s hs u hu t ht heq => ?_⟩
  have h1 : d ≤ ‖α t - ρ s‖ := hmin (show (t, s) ∈ K from ⟨ht, hs⟩)
  have h2 : α t - ρ s = u * I * deriv ρ s := by rw [heq]; ring
  rw [h2, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs] at h1
  have h3 : |u| * ‖deriv ρ s‖ ≤ d / (2 * (M + 1)) * M :=
    mul_le_mul hu (hmax hs) (norm_nonneg _) (by positivity)
  have h4 : d / (2 * (M + 1)) * M < d := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg (deriv ρ s₃)]
  linarith

end

end CurveIndex

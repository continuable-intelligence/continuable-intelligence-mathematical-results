import Mathlib

/-!
# Convergence of mollifications in L²

For a function `f ∈ L²(μ)` on a finite-dimensional real normed space with an additive Haar
measure `μ`, the convolutions `φₙ ⋆ f` with the normed bump functions `φₙ = mollBump n`
(inner radius `1/(2(n+1))`, outer radius `1/(n+1)`) converge to `f` in `L²(μ)`.

Route: the pointwise Cauchy–Schwarz bound `‖(φ ⋆ f) x‖² ≤ ∫ φ(t) ‖f (x - t)‖² dt` for a normed
bump `φ ≥ 0`, `∫ φ = 1`, integrated by Tonelli and translation invariance, gives
`‖φ ⋆ f‖₂ ≤ ‖f‖₂`; for a continuous compactly supported `g` the convergence `φₙ ⋆ g → g` is
uniform with supports in a fixed compact set; the density of such `g` in `L²`
(`MemLp.exists_hasCompactSupport_eLpNorm_sub_le`) closes the argument.
-/

open MeasureTheory Filter Set Metric Function ContinuousLinearMap
open scoped Topology ENNReal Convolution

namespace LiebThirringPair

variable {E F : Type*} [NormedAddCommGroup E]

/-- The standard mollifier sequence: bump functions centred at `0` with inner radius
`1/(2(n+1))` and outer radius `1/(n+1)`. -/
noncomputable def mollBump (n : ℕ) : ContDiffBump (0 : E) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [one_div_lt_one_div (by positivity) h]
    linarith

theorem tendsto_mollBump_rOut :
    Tendsto (fun n : ℕ => (mollBump (E := E) n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem mollBump_rOut_le (n : ℕ) : (mollBump (E := E) n).rOut ≤ 2 * (mollBump (E := E) n).rIn := by
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [mollBump]
  field_simp
  rfl

theorem mollBump_rOut_le_one (n : ℕ) : (mollBump (E := E) n).rOut ≤ 1 := by
  have h : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  simp only [mollBump]
  rw [div_le_one (by linarith)]
  exact h

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

variable (μ : Measure E) [μ.IsAddHaarMeasure]

omit [CompleteSpace F] in
/-- Pointwise Cauchy–Schwarz for a normed bump: `‖(φ ⋆ f) x‖² ≤ ∫ φ(t) ‖f (x - t)‖² dt`. -/
theorem enorm_convolution_sq_le (φ : ContDiffBump (0 : E)) {f : E → F}
    (hf : AEStronglyMeasurable f μ) (x : E) :
    ‖(φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x‖ₑ ^ 2 ≤
      ∫⁻ t, ENNReal.ofReal (φ.normed μ t) * ‖f (x - t)‖ₑ ^ 2 ∂μ := by
  set a : E → ℝ≥0∞ := fun t => ENNReal.ofReal (φ.normed μ t) with ha_def
  set b : E → ℝ≥0∞ := fun t => ‖f (x - t)‖ₑ with hb_def
  have ha1 : ∫⁻ t, a t ∂μ = 1 := by
    rw [ha_def, ← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
      (Eventually.of_forall φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]
  have ha : AEMeasurable a μ := φ.continuous_normed.measurable.ennreal_ofReal.aemeasurable
  have hb : AEMeasurable b μ :=
    (hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left μ x)).enorm
  have h1 : ‖(φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x‖ₑ ≤ ∫⁻ t, a t * b t ∂μ := by
    rw [convolution_def]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    congr 1
    ext t
    rw [lsmul_apply, enorm_smul, Real.enorm_of_nonneg (φ.nonneg_normed t)]
  have h2 : ∫⁻ t, a t * b t ∂μ ≤ (∫⁻ t, a t * b t ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    have := ENNReal.lintegral_mul_norm_pow_le ha (ha.mul (hb.pow_const 2)) (p := 1 / 2) (q := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [ha1, ENNReal.one_rpow, one_mul] at this
    refine le_trans (le_of_eq ?_) this
    congr 1
    ext t
    rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    norm_num
  calc ‖(φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x‖ₑ ^ 2 ≤ (∫⁻ t, a t * b t ∂μ) ^ 2 := by gcongr
    _ ≤ ((∫⁻ t, a t * b t ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = ∫⁻ t, a t * b t ^ 2 ∂μ := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num

omit [CompleteSpace F] in
/-- Young's inequality for a normed bump in `L²`, squared form:
`∫ ‖φ ⋆ f‖² ≤ ∫ ‖f‖²`. -/
theorem lintegral_enorm_convolution_sq_le (φ : ContDiffBump (0 : E)) {f : E → F}
    (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖(φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x‖ₑ ^ 2 ∂μ ≤ ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have ha1 : ∫⁻ t, ENNReal.ofReal (φ.normed μ t) ∂μ = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
      (Eventually.of_forall φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]
  have hmeas : AEMeasurable (uncurry fun x t => ENNReal.ofReal (φ.normed μ t) * ‖f (x - t)‖ₑ ^ 2)
      (μ.prod μ) := by
    have h1 : AEMeasurable (fun p : E × E => ENNReal.ofReal (φ.normed μ p.2)) (μ.prod μ) :=
      (φ.continuous_normed.measurable.ennreal_ofReal.comp measurable_snd).aemeasurable
    have h2 : AEMeasurable (fun p : E × E => ‖f (p.1 - p.2)‖ₑ ^ 2) (μ.prod μ) :=
      ((hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)).enorm).pow_const 2
    exact h1.mul h2
  calc ∫⁻ x, ‖(φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ x, ∫⁻ t, ENNReal.ofReal (φ.normed μ t) * ‖f (x - t)‖ₑ ^ 2 ∂μ ∂μ :=
        lintegral_mono fun x => enorm_convolution_sq_le μ φ hf x
    _ = ∫⁻ t, ∫⁻ x, ENNReal.ofReal (φ.normed μ t) * ‖f (x - t)‖ₑ ^ 2 ∂μ ∂μ :=
        lintegral_lintegral_swap hmeas
    _ = ∫⁻ t, ENNReal.ofReal (φ.normed μ t) * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ∂μ := by
        congr 1
        ext t
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ ^ 2) t]
    _ = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
        rw [lintegral_mul_const _ φ.continuous_normed.measurable.ennreal_ofReal, ha1, one_mul]

omit [CompleteSpace F] in
/-- Young's inequality for a normed bump in `L²`: `‖φ ⋆ f‖₂ ≤ ‖f‖₂`. -/
theorem eLpNorm_convolution_le (φ : ContDiffBump (0 : E)) {f : E → F}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) 2 μ ≤ eLpNorm f 2 μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have h := lintegral_enorm_convolution_sq_le μ φ hf
  have e : ∀ y : ℝ≥0∞, y ^ (2 : ℝ≥0∞).toReal = y ^ 2 := fun y => by
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  simp only [e]
  exact h

/-- For a continuous compactly supported `g`, the mollifications converge to `g` in `L²`
(uniform convergence with supports in `cthickening 1 (tsupport g)`). -/
theorem tendsto_eLpNorm_mollify_sub_of_continuous {g : E → F} (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    Tendsto (fun n : ℕ => eLpNorm ((mollBump n).normed μ ⋆[lsmul ℝ ℝ, μ] g - g) 2 μ)
      atTop (𝓝 0) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  set K : Set E := cthickening 1 (tsupport g) with hK_def
  have hK : IsCompact K := hgc.isCompact.cthickening
  have hKfin : μ K ≠ ∞ := hK.measure_lt_top.ne
  -- outside `K` the difference vanishes
  have hsupp : ∀ n : ℕ,
      support ((mollBump n).normed μ ⋆[lsmul ℝ ℝ, μ] g - g) ⊆ K := by
    intro n x hx
    by_contra hxK
    apply hx
    have hzero : ∀ y ∈ ball x (mollBump (E := E) n).rOut, g y = 0 := by
      intro y hy
      apply image_eq_zero_of_notMem_tsupport
      intro hyt
      apply hxK
      refine mem_cthickening_of_dist_le x y 1 _ hyt ?_
      rw [dist_comm]
      exact (mem_ball.1 hy).le.trans (mollBump_rOut_le_one n)
    have hgx : g x = 0 := hzero x (mem_ball_self (mollBump n).rOut_pos)
    have hc : ((mollBump n).normed μ ⋆[lsmul ℝ ℝ, μ] g) x = g x :=
      ContDiffBump.normed_convolution_eq_right (fun y hy => (hzero y hy).trans hgx.symm)
    simp [hc]
  have huc : UniformContinuous g := hgc.uniformContinuous_of_continuous hg
  -- the bound `eLpNorm ≤ μ(K)^{1/2} η` once the radius is below the modulus for `η`
  have hbound : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      eLpNorm ((mollBump n).normed μ ⋆[lsmul ℝ ℝ, μ] g - g) 2 μ ≤
        μ K ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal η := by
    intro η hη
    obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.1 huc η hη
    filter_upwards [(tendsto_order.1 (tendsto_mollBump_rOut (E := E))).2 δ hδ] with n hn
    rw [← eLpNorm_restrict_eq_of_support_subset (hsupp n)]
    refine (eLpNorm_le_of_ae_bound (C := η) (Eventually.of_forall fun x => ?_)).trans (le_of_eq ?_)
    · rw [Pi.sub_apply, ← dist_eq_norm]
      exact ContDiffBump.dist_normed_convolution_le hg.aestronglyMeasurable
        fun y hy => (hδg ((mem_ball.1 hy).trans hn)).le
    · rw [Measure.restrict_apply_univ]
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- choose `η > 0` with `μ(K)^{1/2} η ≤ ε`
  have hlim : Tendsto (fun η : ℝ => μ K ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal η) (𝓝 0)
      (𝓝 0) := by
    have h0 : Tendsto (fun η : ℝ => ENNReal.ofReal η) (𝓝 0) (𝓝 0) := by
      simpa using (ENNReal.continuous_ofReal.tendsto 0)
    simpa using ENNReal.Tendsto.const_mul h0
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hKfin))
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧
      μ K ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal η ≤ ε := by
    have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), μ K ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal η ≤ ε :=
      (hlim.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually (eventually_le_nhds hε)
    obtain ⟨η, h1, h2⟩ := (hev.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
    exact ⟨η, h2, h1⟩
  filter_upwards [hbound η hη] with n hn
  exact hn.trans hηε

/-- **Convergence of mollifications in `L²`.** For `f ∈ L²(μ)` the mollifications
`mollBump n ⋆ f` converge to `f` in `L²(μ)`. -/
theorem tendsto_eLpNorm_mollify_sub {f : E → F} (hf : MemLp f 2 μ) :
    Tendsto (fun n : ℕ => eLpNorm ((mollBump n).normed μ ⋆[lsmul ℝ ℝ, μ] f - f) 2 μ)
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : ε / 3 ≠ 0 := (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top).ne'
  obtain ⟨g, hgc, hfg, hg, hgL⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top hε3
  have hconv := ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_mollify_sub_of_continuous μ hg hgc) (ε / 3) (pos_iff_ne_zero.2 hε3)
  filter_upwards [hconv] with n hn
  set ρ := (mollBump (E := E) n).normed μ
  have hρc : HasCompactSupport ρ := (mollBump n).hasCompactSupport_normed
  have hρ : Continuous ρ := (mollBump n).continuous_normed
  have hfl : LocallyIntegrable f μ := hf.locallyIntegrable (by norm_num)
  have hgl : LocallyIntegrable g μ := hg.locallyIntegrable
  have hfgl : LocallyIntegrable (f - g) μ := hfl.sub hgl
  have hsplit : ρ ⋆[lsmul ℝ ℝ, μ] f - f =
      ρ ⋆[lsmul ℝ ℝ, μ] (f - g) + (ρ ⋆[lsmul ℝ ℝ, μ] g - g) + (g - f) := by
    have hadd := (hρc.convolutionExists_left (lsmul ℝ ℝ) hρ hfgl).distrib_add
      (hρc.convolutionExists_left (lsmul ℝ ℝ) hρ hgl)
    rw [sub_add_cancel] at hadd
    rw [hadd]
    abel
  have hm1 : AEStronglyMeasurable (ρ ⋆[lsmul ℝ ℝ, μ] (f - g)) μ :=
    (hρc.continuous_convolution_left (lsmul ℝ ℝ) hρ hfgl).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (ρ ⋆[lsmul ℝ ℝ, μ] g - g) μ :=
    (hρc.continuous_convolution_left (lsmul ℝ ℝ) hρ hgl).aestronglyMeasurable.sub
      hg.aestronglyMeasurable
  have hm3 : AEStronglyMeasurable (g - f) μ :=
    hg.aestronglyMeasurable.sub hf.aestronglyMeasurable
  have hgf : eLpNorm (g - f) 2 μ = eLpNorm (f - g) 2 μ := by
    rw [← eLpNorm_neg, neg_sub]
  rw [hsplit]
  calc eLpNorm (ρ ⋆[lsmul ℝ ℝ, μ] (f - g) + (ρ ⋆[lsmul ℝ ℝ, μ] g - g) + (g - f)) 2 μ
      ≤ eLpNorm (ρ ⋆[lsmul ℝ ℝ, μ] (f - g)) 2 μ + eLpNorm (ρ ⋆[lsmul ℝ ℝ, μ] g - g) 2 μ
          + eLpNorm (g - f) 2 μ := by
        refine (eLpNorm_add_le (hm1.add hm2) hm3 (by norm_num)).trans ?_
        gcongr
        exact eLpNorm_add_le hm1 hm2 (by norm_num)
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        · exact (eLpNorm_convolution_le μ (mollBump n) (hf.aestronglyMeasurable.sub
            hg.aestronglyMeasurable)).trans hfg
        · rw [hgf]
          exact hfg
    _ = ε := ENNReal.add_thirds ε

end LiebThirringPair

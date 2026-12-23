import LiebThirringSum.Bridge

/-!
# Kato's identity in the dual form, fed to the bridge

The chain mollifier / chain rule / Stampacchia / real reduction / Kato of the companion Lean
project `LiebThirringPair` of this package, copied into this project with the namespace
`LiebThirringPair` renamed to `LiebThirringSum`, the imports replaced by this file's single import,
each source file kept as one section, and the corollary `statement_iff_real` (about the
companion's `Statement`, `KineticInequality 2`) left out. The definitions it uses (`E3`,
`IsWeakPartialDeriv`, `IsH1WithGradient`, `l2Inner`, `IsOrthonormalFamily`, `kinetic`, `density`,
`Kcl3`, `KineticInequality`) are this project's own copies of the same definitions.
Sources, the modules of the directory `LiebThirringPair` of the companion project:
* `MollifierL2.lean`
* `MollifierDeriv.lean`
* `ChainRule.lean`
* `Stampacchia.lean`
* `StampacchiaSplit.lean`
* `Mixing.lean`
* `Reality.lean`
* `Hypersimplex.lean`
* `RealReduction.lean`
* `KatoReal.lean`

The last section feeds the result to the bridge: `statement_of_kineticInequalityOneNonneg`, the
spectral form `Statement` from the case `N = 1` for nonnegative real functions (Kato's identity,
`kineticInequality_one_iff_nonneg`) and the kinetic energy inequality for every `N ≥ 2`.
-/

section CopyMollifierL2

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

namespace LiebThirringSum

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

end LiebThirringSum

end CopyMollifierL2

section CopyMollifierDeriv

/-!
# Derivative of a mollification of a weakly differentiable function

For `u` locally integrable on `ℝ³` with weak partial derivative `g` in the `i`-th coordinate
(`IsWeakPartialDeriv u g i`) and a normed bump `ρ`, the mollification `ρ ⋆ u` is smooth and
its classical partial derivative is the mollification of the weak one:
`∂ᵢ (ρ ⋆ u) = ρ ⋆ g`. The proof differentiates under the integral
(`HasCompactSupport.hasFDerivAt_convolution_left`) and tests the weak derivative against
`y ↦ ρ (x - y)`.
-/

open MeasureTheory Filter Set Function ContinuousLinearMap
open scoped Topology ENNReal Convolution ContDiff

namespace LiebThirringSum

/-- The mollification of a locally integrable function by a normed bump is smooth. -/
theorem contDiff_mollify {u : E3 → ℂ} (hu : LocallyIntegrable u volume)
    (φ : ContDiffBump (0 : E3)) :
    ContDiff ℝ ∞ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hu

/-- Classical partial derivative of a mollification: `∂ᵢ (ρ ⋆ u) = ρ ⋆ g` when `g` is the
weak partial derivative of `u` in the `i`-th coordinate. -/
theorem fderiv_mollify_apply {u g : E3 → ℂ} {i : Fin 3} (hu : LocallyIntegrable u volume)
    (h : IsWeakPartialDeriv u g i) (φ : ContDiffBump (0 : E3)) (x : E3) :
    fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) x (EuclideanSpace.single i 1) =
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] g) x := by
  set ρ : E3 → ℝ := φ.normed volume with hρ_def
  have hρc : HasCompactSupport ρ := φ.hasCompactSupport_normed
  have hρd : ContDiff ℝ ∞ ρ := φ.contDiff_normed
  have hρ1 : ContDiff ℝ 1 ρ := hρd.of_le (by exact_mod_cast le_top)
  rw [(hρc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hρ1 hu x).fderiv]
  have hex : ConvolutionExistsAt (fderiv ℝ ρ) u x ((lsmul ℝ ℝ).precompL E3) volume :=
    (hρc.fderiv ℝ).convolutionExists_left _ (hρ1.continuous_fderiv one_ne_zero) hu x
  rw [convolution_eq_swap, ContinuousLinearMap.integral_apply hex.integrable_swap,
    convolution_lsmul_swap]
  simp only [precompL_apply, lsmul_apply]
  -- the test function `ψ y = ρ (x - y)`
  set ψ : E3 → ℂ := fun y => ((ρ (x - y) : ℝ) : ℂ) with hψ_def
  have hsub : ∀ y : E3, HasFDerivAt (fun y : E3 => x - y) (-ContinuousLinearMap.id ℝ E3) y :=
    fun y => (hasFDerivAt_id y).const_sub x
  have hψd : ContDiff ℝ ∞ ψ :=
    Complex.ofRealCLM.contDiff.comp (hρd.comp (contDiff_const.sub contDiff_id))
  have hψc : HasCompactSupport ψ := by
    have h1 : HasCompactSupport (fun y : E3 => ρ (x - y)) := by
      simpa [Function.comp_def] using hρc.comp_homeomorph (Homeomorph.subLeft x)
    exact h1.comp_left Complex.ofReal_zero
  have hψ' : ∀ y, fderiv ℝ ψ y (EuclideanSpace.single i 1) =
      -((fderiv ℝ ρ (x - y) (EuclideanSpace.single i 1) : ℝ) : ℂ) := by
    intro y
    have hρy : HasFDerivAt ρ (fderiv ℝ ρ (x - y)) (x - y) :=
      (hρd.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hc : HasFDerivAt ψ (Complex.ofRealCLM.comp ((fderiv ℝ ρ (x - y)).comp
        (-ContinuousLinearMap.id ℝ E3))) y :=
      (Complex.ofRealCLM.hasFDerivAt).comp y (hρy.comp y (hsub y))
    rw [hc.fderiv]
    simp
  have hw := h ψ hψd hψc
  simp only [hψ', mul_neg, integral_neg, neg_inj] at hw
  refine Eq.trans ?_ (hw.trans ?_)
  · congr 1
    ext t
    rw [Complex.real_smul, mul_comm]
  · congr 1
    ext t
    rw [Complex.real_smul, mul_comm]

end LiebThirringSum

end CopyMollifierDeriv

section CopyChainRule

/-!
# Chain rule for weak partial derivatives (real part, `C¹` map with bounded derivative)

For `u ∈ L²(ℝ³)` with weak partial derivative `g ∈ L²(ℝ³)` in the `i`-th coordinate and
`F : ℝ → ℝ` differentiable with continuous derivative `F'` bounded by `M`, the function
`F (Re u)` has weak partial derivative `F' (Re u) · Re g` in the `i`-th coordinate.

Route: for the mollifications `Uₙ = ρₙ ⋆ u` (smooth, `∂ᵢ Uₙ = ρₙ ⋆ g` by
`fderiv_mollify_apply`) the classical integration by parts gives the identity for `F (Re Uₙ)`;
the left side converges by `|F a - F b| ≤ M |a - b|`, Hölder and `Uₙ → u` in `L²`
(`tendsto_eLpNorm_mollify_sub`); the right side by `ρₙ ⋆ g → g` in `L²` and dominated
convergence along `Uₙ → u` almost everywhere
(`ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`).
-/

open MeasureTheory Filter Set Function ContinuousLinearMap
open scoped Topology ENNReal Convolution ContDiff

namespace LiebThirringSum

/-- Hölder's inequality with exponents `2, 2` in `lintegral` form. -/
theorem lintegral_enorm_mul_le_eLpNorm {α F G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedAddCommGroup G] {a : α → F} {b : α → G}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) :
    ∫⁻ x, ‖a x‖ₑ * ‖b x‖ₑ ∂μ ≤ eLpNorm a 2 μ * eLpNorm b 2 μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two ha.enorm hb.enorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  simpa only [ENNReal.toReal_ofNat, Pi.mul_apply] using h

/-- The integration-by-parts identity for `F (Re (ρ ⋆ u))` against a test function. -/
theorem integral_comp_mollify_mul_fderiv {u g : E3 → ℂ} {i : Fin 3}
    (hul : LocallyIntegrable u volume) (hgl : LocallyIntegrable g volume)
    (h : IsWeakPartialDeriv u g i) {F F' : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (F' t) t)
    (hF'c : Continuous F') (φ : ContDiffBump (0 : E3)) {ψ : E3 → ℂ} (hψd : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ x, ((F ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) x).re : ℝ) : ℂ) *
        fderiv ℝ ψ x (EuclideanSpace.single i 1) =
      -∫ x, ((F' ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) x).re *
          ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] g) x).re : ℝ) : ℂ) * ψ x := by
  set U := φ.normed volume ⋆[lsmul ℝ ℝ, volume] u with hU_def
  set V := φ.normed volume ⋆[lsmul ℝ ℝ, volume] g with hV_def
  have hUd : ContDiff ℝ ∞ U := contDiff_mollify hul φ
  have hUdiff : Differentiable ℝ U := hUd.differentiable (by simp)
  have hVc : Continuous V :=
    φ.hasCompactSupport_normed.continuous_convolution_left _ φ.continuous_normed hgl
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  set f : E3 → ℂ := fun x => ((F (U x).re : ℝ) : ℂ) with hf_def
  have hfder : ∀ x, HasFDerivAt f (Complex.ofRealCLM.comp
      (F' (U x).re • (Complex.reCLM.comp (fderiv ℝ U x)))) x := fun x =>
    Complex.ofRealCLM.hasFDerivAt.comp x
      ((hF _).comp_hasFDerivAt x (Complex.reCLM.hasFDerivAt.comp x (hUdiff x).hasFDerivAt))
  have hfe : ∀ x, fderiv ℝ f x (EuclideanSpace.single i 1) =
      ((F' (U x).re * (V x).re : ℝ) : ℂ) := by
    intro x
    rw [(hfder x).fderiv]
    simp [hU_def, hV_def, fderiv_mollify_apply hul h φ x]
  have hfc : Continuous f :=
    Complex.continuous_ofReal.comp (hFc.comp (Complex.continuous_re.comp hUd.continuous))
  have hf'c : Continuous fun x => ((F' (U x).re * (V x).re : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      ((hF'c.comp (Complex.continuous_re.comp hUd.continuous)).mul
        (Complex.continuous_re.comp hVc))
  have hψcont : Continuous ψ := hψd.continuous
  have hχc : Continuous fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
    (hψd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hχs : HasCompactSupport fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
    (hψc.fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (EuclideanSpace.single i 1))
      (by simp)
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f) (g := ψ)
    (v := EuclideanSpace.single i 1) ?_ ?_ ?_ (fun x _ => (hfder x).differentiableAt)
    (fun x _ => (hψd.differentiable (by simp)).differentiableAt)
  · rw [key]
    simp_rw [hfe]
  · simp_rw [hfe]
    exact (hf'c.mul hψcont).integrable_of_hasCompactSupport hψc.mul_left
  · exact (hfc.mul hχc).integrable_of_hasCompactSupport hχs.mul_left
  · exact (hfc.mul hψcont).integrable_of_hasCompactSupport hψc.mul_left

/-- **Chain rule for weak partial derivatives.** For `u, g ∈ L²(ℝ³)` with
`IsWeakPartialDeriv u g i` and `F` differentiable with continuous derivative `F'`,
`|F'| ≤ M`: the weak partial derivative of `F (Re u)` is `F' (Re u) · Re g`. -/
theorem isWeakPartialDeriv_comp_re {u g : E3 → ℂ} {i : Fin 3} (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) (h : IsWeakPartialDeriv u g i) {F F' : ℝ → ℝ} {M : ℝ}
    (hF : ∀ t, HasDerivAt F (F' t) t) (hF'c : Continuous F') (hF'b : ∀ t, |F' t| ≤ M) :
    IsWeakPartialDeriv (fun x => ((F (u x).re : ℝ) : ℂ))
      (fun x => ((F' (u x).re * (g x).re : ℝ) : ℂ)) i := by
  intro ψ hψd hψc
  have hul : LocallyIntegrable u volume := hu.locallyIntegrable (by norm_num)
  have hgl : LocallyIntegrable g volume := hg.locallyIntegrable (by norm_num)
  set U : ℕ → E3 → ℂ := fun n => (mollBump n).normed volume ⋆[lsmul ℝ ℝ, volume] u with hU_def
  set V : ℕ → E3 → ℂ := fun n => (mollBump n).normed volume ⋆[lsmul ℝ ℝ, volume] g with hV_def
  set χ : E3 → ℂ := fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1) with hχ_def
  have hM : 0 ≤ M := (abs_nonneg _).trans (hF'b 0)
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  have hLip : ∀ a b : ℝ, ‖F a - F b‖ ≤ M * ‖a - b‖ := fun a b =>
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ => (hF x).differentiableAt)
      (fun x _ => by rw [(hF x).deriv, Real.norm_eq_abs]; exact hF'b x)
      (mem_univ b) (mem_univ a)
  have hre : ∀ z w : ℂ, ‖z.re - w.re‖ ≤ ‖z - w‖ := fun z w => by
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have hψcont : Continuous ψ := hψd.continuous
  have hχc : Continuous χ := (hψd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hχs : HasCompactSupport χ :=
    (hψc.fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (EuclideanSpace.single i 1)) (by simp)
  have hχL : MemLp χ 2 volume := hχc.memLp_of_hasCompactSupport hχs
  have hψL : MemLp ψ 2 volume := hψcont.memLp_of_hasCompactSupport hψc
  have hUc : ∀ n, Continuous (U n) := fun n => (contDiff_mollify hul _).continuous
  have hVc : ∀ n, Continuous (V n) := fun n =>
    (mollBump n).hasCompactSupport_normed.continuous_convolution_left _
      (mollBump n).continuous_normed hgl
  have hUL := tendsto_eLpNorm_mollify_sub (μ := volume) hu
  have hVL := tendsto_eLpNorm_mollify_sub (μ := volume) hg
  have hum := hu.aestronglyMeasurable
  have hgm := hg.aestronglyMeasurable
  have hFU : AEStronglyMeasurable (fun x => ((F (u x).re : ℝ) : ℂ)) volume :=
    (Complex.continuous_ofReal.comp (hFc.comp Complex.continuous_re)).comp_aestronglyMeasurable hum
  have hF'u : AEStronglyMeasurable (fun x => F' (u x).re) volume :=
    (hF'c.comp Complex.continuous_re).comp_aestronglyMeasurable hum
  have hgre : AEStronglyMeasurable (fun x => (g x).re) volume :=
    Complex.continuous_re.comp_aestronglyMeasurable hgm
  have hF'U : AEStronglyMeasurable (fun x => ((F' (u x).re * (g x).re : ℝ) : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (hF'u.mul hgre)
  have hce : ∀ z : ℂ, ‖z‖ₑ = ENNReal.ofReal ‖z‖ := fun z => (ofReal_norm z).symm
  have hId : ∀ n, ∫ x, ((F (U n x).re : ℝ) : ℂ) * χ x =
      -∫ x, ((F' (U n x).re * (V n x).re : ℝ) : ℂ) * ψ x :=
    fun n => integral_comp_mollify_mul_fderiv hul hgl h hF hF'c (mollBump n) hψd hψc
  -- the left side converges
  have hL : Tendsto (fun n => ∫ x, ((F (U n x).re : ℝ) : ℂ) * χ x) atTop
      (𝓝 (∫ x, ((F (u x).re : ℝ) : ℂ) * χ x)) := by
    refine tendsto_integral_of_L1 _ (hFU.mul hχc.aestronglyMeasurable)
      (Eventually.of_forall fun n => ?_) ?_
    · exact ((Complex.continuous_ofReal.comp (hFc.comp (Complex.continuous_re.comp
        (hUc n)))).mul hχc).integrable_of_hasCompactSupport hχs.mul_left
    have hb : ∀ n, ∫⁻ x, ‖((F (U n x).re : ℝ) : ℂ) * χ x - ((F (u x).re : ℝ) : ℂ) * χ x‖ₑ ≤
        ENNReal.ofReal M * (eLpNorm (U n - u) 2 volume * eLpNorm χ 2 volume) := by
      intro n
      calc _ ≤ ∫⁻ x, ENNReal.ofReal M * (‖(U n - u) x‖ₑ * ‖χ x‖ₑ) := by
            refine lintegral_mono fun x => ?_
            rw [← sub_mul, enorm_mul, ← mul_assoc]
            gcongr
            rw [← Complex.ofReal_sub, hce, hce, Complex.norm_real, ← ENNReal.ofReal_mul hM]
            exact ENNReal.ofReal_le_ofReal ((hLip _ _).trans
              (mul_le_mul_of_nonneg_left (hre _ _) hM))
        _ = ENNReal.ofReal M * ∫⁻ x, ‖(U n - u) x‖ₑ * ‖χ x‖ₑ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ _ := by
            gcongr
            exact lintegral_enorm_mul_le_eLpNorm ((hUc n).aestronglyMeasurable.sub hum)
              hχc.aestronglyMeasurable
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hb
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M)
      (ENNReal.Tendsto.mul_const hUL (Or.inr hχL.eLpNorm_ne_top)) (Or.inr ENNReal.ofReal_ne_top)
    simpa using this
  -- the right side converges
  have hR : Tendsto (fun n => ∫ x, ((F' (U n x).re * (V n x).re : ℝ) : ℂ) * ψ x) atTop
      (𝓝 (∫ x, ((F' (u x).re * (g x).re : ℝ) : ℂ) * ψ x)) := by
    refine tendsto_integral_of_L1 _ (hF'U.mul hψcont.aestronglyMeasurable)
      (Eventually.of_forall fun n => ?_) ?_
    · exact ((Complex.continuous_ofReal.comp ((hF'c.comp (Complex.continuous_re.comp
        (hUc n))).mul (Complex.continuous_re.comp (hVc n)))).mul
        hψcont).integrable_of_hasCompactSupport hψc.mul_left
    set A : ℕ → E3 → ℝ≥0∞ := fun n x => ENNReal.ofReal M * (‖(V n - g) x‖ₑ * ‖ψ x‖ₑ) with hA_def
    set B : ℕ → E3 → ℝ≥0∞ := fun n x =>
      ENNReal.ofReal (|F' (U n x).re - F' (u x).re| * (‖g x‖ * ‖ψ x‖)) with hB_def
    have hpt : ∀ n x, ‖((F' (U n x).re * (V n x).re : ℝ) : ℂ) * ψ x -
        ((F' (u x).re * (g x).re : ℝ) : ℂ) * ψ x‖ₑ ≤ A n x + B n x := by
      intro n x
      have hsplit : F' (U n x).re * (V n x).re - F' (u x).re * (g x).re =
          F' (U n x).re * ((V n x).re - (g x).re) + (F' (U n x).re - F' (u x).re) * (g x).re := by
        ring
      have hr : ‖((F' (U n x).re * (V n x).re : ℝ) : ℂ) * ψ x -
          ((F' (u x).re * (g x).re : ℝ) : ℂ) * ψ x‖ ≤
          M * (‖(V n - g) x‖ * ‖ψ x‖) + |F' (U n x).re - F' (u x).re| * (‖g x‖ * ‖ψ x‖) := by
        rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, hsplit]
        calc ‖F' (U n x).re * ((V n x).re - (g x).re) + (F' (U n x).re - F' (u x).re) * (g x).re‖
              * ‖ψ x‖
            ≤ (‖F' (U n x).re * ((V n x).re - (g x).re)‖
                + ‖(F' (U n x).re - F' (u x).re) * (g x).re‖) * ‖ψ x‖ := by
              gcongr
              exact norm_add_le _ _
          _ ≤ (M * ‖(V n - g) x‖ + |F' (U n x).re - F' (u x).re| * ‖g x‖) * ‖ψ x‖ := by
              gcongr
              · rw [norm_mul, Real.norm_eq_abs]
                exact mul_le_mul (hF'b _) (hre _ _) (norm_nonneg _) hM
              · rw [norm_mul, Real.norm_eq_abs]
                gcongr
                rw [Real.norm_eq_abs]
                exact Complex.abs_re_le_norm _
          _ = _ := by ring
      rw [hce]
      refine (ENNReal.ofReal_le_ofReal hr).trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      gcongr
      rw [hA_def]
      simp only
      rw [ENNReal.ofReal_mul hM, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
        ofReal_norm]
    have hAm : ∀ n, AEMeasurable (A n) volume := fun n =>
      (((hVc n).aestronglyMeasurable.sub hgm).enorm.mul
        hψcont.aestronglyMeasurable.enorm).const_mul _
    have hAint : ∀ n, ∫⁻ x, A n x ≤
        ENNReal.ofReal M * (eLpNorm (V n - g) 2 volume * eLpNorm ψ 2 volume) := by
      intro n
      rw [hA_def]
      simp only
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      exact lintegral_enorm_mul_le_eLpNorm ((hVc n).aestronglyMeasurable.sub hgm)
        hψcont.aestronglyMeasurable
    have hAlim : Tendsto (fun n => ENNReal.ofReal M *
        (eLpNorm (V n - g) 2 volume * eLpNorm ψ 2 volume)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M)
        (ENNReal.Tendsto.mul_const hVL (Or.inr hψL.eLpNorm_ne_top)) (Or.inr ENNReal.ofReal_ne_top)
      simpa using this
    -- dominated convergence for the second term
    have hae : ∀ᵐ x ∂volume, Tendsto (fun n => U n x) atTop (𝓝 (u x)) :=
      ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
        tendsto_mollBump_rOut (Eventually.of_forall fun n => mollBump_rOut_le n) hul
    have hBlim : Tendsto (fun n => ∫⁻ x, B n x) atTop (𝓝 0) := by
      have hbnd : ∫⁻ x, ENNReal.ofReal (2 * M) * (‖g x‖ₑ * ‖ψ x‖ₑ) ≠ ⊤ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ?_
          (lintegral_enorm_mul_le_eLpNorm hgm hψcont.aestronglyMeasurable))
        exact ENNReal.mul_ne_top hg.eLpNorm_ne_top hψL.eLpNorm_ne_top
      have := tendsto_lintegral_of_dominated_convergence' (f := fun _ => 0)
        (fun x => ENNReal.ofReal (2 * M) * (‖g x‖ₑ * ‖ψ x‖ₑ)) (F := B)
        (fun n => ?_) (fun n => Eventually.of_forall fun x => ?_) hbnd ?_
      · simpa using this
      · refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
        refine (AEStronglyMeasurable.mul ?_
          (hgm.norm.mul hψcont.aestronglyMeasurable.norm)).aemeasurable
        exact (((hF'c.comp (Complex.continuous_re.comp (hUc n))).aestronglyMeasurable).sub
          hF'u).norm
      · rw [hB_def]
        simp only
        rw [ENNReal.ofReal_mul (by positivity), ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul (norm_nonneg _)]
        gcongr
        calc |F' (U n x).re - F' (u x).re| ≤ |F' (U n x).re| + |F' (u x).re| := abs_sub _ _
          _ ≤ M + M := add_le_add (hF'b _) (hF'b _)
          _ = 2 * M := by ring
      · filter_upwards [hae] with x hx
        have h1 : Tendsto (fun n => F' (U n x).re) atTop (𝓝 (F' (u x).re)) :=
          ((hF'c.comp Complex.continuous_re).tendsto (u x)).comp hx
        have h2 : Tendsto (fun n => |F' (U n x).re - F' (u x).re| * (‖g x‖ * ‖ψ x‖)) atTop
            (𝓝 (|F' (u x).re - F' (u x).re| * (‖g x‖ * ‖ψ x‖))) :=
          ((h1.sub tendsto_const_nhds).abs).mul_const _
        simp only [sub_self, abs_zero, zero_mul] at h2
        have h3 := (ENNReal.continuous_ofReal.tendsto 0).comp h2
        rw [ENNReal.ofReal_zero] at h3
        exact h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((hAlim.add hBlim).trans (by simp)) (fun _ => zero_le) (fun n => ?_)
    calc _ ≤ ∫⁻ x, (A n x + B n x) := lintegral_mono fun x => hpt n x
      _ = (∫⁻ x, A n x) + ∫⁻ x, B n x := lintegral_add_left' (hAm n) (B n)
      _ ≤ _ := add_le_add (hAint n) le_rfl
  exact tendsto_nhds_unique (hL.congr hId) hR.neg

end LiebThirringSum

end CopyChainRule

section CopyStampacchia

/-!
# Stampacchia's lemma for `IsWeakPartialDeriv`: the positive part

For `u ∈ H¹(ℝ³)` with weak gradient `G`, the function `u⁺ = max (Re u) 0` lies in `H¹(ℝ³)`
with weak gradient `1_{Re u > 0} · Re G`. The proof passes to the limit in the chain rule
(`isWeakPartialDeriv_comp_re`) along the family
`F_ε(t) = (t + √(t² + ε²) - ε)/2 - (ε/2) arctan (t/ε)`, `ε = 1/(k+1)`, whose derivative
`F_ε'(t) = (1 + t/√(t² + ε²))/2 - ε²/(2(ε² + t²))` lies in `[-1/2, 1]`, vanishes at `0`,
and tends to
`1_{t > 0}` at every `t`, while `F_ε(t) → max t 0`.
-/

open MeasureTheory Filter Set Function
open scoped Topology ENNReal ContDiff

namespace LiebThirringSum

/-- `Integrable (‖a‖ ‖b‖)` for `a, b ∈ L²`. -/
theorem integrable_norm_mul_norm {a b : E3 → ℂ} (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    Integrable (fun x => ‖a x‖ * ‖b x‖) volume := by
  refine ⟨ha.aestronglyMeasurable.norm.mul hb.aestronglyMeasurable.norm, ?_⟩
  have h := lintegral_enorm_mul_le_eLpNorm ha.aestronglyMeasurable hb.aestronglyMeasurable
  have e : ∀ x, ‖‖a x‖ * ‖b x‖‖ₑ = ‖a x‖ₑ * ‖b x‖ₑ := fun x => by
    rw [enorm_mul, enorm_norm, enorm_norm]
  change ∫⁻ x, ‖‖a x‖ * ‖b x‖‖ₑ < ⊤
  simp_rw [e]
  exact h.trans_lt (ENNReal.mul_lt_top ha.eLpNorm_lt_top hb.eLpNorm_lt_top)

/-- **Limit form of the chain rule.** If `F k (0) = 0`, `F k` has derivative `F' k`
continuous and
bounded by `M`, `F k → Φ` and `F' k → H` pointwise, then `Φ (Re u)` has weak
partial derivative `H (Re u) · Re g`. -/
theorem isWeakPartialDeriv_comp_re_of_tendsto {u g : E3 → ℂ} {i : Fin 3}
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) (h : IsWeakPartialDeriv u g i)
    {F F' : ℕ → ℝ → ℝ} {Φ H : ℝ → ℝ} {M : ℝ}
    (hF : ∀ k t, HasDerivAt (F k) (F' k t) t) (hF'c : ∀ k, Continuous (F' k))
    (hF'b : ∀ k t, |F' k t| ≤ M) (hF0 : ∀ k, F k 0 = 0)
    (hFl : ∀ t, Tendsto (fun k => F k t) atTop (𝓝 (Φ t)))
    (hF'l : ∀ t, Tendsto (fun k => F' k t) atTop (𝓝 (H t))) :
    IsWeakPartialDeriv (fun x => ((Φ (u x).re : ℝ) : ℂ))
      (fun x => ((H (u x).re * (g x).re : ℝ) : ℂ)) i := by
  intro ψ hψd hψc
  have hM : 0 ≤ M := (abs_nonneg _).trans (hF'b 0 0)
  have hW := fun k => isWeakPartialDeriv_comp_re hu hg h (hF k) (hF'c k) (hF'b k) ψ hψd hψc
  set χ : E3 → ℂ := fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1) with hχ_def
  have hψcont : Continuous ψ := hψd.continuous
  have hχc : Continuous χ := (hψd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hχs : HasCompactSupport χ :=
    (hψc.fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (EuclideanSpace.single i 1)) (by simp)
  have hχL : MemLp χ 2 volume := hχc.memLp_of_hasCompactSupport hχs
  have hψL : MemLp ψ 2 volume := hψcont.memLp_of_hasCompactSupport hψc
  have hre : AEMeasurable (fun x => (u x).re) volume :=
    (Complex.continuous_re.comp_aestronglyMeasurable hu.aestronglyMeasurable).aemeasurable
  have hgre : AEStronglyMeasurable (fun x => (g x).re) volume :=
    Complex.continuous_re.comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hFc : ∀ k, Continuous (F k) := fun k =>
    continuous_iff_continuousAt.2 fun t => (hF k t).continuousAt
  have hFb : ∀ k t, ‖F k t‖ ≤ M * ‖t‖ := fun k t => by
    have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := F k)
      (fun x _ => (hF k x).differentiableAt)
      (fun x _ => by rw [(hF k x).deriv, Real.norm_eq_abs]; exact hF'b k x)
      (mem_univ 0) (mem_univ t)
    simpa [hF0 k] using this
  have hreb : ∀ z : ℂ, ‖z.re‖ ≤ ‖z‖ := fun z => by
    rw [Real.norm_eq_abs]
    exact Complex.abs_re_le_norm z
  -- left side
  have hL : Tendsto (fun k => ∫ x, ((F k (u x).re : ℝ) : ℂ) * χ x) atTop
      (𝓝 (∫ x, ((Φ (u x).re : ℝ) : ℂ) * χ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => M * (‖u x‖ * ‖χ x‖))
      (fun k => ?_) ((integrable_norm_mul_norm hu hχL).const_mul M)
      (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · exact (Complex.continuous_ofReal.comp ((hFc k).comp Complex.continuous_re)
        ).comp_aestronglyMeasurable hu.aestronglyMeasurable |>.mul hχc.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, ← mul_assoc]
      gcongr
      exact (hFb k _).trans (mul_le_mul_of_nonneg_left (hreb _) hM)
    · exact ((Complex.continuous_ofReal.tendsto _).comp (hFl (u x).re)).mul_const _
  -- right side
  have hR : Tendsto (fun k => ∫ x, ((F' k (u x).re * (g x).re : ℝ) : ℂ) * ψ x) atTop
      (𝓝 (∫ x, ((H (u x).re * (g x).re : ℝ) : ℂ) * ψ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => M * (‖g x‖ * ‖ψ x‖))
      (fun k => ?_) ((integrable_norm_mul_norm hg hψL).const_mul M)
      (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · refine Complex.continuous_ofReal.comp_aestronglyMeasurable ?_ |>.mul
        hψcont.aestronglyMeasurable
      exact ((hF'c k).comp Complex.continuous_re).comp_aestronglyMeasurable
        hu.aestronglyMeasurable |>.mul hgre
    · rw [norm_mul, Complex.norm_real, norm_mul, ← mul_assoc]
      gcongr
      · rw [Real.norm_eq_abs]
        exact hF'b k _
      · exact hreb _
    · exact ((Complex.continuous_ofReal.tendsto _).comp
        ((hF'l (u x).re).mul_const _)).mul_const _
  exact tendsto_nhds_unique (hL.congr hW) hR.neg

/-- The smoothing family of the positive part. -/
noncomputable def posApprox (ε t : ℝ) : ℝ :=
  (t + Real.sqrt (t ^ 2 + ε ^ 2) - ε) / 2 - ε / 2 * Real.arctan (t / ε)

/-- The derivative of `posApprox ε`. -/
noncomputable def posApprox' (ε t : ℝ) : ℝ :=
  (1 + t / Real.sqrt (t ^ 2 + ε ^ 2)) / 2 - ε ^ 2 / (2 * (ε ^ 2 + t ^ 2))

theorem hasDerivAt_posApprox {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (posApprox ε) (posApprox' ε t) t := by
  have hs : 0 < t ^ 2 + ε ^ 2 := by positivity
  have hsq : Real.sqrt (t ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + ε ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (ε ^ 2)
  have h2 := h1.sqrt hs.ne'
  have h3 : HasDerivAt (fun t : ℝ => Real.arctan (t / ε)) (1 / (1 + (t / ε) ^ 2) * (1 / ε)) t :=
    ((hasDerivAt_id t).div_const ε).arctan
  have h := ((((hasDerivAt_id t).add h2).sub_const ε).div_const 2).sub (h3.const_mul (ε / 2))
  have hε' : ε ≠ 0 := hε.ne'
  have hd : ε ^ 2 + t ^ 2 ≠ 0 := by positivity
  refine HasDerivAt.congr_deriv (f := posApprox ε) h ?_
  unfold posApprox'
  field_simp

theorem continuous_posApprox' {ε : ℝ} (hε : 0 < ε) : Continuous (posApprox' ε) := by
  have hs : ∀ t : ℝ, Real.sqrt (t ^ 2 + ε ^ 2) ≠ 0 := fun t =>
    (Real.sqrt_pos.2 (by positivity)).ne'
  unfold posApprox'
  exact ((continuous_const.add (continuous_id.div (by fun_prop) hs)).div_const 2).sub
    (continuous_const.div (by fun_prop) fun t => by positivity)

theorem abs_posApprox'_le {ε : ℝ} (hε : 0 < ε) (t : ℝ) : |posApprox' ε t| ≤ 1 := by
  have hs : 0 < Real.sqrt (t ^ 2 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
  have ha : |t / Real.sqrt (t ^ 2 + ε ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_one hs]
    exact Real.abs_le_sqrt (by nlinarith)
  have hb0 : 0 ≤ ε ^ 2 / (2 * (ε ^ 2 + t ^ 2)) := by positivity
  have hb1 : ε ^ 2 / (2 * (ε ^ 2 + t ^ 2)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have ha' := abs_le.1 ha
  unfold posApprox'
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem posApprox_zero {ε : ℝ} (hε : 0 < ε) : posApprox ε 0 = 0 := by
  simp [posApprox, Real.sqrt_sq hε.le]

theorem tendsto_posApprox (t : ℝ) :
    Tendsto (fun k : ℕ => posApprox (1 / ((k : ℝ) + 1)) t) atTop (𝓝 (max t 0)) := by
  have hε : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun k : ℕ => (t + Real.sqrt (t ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)
      - 1 / ((k : ℝ) + 1)) / 2) atTop (𝓝 ((t + Real.sqrt (t ^ 2 + 0 ^ 2) - 0) / 2)) := by
    have hc : Continuous fun ε : ℝ => (t + Real.sqrt (t ^ 2 + ε ^ 2) - ε) / 2 := by fun_prop
    exact (hc.tendsto 0).comp hε
  have h2 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1) / 2 * Real.arctan (t / (1 / ((k : ℝ) + 1))))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k : ℕ => 1 / ((k : ℝ) + 1) / 2 * (Real.pi / 2))
      (fun k => ?_) ?_
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity)]
      gcongr
      exact abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    · simpa using ((hε.div_const 2).mul_const (Real.pi / 2))
  have hv : (t + Real.sqrt (t ^ 2 + 0 ^ 2) - 0) / 2 - 0 = max t 0 := by
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, sub_zero, sub_zero]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, max_eq_left ht]
      ring
    · rw [abs_of_nonpos ht, max_eq_right ht]
      ring
  rw [← hv]
  exact h1.sub h2

theorem tendsto_posApprox' (t : ℝ) :
    Tendsto (fun k : ℕ => posApprox' (1 / ((k : ℝ) + 1)) t) atTop
      (𝓝 (if 0 < t then 1 else 0)) := by
  have hε : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rcases eq_or_ne t 0 with rfl | ht
  · have hz : ∀ k : ℕ, posApprox' (1 / ((k : ℝ) + 1)) 0 = 0 := fun k => by
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      simp only [posApprox']
      field_simp
      ring
    simp only [hz, lt_irrefl, if_false]
    exact tendsto_const_nhds
  · have ht2 : 0 < t ^ 2 := by positivity
    have hc : Continuous fun ε : ℝ => posApprox' ε t := by
      have hs : ∀ ε : ℝ, Real.sqrt (t ^ 2 + ε ^ 2) ≠ 0 := fun ε =>
        (Real.sqrt_pos.2 (by positivity)).ne'
      unfold posApprox'
      exact ((continuous_const.add (continuous_const.div (by fun_prop) hs)).div_const 2).sub
        ((continuous_pow 2).div (by fun_prop) fun ε => by positivity)
    have h := (hc.tendsto 0).comp hε
    have hv : posApprox' 0 t = if 0 < t then 1 else 0 := by
      simp only [posApprox']
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, zero_div, sub_zero]
      rcases lt_or_gt_of_ne ht with hneg | hpos
      · rw [abs_of_neg hneg, if_neg (not_lt.2 hneg.le), div_neg, div_self ht]
        ring
      · rw [abs_of_pos hpos, if_pos hpos, div_self ht]
        ring
    rw [← hv]
    exact h

/-- **Stampacchia, weak-derivative form.** For `u, g ∈ L²(ℝ³)` with `IsWeakPartialDeriv u g i`, the
weak partial derivative of `max (Re u) 0` is `1_{Re u > 0} · Re g`. -/
theorem isWeakPartialDeriv_posPart {u g : E3 → ℂ} {i : Fin 3} (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) (h : IsWeakPartialDeriv u g i) :
    IsWeakPartialDeriv (fun x => ((max (u x).re 0 : ℝ) : ℂ))
      (fun x => (((if 0 < (u x).re then 1 else 0) * (g x).re : ℝ) : ℂ)) i :=
  isWeakPartialDeriv_comp_re_of_tendsto hu hg h (M := 1)
    (F := fun k => posApprox (1 / ((k : ℝ) + 1))) (F' := fun k => posApprox' (1 / ((k : ℝ) + 1)))
    (fun k t => hasDerivAt_posApprox (by positivity) t)
    (fun k => continuous_posApprox' (by positivity))
    (fun k t => abs_posApprox'_le (by positivity) t)
    (fun k => posApprox_zero (by positivity)) tendsto_posApprox tendsto_posApprox'

/-- **Stampacchia, `H¹` form.** For `u ∈ H¹(ℝ³)` with weak gradient `G`,
`u⁺ = max (Re u) 0 ∈ H¹(ℝ³)`
with weak gradient `1_{Re u > 0} · Re G`. -/
theorem isH1_posPart {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (hu : IsH1WithGradient u G) :
    IsH1WithGradient (fun x => ((max (u x).re 0 : ℝ) : ℂ))
      (fun i x => (((if 0 < (u x).re then 1 else 0) * (G i x).re : ℝ) : ℂ)) := by
  have hind : Measurable fun t : ℝ => if 0 < t then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const
  have hre : AEMeasurable (fun x => (u x).re) volume :=
    (Complex.continuous_re.comp_aestronglyMeasurable hu.1.aestronglyMeasurable).aemeasurable
  refine ⟨?_, fun i => ⟨?_, isWeakPartialDeriv_posPart hu.1 (hu.2 i).1 (hu.2 i).2⟩⟩
  · refine hu.1.of_le ((Complex.continuous_ofReal.comp (Complex.continuous_re.max
      continuous_const)).comp_aestronglyMeasurable hu.1.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (Complex.abs_re_le_norm _)) (norm_nonneg _)
  · refine (hu.2 i).1.of_le (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((hind.comp_aemeasurable hre).aestronglyMeasurable.mul
        (Complex.continuous_re.comp_aestronglyMeasurable (hu.2 i).1.aestronglyMeasurable)))
      (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_real, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    split_ifs
    · rw [abs_one, one_mul]
      exact Complex.abs_re_le_norm _
    · rw [abs_zero, zero_mul]
      exact norm_nonneg _

end LiebThirringSum

end CopyStampacchia

section CopyStampacchiaSplit

/-!
# Stampacchia's lemma for `IsWeakPartialDeriv`: level set, negative part, kinetic split

Three consequences of the limit form of the chain rule
(`isWeakPartialDeriv_comp_re_of_tendsto`):

* **level set.** For `u, g ∈ L²(ℝ³)` with `IsWeakPartialDeriv u g i`,
  `1_{Re u = 0} · Re g = 0` almost everywhere. The family
  `G_ε(t) = ε arctan (t/ε)`, `ε = 1/(k+1)`, has `G_ε(0) = 0`,
  `G_ε' (t) = ε²/(ε² + t²) ∈ [0, 1]`, `G_ε → 0` and `G_ε' → 1_{t = 0}` at every `t`,
  so the zero function has weak partial derivative `1_{Re u = 0} · Re g`; a locally
  integrable function orthogonal to every smooth compactly supported test function vanishes
  almost everywhere (mathlib `ae_eq_zero_of_integral_contDiff_smul_eq_zero`).
* **negative part.** `u⁻ = max (-Re u) 0 ∈ H¹(ℝ³)` with weak gradient `-1_{Re u < 0} · Re G`
  (`isH1_posPart` applied to `-u`).
* **kinetic split.** For a real gradient (`Im G = 0`),
  `∫ |∇u|² = ∫ |∇u⁺|² + ∫ |∇u⁻|²`.
-/

open MeasureTheory Filter Set Function
open scoped Topology ENNReal ContDiff

namespace LiebThirringSum

/-- The smoothing family of the zero function whose derivative tends to `1_{t = 0}`:
`G_ε(t) = ε arctan (t/ε)`. -/
noncomputable def levelApprox (ε t : ℝ) : ℝ :=
  ε * Real.arctan (t / ε)

/-- The derivative of `levelApprox ε`. -/
noncomputable def levelApprox' (ε t : ℝ) : ℝ :=
  ε ^ 2 / (ε ^ 2 + t ^ 2)

theorem hasDerivAt_levelApprox {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (levelApprox ε) (levelApprox' ε t) t := by
  have h3 : HasDerivAt (fun t : ℝ => Real.arctan (t / ε)) (1 / (1 + (t / ε) ^ 2) * (1 / ε)) t :=
    ((hasDerivAt_id t).div_const ε).arctan
  have h := h3.const_mul ε
  have hε' : ε ≠ 0 := hε.ne'
  have hd : ε ^ 2 + t ^ 2 ≠ 0 := by positivity
  refine HasDerivAt.congr_deriv (f := levelApprox ε) h ?_
  unfold levelApprox'
  field_simp

theorem continuous_levelApprox' {ε : ℝ} (hε : 0 < ε) : Continuous (levelApprox' ε) := by
  unfold levelApprox'
  exact continuous_const.div (by fun_prop) fun t => by positivity

theorem abs_levelApprox'_le {ε : ℝ} (hε : 0 < ε) (t : ℝ) : |levelApprox' ε t| ≤ 1 := by
  unfold levelApprox'
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  nlinarith [sq_nonneg t]

theorem levelApprox_zero (ε : ℝ) : levelApprox ε 0 = 0 := by
  simp [levelApprox]

theorem tendsto_levelApprox (t : ℝ) :
    Tendsto (fun k : ℕ => levelApprox (1 / ((k : ℝ) + 1)) t) atTop (𝓝 0) := by
  have hε : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine squeeze_zero_norm (a := fun k : ℕ => 1 / ((k : ℝ) + 1) * (Real.pi / 2))
    (fun k => ?_) ?_
  · rw [levelApprox, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity)]
    gcongr
    exact abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  · simpa using hε.mul_const (Real.pi / 2)

theorem tendsto_levelApprox' (t : ℝ) :
    Tendsto (fun k : ℕ => levelApprox' (1 / ((k : ℝ) + 1)) t) atTop
      (𝓝 (if t = 0 then 1 else 0)) := by
  have hε : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rcases eq_or_ne t 0 with rfl | ht
  · have hz : ∀ k : ℕ, levelApprox' (1 / ((k : ℝ) + 1)) 0 = 1 := fun k => by
      have hk : (1 / ((k : ℝ) + 1)) ^ 2 ≠ 0 := by positivity
      simp only [levelApprox']
      rw [zero_pow two_ne_zero, add_zero, div_self hk]
    simp only [hz, if_true]
    exact tendsto_const_nhds
  · have ht2 : 0 < t ^ 2 := by positivity
    have hc : Continuous fun ε : ℝ => levelApprox' ε t := by
      unfold levelApprox'
      exact (continuous_pow 2).div (by fun_prop) fun ε => by positivity
    have h := (hc.tendsto 0).comp hε
    have hv : levelApprox' 0 t = if t = 0 then 1 else 0 := by
      simp [levelApprox', ht]
    rw [← hv]
    exact h

/-- **Level set, weak-derivative form.** For `u, g ∈ L²(ℝ³)` with `IsWeakPartialDeriv u g i`, the
zero function has weak partial derivative `1_{Re u = 0} · Re g`. -/
theorem isWeakPartialDeriv_zero_levelSet {u g : E3 → ℂ} {i : Fin 3} (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) (h : IsWeakPartialDeriv u g i) :
    IsWeakPartialDeriv (fun _ => (0 : ℂ))
      (fun x => (((if (u x).re = 0 then 1 else 0) * (g x).re : ℝ) : ℂ)) i := by
  have hW := isWeakPartialDeriv_comp_re_of_tendsto hu hg h (M := 1)
    (F := fun k => levelApprox (1 / ((k : ℝ) + 1)))
    (F' := fun k => levelApprox' (1 / ((k : ℝ) + 1)))
    (Φ := fun _ => 0) (H := fun t => if t = 0 then 1 else 0)
    (fun k t => hasDerivAt_levelApprox (by positivity) t)
    (fun k => continuous_levelApprox' (by positivity))
    (fun k t => abs_levelApprox'_le (by positivity) t)
    (fun k => levelApprox_zero _) tendsto_levelApprox tendsto_levelApprox'
  intro ψ hψd hψc
  simpa only [Complex.ofReal_zero] using hW ψ hψd hψc

/-- **Stampacchia, level set, product form.** For `u, g ∈ L²(ℝ³)` with
`IsWeakPartialDeriv u g i`, `1_{Re u = 0} · Re g = 0` almost everywhere. -/
theorem ae_indicator_levelSet_mul_eq_zero {u g : E3 → ℂ} {i : Fin 3} (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) (h : IsWeakPartialDeriv u g i) :
    (fun x => (if (u x).re = 0 then 1 else 0) * (g x).re) =ᵐ[volume] 0 := by
  have hW := isWeakPartialDeriv_zero_levelSet hu hg h
  have hind : Measurable fun t : ℝ => if t = 0 then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have hre : AEMeasurable (fun x => (u x).re) volume :=
    (Complex.continuous_re.comp_aestronglyMeasurable hu.aestronglyMeasurable).aemeasurable
  have hL : MemLp (fun x => (if (u x).re = 0 then 1 else 0) * (g x).re) 2 volume := by
    refine hg.of_le ((hind.comp_aemeasurable hre).aestronglyMeasurable.mul
        (Complex.continuous_re.comp_aestronglyMeasurable hg.aestronglyMeasurable))
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    split_ifs
    · rw [abs_one, one_mul]
      exact Complex.abs_re_le_norm _
    · rw [abs_zero, zero_mul]
      exact norm_nonneg _
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hL.locallyIntegrable (by norm_num))
    fun φ hφd hφc => ?_
  have hψd : ContDiff ℝ ∞ (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hφd
  have hψc : HasCompactSupport (fun x => (φ x : ℂ)) := hφc.comp_left Complex.ofReal_zero
  have h1 := hW _ hψd hψc
  simp only [zero_mul, integral_zero, zero_eq_neg] at h1
  have h2 : ∫ x, (((if (u x).re = 0 then 1 else 0) * (g x).re * φ x : ℝ) : ℂ) = 0 := by
    simpa only [Complex.ofReal_mul] using h1
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at h2
  refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans h2
  simp only [smul_eq_mul]
  ring

/-- **Stampacchia, level set.** For `u, g ∈ L²(ℝ³)` with `IsWeakPartialDeriv u g i`,
`Re g = 0` almost everywhere on `{Re u = 0}`. -/
theorem ae_levelSet_eq_zero {u g : E3 → ℂ} {i : Fin 3} (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) (h : IsWeakPartialDeriv u g i) :
    (fun x => if (u x).re = 0 then (g x).re else 0) =ᵐ[volume] 0 := by
  refine (ae_indicator_levelSet_mul_eq_zero hu hg h).mono fun x hx => ?_
  simp only [Pi.zero_apply] at hx ⊢
  split_ifs at hx ⊢
  · simpa using hx
  · rfl

/-- Weak partial derivatives change sign with the function. -/
theorem isWeakPartialDeriv_neg {u g : E3 → ℂ} {i : Fin 3} (h : IsWeakPartialDeriv u g i) :
    IsWeakPartialDeriv (fun x => -u x) (fun x => -g x) i := by
  intro φ hφd hφc
  simp only [neg_mul, integral_neg, h φ hφd hφc]

/-- `-u ∈ H¹(ℝ³)` with weak gradient `-G`. -/
theorem isH1_neg {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (hu : IsH1WithGradient u G) :
    IsH1WithGradient (fun x => -u x) (fun i x => -G i x) :=
  ⟨hu.1.neg, fun i => ⟨(hu.2 i).1.neg, isWeakPartialDeriv_neg (hu.2 i).2⟩⟩

/-- **Stampacchia, negative part.** For `u ∈ H¹(ℝ³)` with weak gradient `G`,
`u⁻ = max (-Re u) 0 ∈ H¹(ℝ³)` with weak gradient `-1_{Re u < 0} · Re G`. -/
theorem isH1_negPart {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (hu : IsH1WithGradient u G) :
    IsH1WithGradient (fun x => ((max (-(u x).re) 0 : ℝ) : ℂ))
      (fun i x => ((-((if (u x).re < 0 then 1 else 0) * (G i x).re) : ℝ) : ℂ)) := by
  simpa only [Complex.neg_re, neg_pos, mul_neg] using isH1_posPart (isH1_neg hu)

/-- **Kinetic split.** For `u ∈ H¹(ℝ³)` with a real weak gradient `G`,
`∫ |∇u|² = ∫ |∇u⁺|² + ∫ |∇u⁻|²`, where `∇u⁺ = 1_{Re u > 0} · Re G` and
`∇u⁻ = -1_{Re u < 0} · Re G` are the gradients of `isH1_posPart` and `isH1_negPart`. -/
theorem kinetic_eq_posPart_add_negPart {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ}
    (hu : IsH1WithGradient u G) (hG : ∀ i x, (G i x).im = 0) :
    kinetic G =
      kinetic (fun i x => (((if 0 < (u x).re then 1 else 0) * (G i x).re : ℝ) : ℂ)) +
        kinetic (fun i x => ((-((if (u x).re < 0 then 1 else 0) * (G i x).re) : ℝ) : ℂ)) := by
  unfold kinetic
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 := ae_indicator_levelSet_mul_eq_zero hu.1 (hu.2 i).1 (hu.2 i).2
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal
      (‖(((if 0 < (u x).re then 1 else 0) * (G i x).re : ℝ) : ℂ)‖ ^ 2)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((((isH1_posPart hu).2 i).1.aestronglyMeasurable.norm.aemeasurable.pow_const 2))
  refine (lintegral_congr_ae (h0.mono fun x hx => ?_)).trans (lintegral_add_left' hmeas _)
  simp only [Pi.zero_apply] at hx
  have hn : ‖G i x‖ ^ 2 = (G i x).re ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hG i x]
    ring
  have key : (G i x).re ^ 2 = ((if 0 < (u x).re then 1 else 0) * (G i x).re) ^ 2 +
      (-((if (u x).re < 0 then 1 else 0) * (G i x).re)) ^ 2 := by
    rcases lt_trichotomy (u x).re 0 with ha | ha | ha
    · simp [ha, not_lt.2 ha.le]
    · simp only [ha, if_true, one_mul] at hx
      simp [ha, hx]
    · simp [ha, not_lt.2 ha.le]
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    hn, key, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]

end LiebThirringSum

end CopyStampacchiaSplit

section CopyMixing

set_option autoImplicit false

/-!
# Unitary mixing of an orthonormal family

For a unitary `N × N` matrix `W`, the family `(W u)_j = ∑_k W_{jk} u_k` of an orthonormal family
`u` in `H¹(ℝ³)` is again an orthonormal family in `H¹(ℝ³)`, with weak gradients
`(W G)_j = ∑_k W_{jk} G_k`, the same density `∑_j |u_j|²` at every point and the same total kinetic
energy. This is the invariance used by every argument that rotates the orbitals of a pair.
-/

open MeasureTheory
open scoped ContDiff

namespace LiebThirringSum

/-- The mixed family `(W u)_j = ∑_k W_{jk} u_k`. -/
def mix {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (u : Fin N → E3 → ℂ) : Fin N → E3 → ℂ :=
  fun j x ↦ ∑ k, W j k * u k x

/-- The mixed gradients `(W G)_j = ∑_k W_{jk} G_k`. -/
def mixGrad {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (G : Fin N → Fin 3 → E3 → ℂ) :
    Fin N → Fin 3 → E3 → ℂ :=
  fun j i x ↦ ∑ k, W j k * G k i x

/-- The algebraic core: `∑_j conj((W a)_j) (W b)_j = ∑_k conj(a_k) b_k` when `W* W = 1`. -/
theorem sum_conj_mix {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ} (hW : star W * W = 1)
    (a b : Fin N → ℂ) :
    ∑ j, starRingEnd ℂ (∑ k, W j k * a k) * (∑ l, W j l * b l)
      = ∑ k, starRingEnd ℂ (a k) * b k := by
  have h : ∀ k l, ∑ j, starRingEnd ℂ (W j k) * W j l = if k = l then 1 else 0 := by
    intro k l
    have := congrFun (congrFun hW k) l
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using this
  calc ∑ j, starRingEnd ℂ (∑ k, W j k * a k) * (∑ l, W j l * b l)
      = ∑ k, ∑ l, starRingEnd ℂ (a k) * b l * ∑ j, starRingEnd ℂ (W j k) * W j l := by
        simp only [map_sum, map_mul]
        simp only [Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm.trans
          (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_))
        ring
    _ = ∑ k, starRingEnd ℂ (a k) * b k := by
        simp [h, mul_ite, Finset.sum_ite_eq]

/-- Pointwise invariance of `∑_j |·|²` under a unitary matrix. -/
theorem sum_norm_sq_mix {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ} (hW : star W * W = 1)
    (a : Fin N → ℂ) :
    ∑ j, ‖∑ k, W j k * a k‖ ^ 2 = ∑ k, ‖a k‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.conj_mul']
  exact sum_conj_mix hW a a

/-- Weak derivatives of finite linear combinations. -/
theorem isWeakPartialDeriv_sum {N : ℕ} (c : Fin N → ℂ) {u g : Fin N → E3 → ℂ} {i : Fin 3}
    (hu : ∀ k, MemLp (u k) 2) (hg : ∀ k, MemLp (g k) 2)
    (h : ∀ k, IsWeakPartialDeriv (u k) (g k) i) :
    IsWeakPartialDeriv (fun x ↦ ∑ k, c k * u k x) (fun x ↦ ∑ k, c k * g k x) i := by
  intro φ hφ hφc
  have e1 : ∫ x, (∑ k, c k * u k x) * fderiv ℝ φ x (EuclideanSpace.single i 1)
      = ∑ k, c k * ∫ x, u k x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ fun k _ ↦ ?_]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← integral_const_mul]
      congr 1
      funext x
      ring
    · exact ((integrable_weak_left (hu k) hφ hφc i).const_mul (c k)).congr
        (Filter.Eventually.of_forall fun x ↦ by simp only; ring)
  have e2 : ∫ x, (∑ k, c k * g k x) * φ x = ∑ k, c k * ∫ x, g k x * φ x := by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ fun k _ ↦ ?_]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← integral_const_mul]
      congr 1
      funext x
      ring
    · exact ((integrable_weak_right (hg k) hφ hφc).const_mul (c k)).congr
        (Filter.Eventually.of_forall fun x ↦ by simp only; ring)
  rw [e1, e2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h k φ hφ hφc]
  ring

theorem memLp_mix {N : ℕ} (c : Fin N → ℂ) {u : Fin N → E3 → ℂ} (hu : ∀ k, MemLp (u k) 2) :
    MemLp (fun x ↦ ∑ k, c k * u k x) 2 :=
  memLp_finsetSum _ fun k _ ↦ (hu k).const_mul (c k)

/-- Unitary mixing keeps a family in `H¹(ℝ³)` with the mixed gradients. -/
theorem isH1_mix {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) {u : Fin N → E3 → ℂ}
    {G : Fin N → Fin 3 → E3 → ℂ} (hH : ∀ j, IsH1WithGradient (u j) (G j)) (j : Fin N) :
    IsH1WithGradient (mix W u j) (mixGrad W G j) := by
  refine ⟨memLp_mix (W j) fun k ↦ (hH k).1, fun i ↦ ⟨memLp_mix (W j) fun k ↦ ((hH k).2 i).1, ?_⟩⟩
  exact isWeakPartialDeriv_sum (W j) (fun k ↦ (hH k).1) (fun k ↦ ((hH k).2 i).1)
    fun k ↦ ((hH k).2 i).2

/-- Unitary mixing keeps a family orthonormal. -/
theorem isOrthonormalFamily_mix {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) {u : Fin N → E3 → ℂ} (hu : ∀ k, MemLp (u k) 2)
    (hO : IsOrthonormalFamily u) : IsOrthonormalFamily (mix W u) := by
  intro j j'
  have hint : ∀ k l, Integrable (fun x ↦ starRingEnd ℂ (W j k) * W j' l *
      (starRingEnd ℂ (u k x) * u l x)) :=
    fun k l ↦ (integrable_l2Inner (hu k) (hu l)).const_mul _
  have e : l2Inner (mix W u j) (mix W u j')
      = ∑ k, ∑ l, starRingEnd ℂ (W j k) * W j' l * l2Inner (u k) (u l) := by
    unfold l2Inner mix
    have hpt : ∀ x, starRingEnd ℂ (∑ k, W j k * u k x) * (∑ l, W j' l * u l x)
        = ∑ k, ∑ l, starRingEnd ℂ (W j k) * W j' l * (starRingEnd ℂ (u k x) * u l x) := by
      intro x
      simp only [map_sum, map_mul, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint k l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hint k l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul]
  have hW' : W * star W = 1 := Matrix.mem_unitaryGroup_iff.1 hW
  have h2 : ∑ k, W j' k * starRingEnd ℂ (W j k) = if j' = j then 1 else 0 := by
    have := congrFun (congrFun hW' j') j
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using this
  have hO' : ∀ k l, l2Inner (u k) (u l) = if k = l then 1 else 0 := hO
  rw [e]
  simp only [hO', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [show (if j = j' then (1 : ℂ) else 0) = if j' = j then 1 else 0 from by
    by_cases hjj : j = j' <;> simp [hjj, eq_comm], ← h2]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Unitary mixing keeps the density. -/
theorem density_mix {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) (u : Fin N → E3 → ℂ) (x : E3) :
    density (mix W u) x = density u x :=
  sum_norm_sq_mix (Matrix.mem_unitaryGroup_iff'.1 hW) fun k ↦ u k x

/-- Unitary mixing keeps the total kinetic energy. -/
theorem kinetic_mix {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) {G : Fin N → Fin 3 → E3 → ℂ}
    (hG : ∀ k i, MemLp (G k i) 2) :
    ∑ j, kinetic (mixGrad W G j) = ∑ k, kinetic (G k) := by
  have hW' := Matrix.mem_unitaryGroup_iff'.1 hW
  have meas : ∀ (f : E3 → ℂ), MemLp f 2 →
      AEMeasurable (fun x ↦ ENNReal.ofReal (‖f x‖ ^ 2)) :=
    fun f hf ↦ (hf.aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
  unfold kinetic mixGrad
  rw [Finset.sum_comm, Finset.sum_comm (f := fun k i ↦ ∫⁻ x, ENNReal.ofReal (‖G k i x‖ ^ 2))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← lintegral_finsetSum' _ fun j _ ↦ meas _ (memLp_mix (W j) fun k ↦ hG k i),
    ← lintegral_finsetSum' _ fun k _ ↦ meas _ (hG k i)]
  refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity,
    ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
  rw [sum_norm_sq_mix hW' fun k ↦ G k i x]

/-- Unitary mixing: orthonormality, `H¹` with the mixed gradients, density and total kinetic
energy are all preserved. -/
theorem mix_invariance {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) {u : Fin N → E3 → ℂ}
    {G : Fin N → Fin 3 → E3 → ℂ} (hH : ∀ j, IsH1WithGradient (u j) (G j))
    (hO : IsOrthonormalFamily u) :
    (∀ j, IsH1WithGradient (mix W u j) (mixGrad W G j)) ∧ IsOrthonormalFamily (mix W u) ∧
      (∀ x, density (mix W u) x = density u x) ∧
      ∑ j, kinetic (mixGrad W G j) = ∑ j, kinetic (G j) :=
  ⟨isH1_mix W hH, isOrthonormalFamily_mix hW (fun k ↦ (hH k).1) hO, density_mix hW u,
    kinetic_mix hW fun k i ↦ ((hH k).2 i).1⟩

end LiebThirringSum

end CopyMixing

section CopyReality

set_option autoImplicit false

/-!
# Real and imaginary parts of a function in `H¹(ℝ³)`

For `u ∈ H¹(ℝ³)` with weak gradient `G`, the conjugate `ū` has weak gradient `Ḡ`, and the
real and imaginary parts `Re u`, `Im u` (as complex-valued functions) have weak gradients `Re G`,
`Im G`. Pointwise `|u|² = (Re u)² + (Im u)²`, and the kinetic energy splits:
`∫ |∇u|² = ∫ |∇ Re u|² + ∫ |∇ Im u|²`. This is the first step of the reduction of the kinetic
inequality for orthonormal families to real-valued families.
-/

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace LiebThirringSum

/-- The weak partial derivative of the conjugate is the conjugate of the weak partial derivative. -/
theorem isWeakPartialDeriv_conj {u g : E3 → ℂ} {i : Fin 3} (h : IsWeakPartialDeriv u g i) :
    IsWeakPartialDeriv (fun x ↦ conj (u x)) (fun x ↦ conj (g x)) i := by
  intro φ hφ hφc
  set ψ : E3 → ℂ := fun x ↦ conj (φ x) with hψdef
  have hψ : ContDiff ℝ ∞ ψ := Complex.conjCLE.contDiff.comp hφ
  have hψc : HasCompactSupport ψ := hφc.comp_left (map_zero _)
  have hd : ∀ x, fderiv ℝ ψ x (EuclideanSpace.single i 1)
      = conj (fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
    intro x
    have : ψ = Complex.conjCLE ∘ φ := rfl
    rw [this, Complex.conjCLE.comp_fderiv]
    rfl
  have key := h ψ hψ hψc
  simp_rw [hd] at key
  have e1 : ∫ x, conj (u x) * fderiv ℝ φ x (EuclideanSpace.single i 1)
      = conj (∫ x, u x * conj (fderiv ℝ φ x (EuclideanSpace.single i 1))) := by
    rw [← integral_conj]
    congr 1
    funext x
    simp
  have e2 : ∫ x, conj (g x) * φ x = conj (∫ x, g x * ψ x) := by
    rw [← integral_conj]
    congr 1
    funext x
    simp [hψdef]
  rw [e1, e2, key, map_neg]

theorem memLp_conj {u : E3 → ℂ} (hu : MemLp u 2) : MemLp (fun x ↦ conj (u x)) 2 :=
  hu.star

/-- The real part `Re u` (as a complex-valued function) has weak gradient `Re G`. -/
theorem isWeakPartialDeriv_re {u g : E3 → ℂ} {i : Fin 3} (hu : MemLp u 2) (hg : MemLp g 2)
    (h : IsWeakPartialDeriv u g i) :
    IsWeakPartialDeriv (fun x ↦ ((u x).re : ℂ)) (fun x ↦ ((g x).re : ℂ)) i := by
  have hs := isWeakPartialDeriv_sum (N := 2) ![1 / 2, 1 / 2]
    (u := ![u, fun x ↦ conj (u x)]) (g := ![g, fun x ↦ conj (g x)]) (i := i)
    (fun k ↦ by fin_cases k <;> simp [hu, memLp_conj hu])
    (fun k ↦ by fin_cases k <;> simp [hg, memLp_conj hg])
    (fun k ↦ by fin_cases k <;> simp [h, isWeakPartialDeriv_conj h])
  have e1 : (fun x ↦ ((u x).re : ℂ)) = fun x ↦ ∑ k, ![(1 / 2 : ℂ), 1 / 2] k *
      (![u, fun x ↦ conj (u x)] : Fin 2 → E3 → ℂ) k x := by
    funext x
    rw [Complex.re_eq_add_conj, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have e2 : (fun x ↦ ((g x).re : ℂ)) = fun x ↦ ∑ k, ![(1 / 2 : ℂ), 1 / 2] k *
      (![g, fun x ↦ conj (g x)] : Fin 2 → E3 → ℂ) k x := by
    funext x
    rw [Complex.re_eq_add_conj, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [e1, e2]
  exact hs

/-- The imaginary part `Im u` (as a complex-valued function) has weak gradient `Im G`. -/
theorem isWeakPartialDeriv_im {u g : E3 → ℂ} {i : Fin 3} (hu : MemLp u 2) (hg : MemLp g 2)
    (h : IsWeakPartialDeriv u g i) :
    IsWeakPartialDeriv (fun x ↦ ((u x).im : ℂ)) (fun x ↦ ((g x).im : ℂ)) i := by
  have hs := isWeakPartialDeriv_sum (N := 2) ![1 / (2 * Complex.I), -(1 / (2 * Complex.I))]
    (u := ![u, fun x ↦ conj (u x)]) (g := ![g, fun x ↦ conj (g x)]) (i := i)
    (fun k ↦ by fin_cases k <;> simp [hu, memLp_conj hu])
    (fun k ↦ by fin_cases k <;> simp [hg, memLp_conj hg])
    (fun k ↦ by fin_cases k <;> simp [h, isWeakPartialDeriv_conj h])
  have e1 : (fun x ↦ ((u x).im : ℂ)) = fun x ↦ ∑ k, ![1 / (2 * Complex.I),
      -(1 / (2 * Complex.I))] k * (![u, fun x ↦ conj (u x)] : Fin 2 → E3 → ℂ) k x := by
    funext x
    rw [Complex.im_eq_sub_conj, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have e2 : (fun x ↦ ((g x).im : ℂ)) = fun x ↦ ∑ k, ![1 / (2 * Complex.I),
      -(1 / (2 * Complex.I))] k * (![g, fun x ↦ conj (g x)] : Fin 2 → E3 → ℂ) k x := by
    funext x
    rw [Complex.im_eq_sub_conj, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [e1, e2]
  exact hs

theorem memLp_re {u : E3 → ℂ} (hu : MemLp u 2) : MemLp (fun x ↦ ((u x).re : ℂ)) 2 :=
  (hu.re).ofReal

theorem memLp_im {u : E3 → ℂ} (hu : MemLp u 2) : MemLp (fun x ↦ ((u x).im : ℂ)) 2 :=
  (hu.im).ofReal

/-- The real part of a function in `H¹(ℝ³)` is in `H¹(ℝ³)` with the real part of the
gradient. -/
theorem isH1_re {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (h : IsH1WithGradient u G) :
    IsH1WithGradient (fun x ↦ ((u x).re : ℂ)) (fun i x ↦ ((G i x).re : ℂ)) :=
  ⟨memLp_re h.1, fun i ↦ ⟨memLp_re (h.2 i).1, isWeakPartialDeriv_re h.1 (h.2 i).1 (h.2 i).2⟩⟩

/-- The imaginary part of a function in `H¹(ℝ³)` is in `H¹(ℝ³)` with the imaginary part of the
gradient. -/
theorem isH1_im {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (h : IsH1WithGradient u G) :
    IsH1WithGradient (fun x ↦ ((u x).im : ℂ)) (fun i x ↦ ((G i x).im : ℂ)) :=
  ⟨memLp_im h.1, fun i ↦ ⟨memLp_im (h.2 i).1, isWeakPartialDeriv_im h.1 (h.2 i).1 (h.2 i).2⟩⟩

/-- Pointwise `|z|² = (Re z)² + (Im z)²`, written with the complex-valued parts. -/
theorem norm_sq_re_add_im (z : ℂ) : ‖z‖ ^ 2 = ‖(z.re : ℂ)‖ ^ 2 + ‖(z.im : ℂ)‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, Complex.normSq_apply]
  ring

/-- The kinetic energy splits into the kinetic energies of the real and imaginary parts. -/
theorem kinetic_re_add_im {G : Fin 3 → E3 → ℂ} (hG : ∀ i, MemLp (G i) 2) :
    kinetic G = kinetic (fun i x ↦ ((G i x).re : ℂ)) + kinetic (fun i x ↦ ((G i x).im : ℂ)) := by
  unfold kinetic
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have meas : AEMeasurable (fun x ↦ ENNReal.ofReal (‖((G i x).re : ℂ)‖ ^ 2)) :=
    ((memLp_re (hG i)).aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
  rw [← lintegral_add_left' meas]
  refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), norm_sq_re_add_im]

/-- The density of a family is the sum of the densities of its real and imaginary parts. -/
theorem density_re_add_im {N : ℕ} (u : Fin N → E3 → ℂ) (x : E3) :
    density u x = density (fun j y ↦ ((u j y).re : ℂ)) x
      + density (fun j y ↦ ((u j y).im : ℂ)) x := by
  unfold density
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ norm_sq_re_add_im (u j x)

end LiebThirringSum

end CopyReality

section CopyHypersimplex

set_option autoImplicit false

/-!
# A convex function below an affine one on the hypersimplex

Let `Φ` be convex and `Ψ` concave along segments of the box `[0, 1]^ι` (values in
`ℝ≥0∞`). If `Φ ≤ Ψ` at every vertex of the hypersimplex `{x ∈ [0, 1]^ι : ∑ x = N}`, i.e. at
every `0/1` vector with exactly `N` ones, then `Φ ≤ Ψ` on the whole hypersimplex. The proof
moves a point with two fractional coordinates `i ≠ j` along `e_i - e_j` to the two ends of the
segment inside the box; each end has fewer fractional coordinates, and the point is a convex
combination of the two ends. A point of the hypersimplex never has exactly one fractional
coordinate, since its coordinate sum is an integer.
-/

open Finset

namespace LiebThirringSum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The vertex of the hypersimplex with ones on `S`. -/
def vertexOf (S : Finset ι) : ι → ℝ := fun k ↦ if k ∈ S then 1 else 0

/-- The set of fractional coordinates of `x`. -/
noncomputable def fracSet (x : ι → ℝ) : Finset ι := univ.filter fun k ↦ 0 < x k ∧ x k < 1

omit [DecidableEq ι] in
/-- A point of the box with integer coordinate sum has no single fractional coordinate. -/
theorem exists_second_frac {N : ℕ} {x : ι → ℝ} (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1)
    (hs : ∑ k, x k = N) {i : ι} (hi0 : 0 < x i) (hi1 : x i < 1) :
    ∃ j, j ≠ i ∧ 0 < x j ∧ x j < 1 := by
  by_contra hno
  classical
  push Not at hno
  have h01 : ∀ k ∈ univ.erase i, x k = if x k = 1 then 1 else 0 := by
    intro k hk
    have hki := Finset.ne_of_mem_erase hk
    by_cases h1 : x k = 1
    · simp [h1]
    · have : x k = 0 := by
        rcases (hx k).1.lt_or_eq with h | h
        · exact absurd (lt_of_le_of_ne (hx k).2 h1) (not_lt.2 (hno k hki h))
        · exact h.symm
      simp [this]
  have hsum : ∑ k ∈ univ.erase i, x k = ((univ.erase i).filter fun k ↦ x k = 1).card := by
    rw [Finset.sum_congr rfl h01, Finset.sum_boole]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hsum] at hs
  set c := ((univ.erase i).filter fun k ↦ x k = 1).card
  have hxi : x i = ((N - c : ℤ) : ℝ) := by push_cast; linarith
  rw [hxi] at hi0 hi1
  have h0 : (0 : ℤ) < N - c := by exact_mod_cast hi0
  have h1 : (N - c : ℤ) < 1 := by exact_mod_cast hi1
  omega

/-- **Hypersimplex lemma.** A function convex on the box lies below a function concave on the box on
the whole hypersimplex as soon as it does at its vertices. -/
theorem le_on_hypersimplex (N : ℕ) (Φ Ψ : (ι → ℝ) → ENNReal)
    (hΦ : ∀ x y : ι → ℝ, (∀ k, 0 ≤ x k ∧ x k ≤ 1) → (∀ k, 0 ≤ y k ∧ y k ≤ 1) →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        Φ (θ • x + (1 - θ) • y) ≤ ENNReal.ofReal θ * Φ x + ENNReal.ofReal (1 - θ) * Φ y)
    (hΨ : ∀ x y : ι → ℝ, (∀ k, 0 ≤ x k ∧ x k ≤ 1) → (∀ k, 0 ≤ y k ∧ y k ≤ 1) →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        ENNReal.ofReal θ * Ψ x + ENNReal.ofReal (1 - θ) * Ψ y ≤ Ψ (θ • x + (1 - θ) • y))
    (hv : ∀ S : Finset ι, S.card = N → Φ (vertexOf S) ≤ Ψ (vertexOf S))
    (x : ι → ℝ) (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1) (hs : ∑ k, x k = N) : Φ x ≤ Ψ x := by
  suffices H : ∀ n, ∀ x : ι → ℝ, (fracSet x).card = n → (∀ k, 0 ≤ x k ∧ x k ≤ 1) →
      ∑ k, x k = N → Φ x ≤ Ψ x from H _ x rfl hx hs
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hn hx hs
  by_cases hF : ∃ i, 0 < x i ∧ x i < 1
  · obtain ⟨i, hi0, hi1⟩ := hF
    obtain ⟨j, hji, hj0, hj1⟩ := exists_second_frac hx hs hi0 hi1
    set a := min (x i) (1 - x j) with ha
    set b := min (1 - x i) (x j) with hb
    have ha0 : 0 < a := lt_min hi0 (by linarith)
    have hb0 : 0 < b := lt_min (by linarith) hj0
    let d : ι → ℝ := fun k ↦ (if k = i then 1 else 0) - (if k = j then 1 else 0)
    have hdi : d i = 1 := by simp [d, hji.symm]
    have hdj : d j = -1 := by simp [d, hji]
    have hdk : ∀ k, k ≠ i → k ≠ j → d k = 0 := by intro k h1 h2; simp [d, h1, h2]
    have hdsum : ∑ k, d k = 0 := by simp [d, Finset.sum_sub_distrib]
    let y : ι → ℝ := fun k ↦ x k + b * d k
    let z : ι → ℝ := fun k ↦ x k - a * d k
    have hab : 0 < a + b := by linarith
    set θ := a / (a + b) with hθ
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hab]; linarith
    have hxyz : θ • y + (1 - θ) • z = x := by
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y, z, hθ]
      field_simp
      ring
    have hbi : b ≤ 1 - x i := min_le_left _ _
    have hbj : b ≤ x j := min_le_right _ _
    have hai : a ≤ x i := min_le_left _ _
    have haj : a ≤ 1 - x j := min_le_right _ _
    have hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1 := by
      intro k
      by_cases hki : k = i
      · subst hki; simp only [y, hdi]; constructor <;> linarith
      by_cases hkj : k = j
      · subst hkj; simp only [y, hdj]; constructor <;> linarith
      simp only [y, hdk k hki hkj, mul_zero, add_zero]; exact hx k
    have hz : ∀ k, 0 ≤ z k ∧ z k ≤ 1 := by
      intro k
      by_cases hki : k = i
      · subst hki; simp only [z, hdi]; constructor <;> linarith
      by_cases hkj : k = j
      · subst hkj; simp only [z, hdj]; constructor <;> linarith
      simp only [z, hdk k hki hkj, mul_zero, sub_zero]; exact hx k
    have hys : ∑ k, y k = N := by
      simp only [y, Finset.sum_add_distrib, ← Finset.mul_sum, hdsum, mul_zero, add_zero, hs]
    have hzs : ∑ k, z k = N := by
      simp only [z, Finset.sum_sub_distrib, ← Finset.mul_sum, hdsum, mul_zero, sub_zero, hs]
    have hiF : i ∈ fracSet x := by simp [fracSet, hi0, hi1]
    have hjF : j ∈ fracSet x := by simp [fracSet, hj0, hj1]
    -- each end has strictly fewer fractional coordinates
    have hsub : ∀ w : ι → ℝ, (∀ k, k ≠ i → k ≠ j → w k = x k) → (w i ∉ Set.Ioo 0 1 ∨
        w j ∉ Set.Ioo 0 1) → (fracSet w).card < n := by
      intro w hw hij
      rw [← hn]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩
      · by_cases hki : k = i
        · exact hki ▸ hiF
        by_cases hkj : k = j
        · exact hkj ▸ hjF
        simpa [fracSet, hw k hki hkj] using hk
      · rcases hij with h | h
        · rw [← heq] at hiF
          exact h (by simpa [fracSet] using hiF)
        · rw [← heq] at hjF
          exact h (by simpa [fracSet] using hjF)
    have hyc : (fracSet y).card < n := by
      refine hsub y (fun k h1 h2 ↦ by simp [y, hdk k h1 h2]) ?_
      simp only [y, hdi, hdj, Set.mem_Ioo, not_and_or, not_lt]
      rcases min_choice (1 - x i) (x j) with h | h
      · left; right; rw [hb, h]; linarith
      · right; left; rw [hb, h]; linarith
    have hzc : (fracSet z).card < n := by
      refine hsub z (fun k h1 h2 ↦ by simp [z, hdk k h1 h2]) ?_
      simp only [z, hdi, hdj, Set.mem_Ioo, not_and_or, not_lt]
      rcases min_choice (x i) (1 - x j) with h | h
      · left; left; rw [ha, h]; linarith
      · right; right; rw [ha, h]; linarith
    have hyΦ := ih _ hyc y rfl hy hys
    have hzΦ := ih _ hzc z rfl hz hzs
    calc Φ x = Φ (θ • y + (1 - θ) • z) := by rw [hxyz]
      _ ≤ ENNReal.ofReal θ * Φ y + ENNReal.ofReal (1 - θ) * Φ z := hΦ y z hy hz θ hθ0 hθ1
      _ ≤ ENNReal.ofReal θ * Ψ y + ENNReal.ofReal (1 - θ) * Ψ z := by gcongr
      _ ≤ Ψ (θ • y + (1 - θ) • z) := hΨ y z hy hz θ hθ0 hθ1
      _ = Ψ x := by rw [hxyz]
  · push Not at hF
    set S := univ.filter fun k ↦ x k = 1
    have hxS : x = vertexOf S := by
      funext k
      by_cases h1 : x k = 1
      · simp [vertexOf, S, h1]
      · have : x k = 0 := by
          rcases (hx k).1.lt_or_eq with h | h
          · exact absurd (hF k h) (not_le.2 (lt_of_le_of_ne (hx k).2 h1))
          · exact h.symm
        simp [vertexOf, S, this]
    have hcard : S.card = N := by
      have h := hs
      rw [hxS] at h
      simp only [vertexOf, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter] at h
      exact_mod_cast h
    rw [hxS]
    exact hv S hcard

end LiebThirringSum

end CopyHypersimplex

section CopyRealReduction

set_option autoImplicit false

/-!
# Reduction of the kinetic energy inequality to real orthonormal families

For every `N`, the kinetic energy inequality `KineticInequality N` follows from the same
inequality for real-valued orthonormal families with real-valued weak gradients
(`KineticInequalityReal N`). The proof uses no spectral theory of the Laplacian:

* the real and imaginary parts `v_r` (`r ∈ Fin N ⊕ Fin N`) of a complex orthonormal family form a
  real family in `H¹(ℝ³)` with the same density `∑_r v_r² = ∑_j |u_j|²` and the same total kinetic
  energy;
* the Gram matrix `M_{rs} = ∫ v_r v_s` is diagonalised by an orthonormal basis `o_k` of `ℝ^R`;
  the rotated functions `f_k = ∑_r o_{kr} v_r` keep the pointwise density and the pointwise
  `∑ |∂_i ·|²`, are pairwise orthogonal with `∫ f_k² = d_k` (the eigenvalues), `∑_k d_k = N`,
  and `d_k ≤ 1` by Bessel's inequality for the complex family;
* with `e_k = f_k / √d_k` for `d_k > 0`, the left side `K ∫ (∑ ν_k e_k²)^{5/3}` is convex and the
  right side `∑ ν_k ∫ |∇e_k|²` is affine in the weights `ν`; at a vertex of the hypersimplex
  `{0 ≤ ν ≤ 1, ∑ ν = N}` the family `(e_k)_{ν_k = 1}` is a real orthonormal family of `N`
  functions, so the hypersimplex lemma carries the real inequality to `ν = d`, which is the
  complex family.
-/

open MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace LiebThirringSum

/-- The Gram matrix `M_{rs} = ∫ v_r v_s` of a finite family of real functions. -/
noncomputable def gramL2 {R : Type*} (v : R → E3 → ℝ) : Matrix R R ℝ :=
  fun r s ↦ ∫ x, v r x * v s x

theorem gramL2_isHermitian {R : Type*} (v : R → E3 → ℝ) : (gramL2 v).IsHermitian := by
  ext r s
  simp only [Matrix.conjTranspose_apply, star_trivial, gramL2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)

/-- Rotation by an orthonormal basis of `ℝ^R` keeps `∑_r w_r²`. -/
theorem sum_sq_comb {R : Type*} [Fintype R] (o : OrthonormalBasis R ℝ (EuclideanSpace ℝ R))
    (w : R → ℝ) : ∑ k, (∑ r, o k r * w r) ^ 2 = ∑ r, w r ^ 2 := by
  have h := o.sum_sq_norm_inner_right (WithLp.toLp 2 w)
  rw [EuclideanSpace.real_norm_sq_eq] at h
  simpa [PiLp.inner_apply, mul_comm] using h

/-- Bessel's inequality for an orthonormal family of `L²(ℝ³)`. -/
theorem bessel_l2 {N : ℕ} {u : Fin N → E3 → ℂ} (hu : ∀ j, MemLp (u j) 2)
    (hO : IsOrthonormalFamily u) {e : E3 → ℂ} (he : MemLp e 2) :
    ∑ j, ‖l2Inner (u j) e‖ ^ 2 ≤ (l2Inner e e).re := by
  have hin : ∀ (f g : E3 → ℂ) (hf : MemLp f 2) (hg : MemLp g 2),
      ⟪hf.toLp f, hg.toLp g⟫_ℂ = l2Inner f g := by
    intro f g hf hg
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    simp [RCLike.inner_apply, mul_comm]
  have hON : Orthonormal ℂ fun j ↦ (hu j).toLp (u j) := by
    rw [orthonormal_iff_ite]
    intro j k
    rw [hin _ _ (hu j) (hu k)]
    exact hO j k
  have hB := hON.sum_inner_products_le (s := Finset.univ) (he.toLp e)
  simp only [hin _ _ (hu _) he] at hB
  calc ∑ j, ‖l2Inner (u j) e‖ ^ 2 ≤ ‖he.toLp e‖ ^ 2 := hB
    _ = (l2Inner e e).re := by
      rw [@norm_sq_eq_re_inner ℂ, hin _ _ he he]
      rfl

theorem integral_mul_comb {R : Type*} [Fintype R] {v : R → E3 → ℝ} (hv : ∀ r, MemLp (v r) 2)
    (r : R) (b : R → ℝ) :
    ∫ x, v r x * ∑ s, b s * v s x = ∑ s, b s * gramL2 v r s := by
  have hpt : ∀ x, v r x * ∑ s, b s * v s x = ∑ s, b s * (v r x * v s x) := by
    intro x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun s _ ↦ ?_]
  · exact Finset.sum_congr rfl fun s _ ↦ by rw [integral_const_mul]; rfl
  · exact ((hv r).integrable_mul (q := 2) (hv s)).const_mul _

theorem integral_comb_mul_comb {R : Type*} [Fintype R] {v : R → E3 → ℝ}
    (hv : ∀ r, MemLp (v r) 2) (a b : R → ℝ) :
    ∫ x, (∑ r, a r * v r x) * (∑ s, b s * v s x) = ∑ r, a r * ∑ s, b s * gramL2 v r s := by
  have hpt : ∀ x, (∑ r, a r * v r x) * (∑ s, b s * v s x)
      = ∑ r, a r * (v r x * ∑ s, b s * v s x) := by
    intro x
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hint : ∀ r, Integrable fun x ↦ v r x * ∑ s, b s * v s x := fun r ↦
    (hv r).integrable_mul (q := 2) (memLp_finsetSum _ fun s _ ↦ (hv s).const_mul (b s))
  simp_rw [hpt]
  rw [integral_finsetSum _ fun r _ ↦ ?_]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_const_mul, integral_mul_comb hv]
  · exact (hint r).const_mul _

section Spectral

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- The `k`-th eigenvector of the Gram matrix applied to the family: `f_k = ∑_r o_{kr} v_r`. -/
noncomputable def eigComb (v : R → E3 → ℝ) (k : R) (x : E3) : ℝ :=
  ∑ r, (gramL2_isHermitian v).eigenvectorBasis k r * v r x

theorem gram_mulVec_eig (v : R → E3 → ℝ) (k r : R) :
    ∑ s, (gramL2_isHermitian v).eigenvectorBasis k s * gramL2 v r s
      = (gramL2_isHermitian v).eigenvalues k * (gramL2_isHermitian v).eigenvectorBasis k r := by
  have h := congrFun ((gramL2_isHermitian v).mulVec_eigenvectorBasis k) r
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

theorem eig_orthonormal (v : R → E3 → ℝ) (k l : R) :
    ∑ r, (gramL2_isHermitian v).eigenvectorBasis k r * (gramL2_isHermitian v).eigenvectorBasis l r
      = if k = l then 1 else 0 := by
  have h := orthonormal_iff_ite.1 (gramL2_isHermitian v).eigenvectorBasis.orthonormal k l
  simpa [PiLp.inner_apply, mul_comm] using h

/-- `∫ v_r f_k = d_k o_{kr}`. -/
theorem integral_mul_eigComb {v : R → E3 → ℝ} (hv : ∀ r, MemLp (v r) 2) (r k : R) :
    ∫ x, v r x * eigComb v k x
      = (gramL2_isHermitian v).eigenvalues k * (gramL2_isHermitian v).eigenvectorBasis k r := by
  unfold eigComb
  rw [integral_mul_comb hv, gram_mulVec_eig]

/-- `∫ f_k f_l = d_k δ_{kl}`. -/
theorem integral_eigComb_mul {v : R → E3 → ℝ} (hv : ∀ r, MemLp (v r) 2) (k l : R) :
    ∫ x, eigComb v k x * eigComb v l x
      = if k = l then (gramL2_isHermitian v).eigenvalues k else 0 := by
  unfold eigComb
  rw [integral_comb_mul_comb hv]
  simp_rw [gram_mulVec_eig]
  have : ∑ r, (gramL2_isHermitian v).eigenvectorBasis k r * ((gramL2_isHermitian v).eigenvalues l
      * (gramL2_isHermitian v).eigenvectorBasis l r)
      = (gramL2_isHermitian v).eigenvalues l * if k = l then 1 else 0 := by
    rw [← eig_orthonormal v k l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [this]
  split_ifs with h
  · rw [h, mul_one]
  · rw [mul_zero]

/-- The pointwise identity `∑_k f_k² = ∑_r v_r²`, also for any other family rotated the same way. -/
theorem sum_sq_eig (v : R → E3 → ℝ) (w : R → ℝ) :
    ∑ k, (∑ r, (gramL2_isHermitian v).eigenvectorBasis k r * w r) ^ 2 = ∑ r, w r ^ 2 :=
  sum_sq_comb _ w

end Spectral

/-- Weak derivatives of finite linear combinations over any finite index type. -/
theorem isWeakPartialDeriv_fsum {R : Type*} [Fintype R] (c : R → ℂ) {u g : R → E3 → ℂ}
    {i : Fin 3} (hu : ∀ k, MemLp (u k) 2) (hg : ∀ k, MemLp (g k) 2)
    (h : ∀ k, IsWeakPartialDeriv (u k) (g k) i) :
    IsWeakPartialDeriv (fun x ↦ ∑ k, c k * u k x) (fun x ↦ ∑ k, c k * g k x) i := by
  intro φ hφ hφc
  have e1 : ∫ x, (∑ k, c k * u k x) * fderiv ℝ φ x (EuclideanSpace.single i 1)
      = ∑ k, c k * ∫ x, u k x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ fun k _ ↦ ?_]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← integral_const_mul]
      congr 1
      funext x
      ring
    · exact ((integrable_weak_left (hu k) hφ hφc i).const_mul (c k)).congr
        (Filter.Eventually.of_forall fun x ↦ by simp only; ring)
  have e2 : ∫ x, (∑ k, c k * g k x) * φ x = ∑ k, c k * ∫ x, g k x * φ x := by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ fun k _ ↦ ?_]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← integral_const_mul]
      congr 1
      funext x
      ring
    · exact ((integrable_weak_right (hg k) hφ hφc).const_mul (c k)).congr
        (Filter.Eventually.of_forall fun x ↦ by simp only; ring)
  rw [e1, e2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h k φ hφ hφc]
  ring

/-- A real linear combination of real `H¹` functions, written with real values. -/
theorem isH1_realComb {R : Type*} [Fintype R] (a : R → ℝ) {v : R → E3 → ℝ}
    {gv : R → Fin 3 → E3 → ℝ}
    (h : ∀ r, IsH1WithGradient (fun x ↦ (v r x : ℂ)) (fun i x ↦ (gv r i x : ℂ))) :
    IsH1WithGradient (fun x ↦ ((∑ r, a r * v r x : ℝ) : ℂ))
      (fun i x ↦ ((∑ r, a r * gv r i x : ℝ) : ℂ)) := by
  have e1 : (fun x ↦ ((∑ r, a r * v r x : ℝ) : ℂ)) = fun x ↦ ∑ r, (a r : ℂ) * (v r x : ℂ) := by
    funext x; push_cast; rfl
  have e2 : ∀ i, (fun x ↦ ((∑ r, a r * gv r i x : ℝ) : ℂ))
      = fun x ↦ ∑ r, (a r : ℂ) * (gv r i x : ℂ) := by
    intro i; funext x; push_cast; rfl
  rw [e1]
  refine ⟨memLp_finsetSum _ fun r _ ↦ (h r).1.const_mul _, fun i ↦ ?_⟩
  simp only
  rw [e2 i]
  exact ⟨memLp_finsetSum _ fun r _ ↦ ((h r).2 i).1.const_mul _,
    isWeakPartialDeriv_fsum _ (fun r ↦ (h r).1) (fun r ↦ ((h r).2 i).1) fun r ↦ ((h r).2 i).2⟩

/-- Two families of gradients with the same pointwise `∑ |·|²` in each direction have the same
total kinetic energy. -/
theorem kinetic_sum_eq {J K : Type*} [Fintype J] [Fintype K] {A : J → Fin 3 → E3 → ℂ}
    {B : K → Fin 3 → E3 → ℂ} (hA : ∀ j i, AEStronglyMeasurable (A j i))
    (hB : ∀ k i, AEStronglyMeasurable (B k i))
    (h : ∀ i x, ∑ j, ‖A j i x‖ ^ 2 = ∑ k, ‖B k i x‖ ^ 2) :
    ∑ j, kinetic (A j) = ∑ k, kinetic (B k) := by
  unfold kinetic
  rw [Finset.sum_comm, Finset.sum_comm (f := fun k i ↦ ∫⁻ x, ENNReal.ofReal (‖B k i x‖ ^ 2))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← lintegral_finsetSum' _ fun j _ ↦
      ((hA j i).norm.aemeasurable.pow_const 2).ennreal_ofReal,
    ← lintegral_finsetSum' _ fun k _ ↦ ((hB k i).norm.aemeasurable.pow_const 2).ennreal_ofReal]
  refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity,
    ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity, h i x]

theorem norm_ofReal_sq (t : ℝ) : ‖(t : ℂ)‖ ^ 2 = t ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- `∫ |u|² = Re ⟨u, u⟩`. -/
theorem integral_norm_sq_eq {u : E3 → ℂ} : ∫ x, ‖u x‖ ^ 2 = (l2Inner u u).re := by
  unfold l2Inner
  have : ∀ x, starRingEnd ℂ (u x) * u x = ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.conj_mul']
    push_cast
    rfl
  simp_rw [this]
  rw [integral_complex_ofReal, Complex.ofReal_re]

/-- The kinetic energy inequality with the semiclassical constant for real-valued orthonormal
families with real-valued weak gradients. -/
def KineticInequalityReal (N : ℕ) : Prop :=
  ∀ (u : Fin N → E3 → ℂ) (G : Fin N → Fin 3 → E3 → ℂ),
    (∀ j x, (u j x).im = 0) → (∀ j i x, (G j i x).im = 0) →
    (∀ j : Fin N, IsH1WithGradient (u j) (G j)) → IsOrthonormalFamily u →
      ENNReal.ofReal Kcl3 * ∫⁻ x, ENNReal.ofReal (density u x ^ ((5 : ℝ) / 3))
        ≤ ∑ j : Fin N, kinetic (G j)

/-- **Reality reduction.** For every `N`, the kinetic energy inequality for real orthonormal
families implies it for complex orthonormal families. -/
theorem kineticInequality_of_real (N : ℕ) (hR : KineticInequalityReal N) :
    KineticInequality N := by
  classical
  intro u G hH hO
  -- the real family of real and imaginary parts, indexed by `Fin N ⊕ Fin N`
  set v : Fin N ⊕ Fin N → E3 → ℝ :=
    Sum.elim (fun j x ↦ (u j x).re) (fun j x ↦ (u j x).im) with hvdef
  set gv : Fin N ⊕ Fin N → Fin 3 → E3 → ℝ :=
    Sum.elim (fun j i x ↦ (G j i x).re) (fun j i x ↦ (G j i x).im) with hgvdef
  have hv : ∀ r, MemLp (v r) 2 := by
    rintro (j | j)
    · exact (hH j).1.re
    · exact (hH j).1.im
  have hvH : ∀ r, IsH1WithGradient (fun x ↦ (v r x : ℂ)) (fun i x ↦ (gv r i x : ℂ)) := by
    rintro (j | j)
    · exact isH1_re (hH j)
    · exact isH1_im (hH j)
  -- spectral data of the Gram matrix
  set o := (gramL2_isHermitian v).eigenvectorBasis with ho
  set d := (gramL2_isHermitian v).eigenvalues with hd
  set f := eigComb v with hfdef
  have hf : ∀ k x, f k x = ∑ r, o k r * v r x := fun k x ↦ rfl
  have hfL : ∀ k, MemLp (f k) 2 := fun k ↦ memLp_finsetSum _ fun r _ ↦ (hv r).const_mul _
  have hdens : ∀ x, density u x = ∑ k, f k x ^ 2 := by
    intro x
    rw [show (∑ k, f k x ^ 2) = ∑ k, (∑ r, o k r * v r x) ^ 2 from rfl,
      sum_sq_eig v fun r ↦ v r x]
    simp [density, Fintype.sum_sum_type, hvdef, norm_sq_eq_re_im, Finset.sum_add_distrib]
  set fg : Fin N ⊕ Fin N → Fin 3 → E3 → ℂ := fun k i x ↦ ((∑ r, o k r * gv r i x : ℝ) : ℂ)
    with hfgdef
  have hfgH : ∀ k, IsH1WithGradient (fun x ↦ ((∑ r, o k r * v r x : ℝ) : ℂ)) (fg k) :=
    fun k ↦ isH1_realComb (fun r ↦ o k r) hvH
  have hkin : ∑ j, kinetic (G j) = ∑ k, kinetic (fg k) := by
    refine kinetic_sum_eq (fun j i ↦ ((hH j).2 i).1.aestronglyMeasurable)
      (fun k i ↦ ((hfgH k).2 i).1.aestronglyMeasurable) fun i x ↦ ?_
    simp only [hfgdef, norm_ofReal_sq]
    rw [sum_sq_eig v fun r ↦ gv r i x]
    simp [Fintype.sum_sum_type, hgvdef, norm_sq_eq_re_im, Finset.sum_add_distrib]
  -- `d_k = ∫ f_k²`, `d_k ≥ 0`, `∑ d_k = N`
  have hdint : ∀ k, ∫ x, f k x * f k x = d k := by
    intro k
    simpa using integral_eigComb_mul hv k k
  have hd0 : ∀ k, 0 ≤ d k := fun k ↦ (hdint k) ▸ integral_nonneg fun x ↦ mul_self_nonneg _
  have hdsum : ∑ k, d k = N := by
    calc ∑ k, d k = ∑ k, ∫ x, f k x * f k x := by simp [hdint]
      _ = ∫ x, ∑ k, f k x * f k x :=
        (integral_finsetSum _ fun k _ ↦ (hfL k).integrable_mul (q := 2) (hfL k)).symm
      _ = ∫ x, ∑ j, ‖u j x‖ ^ 2 := by
        congr 1
        funext x
        rw [show (∑ j, ‖u j x‖ ^ 2) = density u x from rfl, hdens]
        simp [sq]
      _ = ∑ j, ∫ x, ‖u j x‖ ^ 2 := integral_finsetSum _ fun j _ ↦
        (memLp_two_iff_integrable_sq_norm (hH j).1.1).1 (hH j).1
      _ = ∑ _j : Fin N, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_norm_sq_eq, hO j j]
        simp
      _ = N := by simp
  -- Bessel: `d_k ≤ 1`
  have hd1 : ∀ k, d k ≤ 1 := by
    intro k
    rcases (hd0 k).lt_or_eq with hpos | hz
    swap
    · rw [← hz]; exact zero_le_one
    set s := √(d k) with hsdef
    have hs : 0 < s := Real.sqrt_pos.2 hpos
    have hss : s * s = d k := Real.mul_self_sqrt (hd0 k)
    set e : E3 → ℂ := fun x ↦ ((f k x / s : ℝ) : ℂ) with hedef
    have he : MemLp e 2 := by
      have h2 : MemLp (fun x ↦ ((f k x * s⁻¹ : ℝ) : ℂ)) 2 := ((hfL k).mul_const s⁻¹).ofReal
      have he' : e = fun x ↦ ((f k x * s⁻¹ : ℝ) : ℂ) := by
        funext x
        simp [hedef, div_eq_mul_inv]
      rw [he']
      exact h2
    have hee : (l2Inner e e).re = 1 := by
      rw [← integral_norm_sq_eq]
      simp only [hedef, norm_ofReal_sq]
      calc ∫ x, (f k x / s) ^ 2 = (∫ x, f k x * f k x) / (s * s) := by
            rw [← integral_div]
            congr 1
            funext x
            ring
        _ = 1 := by rw [hdint, hss, div_self hpos.ne']
    have hinner : ∀ j, ‖l2Inner (u j) e‖ ^ 2 = ((∫ x, v (Sum.inl j) x * f k x) ^ 2
        + (∫ x, v (Sum.inr j) x * f k x) ^ 2) / (s * s) := by
      intro j
      have hint : Integrable fun x ↦ starRingEnd ℂ (u j x) * e x := integrable_l2Inner (hH j).1 he
      have h1 := Complex.reCLM.integral_comp_comm hint
      have h2 := Complex.imCLM.integral_comp_comm hint
      simp only [Complex.reCLM_apply, Complex.imCLM_apply, hedef, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, zero_add, neg_mul] at h1 h2
      rw [norm_sq_eq_re_im]
      unfold l2Inner
      rw [← h1, ← h2, integral_neg]
      simp only [hvdef, Sum.elim_inl, Sum.elim_inr]
      rw [show (∫ x, (u j x).re * (f k x / s)) = (∫ x, (u j x).re * f k x) / s by
          rw [← integral_div]; congr 1; funext x; ring,
        show (∫ x, (u j x).im * (f k x / s)) = (∫ x, (u j x).im * f k x) / s by
          rw [← integral_div]; congr 1; funext x; ring]
      field_simp
    have hB := bessel_l2 (fun j ↦ (hH j).1) hO he
    rw [hee] at hB
    calc d k = d k * ∑ r, o k r * o k r := by
          rw [show (∑ r, o k r * o k r) = 1 by simpa using eig_orthonormal v k k, mul_one]
      _ = ∑ j, ‖l2Inner (u j) e‖ ^ 2 := by
        have hI : ∀ r, ∫ x, v r x * f k x = d k * o k r := fun r ↦ integral_mul_eigComb hv r k
        simp only [hinner, hI, hss]
        rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp
      _ ≤ 1 := hB
  -- `f_k = 0` almost everywhere when `d_k = 0`
  have hff : ∀ k l, ∫ x, f k x * f l x = if k = l then d k else 0 :=
    fun k l ↦ integral_eigComb_mul hv k l
  have hfz : ∀ k, ¬ 0 < d k → ∀ᵐ x, f k x = 0 := by
    intro k hk
    have h0 : d k = 0 := le_antisymm (not_lt.1 hk) (hd0 k)
    have hI : ∫ x, f k x * f k x = 0 := by rw [hdint, h0]
    have h := (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg (f k x))
      ((hfL k).integrable_mul (q := 2) (hfL k))).1 hI
    filter_upwards [h] with x hx
    simpa using hx
  -- the normalised eigenfunctions of positive weight
  let ι := {k : Fin N ⊕ Fin N // 0 < d k}
  set a : ι → Fin N ⊕ Fin N → ℝ := fun k r ↦ o k.1 r / √(d k.1) with hadef
  set E : ι → E3 → ℝ := fun k x ↦ ∑ r, a k r * v r x with hEdef
  set eg : ι → Fin 3 → E3 → ℂ := fun k i x ↦ ((∑ r, a k r * gv r i x : ℝ) : ℂ) with hegdef
  have hEH : ∀ k, IsH1WithGradient (fun x ↦ (E k x : ℂ)) (eg k) :=
    fun k ↦ isH1_realComb (a k) hvH
  have hEf : ∀ k x, E k x = f k.1 x / √(d k.1) := by
    intro k x
    simp only [hEdef, hadef, hf, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hdE : ∀ k x, d k.1 * E k x ^ 2 = f k.1 x ^ 2 := by
    intro k x
    have := k.2.ne'
    rw [hEf, div_pow, Real.sq_sqrt (hd0 _)]
    field_simp
  have hEO : ∀ k l : ι, l2Inner (fun x ↦ (E k x : ℂ)) (fun x ↦ (E l x : ℂ))
      = if k = l then 1 else 0 := by
    intro k l
    unfold l2Inner
    have hpt : ∀ x, starRingEnd ℂ (E k x : ℂ) * (E l x : ℂ)
        = ((f k.1 x * f l.1 x / (√(d k.1) * √(d l.1)) : ℝ) : ℂ) := by
      intro x
      rw [Complex.conj_ofReal, hEf, hEf]
      push_cast
      ring
    simp_rw [hpt]
    rw [integral_complex_ofReal, integral_div, hff]
    by_cases hkl : k = l
    · subst hkl
      have := k.2.ne'
      simp [Real.mul_self_sqrt (hd0 _), this]
    · have : k.1 ≠ l.1 := fun h ↦ hkl (Subtype.ext h)
      simp [this, hkl]
  have hkE : ∀ k : ι, ENNReal.ofReal (d k.1) * kinetic (eg k) = kinetic (fg k.1) := by
    intro k
    unfold kinetic
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_mul (hd0 _)]
    congr 1
    simp only [hegdef, hfgdef, norm_ofReal_sq]
    have h : ∑ r, a k r * gv r i x = (∑ r, o k.1 r * gv r i x) / √(d k.1) := by
      simp only [hadef, Finset.sum_div]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have := k.2.ne'
    rw [h, div_pow, Real.sq_sqrt (hd0 _)]
    field_simp
  -- the two functions on the hypersimplex of weights
  set Φ : (ι → ℝ) → ENNReal := fun ν ↦ ENNReal.ofReal Kcl3 *
    ∫⁻ x, ENNReal.ofReal ((∑ k, ν k * E k x ^ 2) ^ ((5 : ℝ) / 3)) with hΦdef
  set Ψ : (ι → ℝ) → ENNReal := fun ν ↦ ∑ k, ENNReal.ofReal (ν k) * kinetic (eg k) with hΨdef
  have hEm : ∀ k, AEMeasurable (E k) := fun k ↦
    (memLp_finsetSum _ fun r _ ↦ (hv r).const_mul (a k r)).aestronglyMeasurable.aemeasurable
  have hconv : ∀ x y : ι → ℝ, (∀ k, 0 ≤ x k ∧ x k ≤ 1) → (∀ k, 0 ≤ y k ∧ y k ≤ 1) →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        Φ (θ • x + (1 - θ) • y) ≤ ENNReal.ofReal θ * Φ x + ENNReal.ofReal (1 - θ) * Φ y := by
    intro x y hx hy θ h0 h1
    have h1' : 0 ≤ 1 - θ := sub_nonneg.2 h1
    have hA : ∀ z, 0 ≤ ∑ k, x k * E k z ^ 2 :=
      fun z ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hx k).1 (sq_nonneg _)
    have hB : ∀ z, 0 ≤ ∑ k, y k * E k z ^ 2 :=
      fun z ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hy k).1 (sq_nonneg _)
    have hAm : AEMeasurable fun z ↦
        ENNReal.ofReal θ * ENNReal.ofReal ((∑ k, x k * E k z ^ 2) ^ ((5 : ℝ) / 3)) :=
      (((Finset.aemeasurable_fun_sum _ fun k _ ↦
        ((hEm k).pow_const 2).const_mul (x k)).pow_const _).ennreal_ofReal).const_mul _
    have hpt : ∀ z, ENNReal.ofReal ((∑ k, (θ • x + (1 - θ) • y) k * E k z ^ 2) ^ ((5 : ℝ) / 3))
        ≤ ENNReal.ofReal θ * ENNReal.ofReal ((∑ k, x k * E k z ^ 2) ^ ((5 : ℝ) / 3))
          + ENNReal.ofReal (1 - θ) * ENNReal.ofReal ((∑ k, y k * E k z ^ 2) ^ ((5 : ℝ) / 3)) := by
      intro z
      have hs : ∑ k, (θ • x + (1 - θ) • y) k * E k z ^ 2
          = θ * ∑ k, x k * E k z ^ 2 + (1 - θ) * ∑ k, y k * E k z ^ 2 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hc := (convexOn_rpow (p := (5 : ℝ) / 3) (by norm_num)).2 (Set.mem_Ici.2 (hA z))
        (Set.mem_Ici.2 (hB z)) h0 h1' (by ring)
      simp only [smul_eq_mul] at hc
      rw [hs, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h1',
        ← ENNReal.ofReal_add (mul_nonneg h0 (Real.rpow_nonneg (hA z) _))
          (mul_nonneg h1' (Real.rpow_nonneg (hB z) _))]
      exact ENNReal.ofReal_le_ofReal hc
    calc Φ (θ • x + (1 - θ) • y)
        ≤ ENNReal.ofReal Kcl3 * ∫⁻ z,
          (ENNReal.ofReal θ * ENNReal.ofReal ((∑ k, x k * E k z ^ 2) ^ ((5 : ℝ) / 3))
          + ENNReal.ofReal (1 - θ) * ENNReal.ofReal ((∑ k, y k * E k z ^ 2) ^ ((5 : ℝ) / 3))) := by
          simp only [hΦdef]
          gcongr with z
          exact hpt z
      _ = ENNReal.ofReal θ * Φ x + ENNReal.ofReal (1 - θ) * Φ y := by
          rw [lintegral_add_left' hAm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          simp only [hΦdef]
          ring
  have hconc : ∀ x y : ι → ℝ, (∀ k, 0 ≤ x k ∧ x k ≤ 1) → (∀ k, 0 ≤ y k ∧ y k ≤ 1) →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        ENNReal.ofReal θ * Ψ x + ENNReal.ofReal (1 - θ) * Ψ y ≤ Ψ (θ • x + (1 - θ) • y) := by
    intro x y hx hy θ h0 h1
    have h1' : 0 ≤ 1 - θ := sub_nonneg.2 h1
    refine le_of_eq ?_
    simp only [hΨdef, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.ofReal_add (mul_nonneg h0 (hx k).1) (mul_nonneg h1' (hy k).1),
      ENNReal.ofReal_mul h0, ENNReal.ofReal_mul h1']
    ring
  -- the vertices: real orthonormal subfamilies of size `N`
  have hvert : ∀ S : Finset ι, S.card = N → Φ (vertexOf S) ≤ Ψ (vertexOf S) := by
    intro S hS
    have hc : Fintype.card S = N := by rw [Fintype.card_coe, hS]
    set σ : Fin N ≃ S := (Fintype.equivFinOfCardEq hc).symm with hσ
    have hO' : IsOrthonormalFamily fun m x ↦ (E (σ m).1 x : ℂ) := by
      intro m m'
      rw [hEO]
      by_cases h : m = m'
      · subst h
        simp
      · rw [if_neg h, if_neg fun h' ↦ h (σ.injective (Subtype.ext h'))]
    have key := hR (fun m x ↦ (E (σ m).1 x : ℂ)) (fun m ↦ eg (σ m).1)
      (fun m x ↦ Complex.ofReal_im _) (fun m i x ↦ Complex.ofReal_im _) (fun m ↦ hEH _) hO'
    have hsum : ∀ g : ι → ℝ, ∑ k, vertexOf S k * g k = ∑ m, g (σ m).1 := by
      intro g
      rw [Equiv.sum_comp σ (fun s ↦ g s.1), Finset.sum_coe_sort S g]
      simp [vertexOf]
    have hsumE : ∀ g : ι → ENNReal,
        ∑ k, ENNReal.ofReal (vertexOf S k) * g k = ∑ m, g (σ m).1 := by
      intro g
      rw [Equiv.sum_comp σ (fun s ↦ g s.1), Finset.sum_coe_sort S g]
      have h : ∀ k, ENNReal.ofReal (vertexOf S k) = if k ∈ S then 1 else 0 := by
        intro k
        unfold vertexOf
        split_ifs <;> simp
      simp [h]
    simp only [hΦdef, hΨdef]
    rw [hsumE]
    refine le_trans (le_of_eq ?_) key
    congr 2
    funext x
    rw [hsum]
    simp [density]
  -- the weights `d_k` of positive part lie on the hypersimplex
  have hνb : ∀ k : ι, 0 ≤ d k.1 ∧ d k.1 ≤ 1 := fun k ↦ ⟨hd0 _, hd1 _⟩
  have hsubF : ∀ g : Fin N ⊕ Fin N → ℝ,
      ∑ k : ι, g k.1 = ∑ k ∈ Finset.univ.filter (fun k ↦ 0 < d k), g k :=
    fun g ↦ (Finset.sum_subtype _ (by simp) g).symm
  have hνs : ∑ k : ι, d k.1 = N := by
    rw [hsubF d, ← hdsum]
    exact Finset.sum_filter_of_ne fun k _ hk ↦ lt_of_le_of_ne (hd0 k) (Ne.symm hk)
  have hmain := le_on_hypersimplex N Φ Ψ hconv hconc hvert (fun k ↦ d k.1) hνb hνs
  calc ENNReal.ofReal Kcl3 * ∫⁻ x, ENNReal.ofReal (density u x ^ ((5 : ℝ) / 3))
      = Φ (fun k ↦ d k.1) := by
        simp only [hΦdef]
        congr 1
        refine lintegral_congr_ae ?_
        have hall : ∀ᵐ x, ∀ k, ¬ 0 < d k → f k x = 0 :=
          ae_all_iff.2 fun k ↦ by
            by_cases hk : 0 < d k
            · exact Filter.Eventually.of_forall fun x h ↦ absurd hk h
            · exact (hfz k hk).mono fun x hx _ ↦ hx
        filter_upwards [hall] with x hx
        rw [hdens]
        have h1 : ∑ k, f k x ^ 2 = ∑ k ∈ Finset.univ.filter (fun k ↦ 0 < d k), f k x ^ 2 := by
          refine (Finset.sum_filter_of_ne fun k _ hk ↦ ?_).symm
          by_contra h
          exact hk (by rw [hx k h]; ring)
        rw [h1, ← hsubF (fun k ↦ f k x ^ 2)]
        simp only [hdE]
    _ ≤ Ψ (fun k ↦ d k.1) := hmain
    _ = ∑ k : ι, kinetic (fg k.1) := by
        simp only [hΨdef]
        exact Finset.sum_congr rfl fun k _ ↦ hkE k
    _ = ∑ k ∈ Finset.univ.filter (fun k ↦ 0 < d k), kinetic (fg k) :=
        (Finset.sum_subtype (Finset.univ.filter fun k ↦ 0 < d k) (fun k ↦ by simp)
          (fun k ↦ kinetic (fg k))).symm
    _ ≤ ∑ k, kinetic (fg k) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ∑ j, kinetic (G j) := hkin.symm

/-- For every `N`, the kinetic energy inequality is equivalent to its real form. -/
theorem kineticInequality_iff_real (N : ℕ) : KineticInequality N ↔ KineticInequalityReal N :=
  ⟨fun h u G _ _ hH hO ↦ h u G hH hO, kineticInequality_of_real N⟩


end LiebThirringSum

end CopyRealReduction

section CopyKatoReal

/-!
# Kato's identity for `|Re u|` and the case `N = 1` on nonnegative functions

Kato's identity is the opening step of the case `N = 1`, which every proof of the kinetic energy
inequality for all `N` contains.

* `isWeakPartialDeriv_add`: weak partial derivatives add (`L²` functions, `C_c^∞` tests).
* `isH1_absRe`: for `u ∈ H¹(ℝ³)` with weak gradient `G`, `|Re u| = u⁺ + u⁻ ∈ H¹(ℝ³)` with
  weak gradient `(1_{Re u > 0} - 1_{Re u < 0}) · Re G`.
* `kinetic_absRe`: for a real gradient, `∫ |∇ |Re u||² = ∫ |∇u|²`.
* `kineticInequality_one_iff_nonneg`: the case `N = 1` is equivalent to its restriction to
  nonnegative real functions with real gradients.
-/

open MeasureTheory Filter

namespace LiebThirringSum

/-- Weak partial derivatives add: for `u, v, g, h ∈ L²(ℝ³)`, `∂_i u = g` and `∂_i v = h`
weakly give `∂_i (u + v) = g + h` weakly. -/
theorem isWeakPartialDeriv_add {u v g h : E3 → ℂ} {i : Fin 3} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (h1 : IsWeakPartialDeriv u g i) (h2 : IsWeakPartialDeriv v h i) :
    IsWeakPartialDeriv (fun x => u x + v x) (fun x => g x + h x) i := by
  intro ψ hψd hψc
  have hχc : Continuous fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
    (hψd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hχs : HasCompactSupport fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
    (hψc.fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (EuclideanSpace.single i 1))
      (by simp)
  have hχL : MemLp (fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1)) 2 volume :=
    hχc.memLp_of_hasCompactSupport hχs
  have hψL : MemLp ψ 2 volume := hψd.continuous.memLp_of_hasCompactSupport hψc
  have hint : ∀ {a b : E3 → ℂ}, MemLp a 2 volume → MemLp b 2 volume →
      Integrable (fun x => a x * b x) volume := fun ha hb =>
    (integrable_norm_mul_norm ha hb).mono' (ha.aestronglyMeasurable.mul hb.aestronglyMeasurable)
      (Eventually.of_forall fun x => (norm_mul _ _).le)
  simp only [add_mul]
  rw [integral_add (hint hu hχL) (hint hv hχL), integral_add (hint hg hψL) (hint hh hψL),
    h1 ψ hψd hψc, h2 ψ hψd hψc, neg_add]

/-- **Kato.** For `u ∈ H¹(ℝ³)` with weak gradient `G`, `|Re u| ∈ H¹(ℝ³)` with weak gradient
`(1_{Re u > 0} - 1_{Re u < 0}) · Re G`. -/
theorem isH1_absRe {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (hu : IsH1WithGradient u G) :
    IsH1WithGradient (fun x => ((|(u x).re| : ℝ) : ℂ))
      (fun i x => ((((if 0 < (u x).re then 1 else 0) - (if (u x).re < 0 then 1 else 0)) *
        (G i x).re : ℝ) : ℂ)) := by
  have hp := isH1_posPart hu
  have hn := isH1_negPart hu
  have key : IsH1WithGradient
      (fun x => ((max (u x).re 0 : ℝ) : ℂ) + ((max (-(u x).re) 0 : ℝ) : ℂ))
      (fun i x => ((((if 0 < (u x).re then 1 else 0) * (G i x).re : ℝ) : ℂ)) +
        (((-((if (u x).re < 0 then 1 else 0) * (G i x).re)) : ℝ) : ℂ)) :=
    ⟨hp.1.add hn.1, fun i => ⟨(hp.2 i).1.add (hn.2 i).1,
      isWeakPartialDeriv_add hp.1 hn.1 (hp.2 i).1 (hn.2 i).1 (hp.2 i).2 (hn.2 i).2⟩⟩
  have hfun : (fun x => ((|(u x).re| : ℝ) : ℂ)) =
      fun x => ((max (u x).re 0 : ℝ) : ℂ) + ((max (-(u x).re) 0 : ℝ) : ℂ) := by
    funext x
    rw [← Complex.ofReal_add]
    congr 1
    rcases le_total 0 (u x).re with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.2 h), add_zero]
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_add]
  have hgrad : (fun i x => ((((if 0 < (u x).re then 1 else 0) -
        (if (u x).re < 0 then 1 else 0)) * (G i x).re : ℝ) : ℂ)) =
      fun i x => ((((if 0 < (u x).re then 1 else 0) * (G i x).re : ℝ) : ℂ)) +
        (((-((if (u x).re < 0 then 1 else 0) * (G i x).re)) : ℝ) : ℂ) := by
    funext i x
    rw [← Complex.ofReal_add]
    congr 1
    ring
  rw [hfun, hgrad]
  exact key

/-- **Kato, kinetic energy.** For `u ∈ H¹(ℝ³)` with a real weak gradient `G`, the gradient
of `|Re u|` from `isH1_absRe` has the kinetic energy of `G`. -/
theorem kinetic_absRe {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (hu : IsH1WithGradient u G)
    (hG : ∀ i x, (G i x).im = 0) :
    kinetic (fun i x => ((((if 0 < (u x).re then 1 else 0) - (if (u x).re < 0 then 1 else 0)) *
        (G i x).re : ℝ) : ℂ)) = kinetic G := by
  rw [kinetic_eq_posPart_add_negPart hu hG]
  unfold kinetic
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal
      (‖(((if 0 < (u x).re then 1 else 0) * (G i x).re : ℝ) : ℂ)‖ ^ 2)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((((isH1_posPart hu).2 i).1.aestronglyMeasurable.norm.aemeasurable.pow_const 2))
  rw [← lintegral_add_left' hmeas]
  refine lintegral_congr fun x => ?_
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  congr 1
  rcases lt_trichotomy (u x).re 0 with ha | ha | ha
  · rw [if_neg (not_lt.2 ha.le), if_pos ha]
    ring
  · rw [ha, if_neg (lt_irrefl 0)]
    ring
  · rw [if_pos ha, if_neg (not_lt.2 ha.le)]
    ring

/-- The case `N = 1` on nonnegative real functions with real gradients:
`K₃^cl ∫ u^{10/3} ≤ ∫ |∇u|²` for `u ≥ 0` real, `∫ u² = 1`. -/
def KineticInequalityOneNonneg : Prop :=
  ∀ (u : E3 → ℂ) (G : Fin 3 → E3 → ℂ), (∀ x, (u x).im = 0 ∧ 0 ≤ (u x).re) →
    (∀ i x, (G i x).im = 0) → IsH1WithGradient u G → l2Inner u u = 1 →
      ENNReal.ofReal Kcl3 * ∫⁻ x, ENNReal.ofReal ((‖u x‖ ^ 2) ^ ((5 : ℝ) / 3)) ≤ kinetic G

/-- `conj z * z = Re z * Re z` for a real complex number `z`. -/
theorem conj_mul_self_of_im_eq_zero {z : ℂ} (hz : z.im = 0) :
    starRingEnd ℂ z * z = ((z.re * z.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [hz]

/-- **The case `N = 1` on nonnegative functions.** The kinetic energy inequality for one normalised
function is equivalent to its restriction to nonnegative real functions with real gradients
(real reduction, then `|Re u|` by Kato's identity). -/
theorem kineticInequality_one_iff_nonneg : KineticInequality 1 ↔ KineticInequalityOneNonneg := by
  constructor
  · intro hK u G _ _ hH hn
    have hO : IsOrthonormalFamily (fun _ : Fin 1 => u) := fun j k => by
      rw [Subsingleton.elim j k, if_pos rfl]
      exact hn
    have h := hK (fun _ => u) (fun _ => G) (fun _ => hH) hO
    have hd : ∀ x, density (fun _ : Fin 1 => u) x = ‖u x‖ ^ 2 := fun x => by
      simp only [density, Fin.sum_univ_one]
    calc ENNReal.ofReal Kcl3 * ∫⁻ x, ENNReal.ofReal ((‖u x‖ ^ 2) ^ ((5 : ℝ) / 3))
        = ENNReal.ofReal Kcl3 *
            ∫⁻ x, ENNReal.ofReal (density (fun _ : Fin 1 => u) x ^ ((5 : ℝ) / 3)) := by
          congr 1
          refine lintegral_congr fun x => ?_
          rw [hd x]
      _ ≤ ∑ _j : Fin 1, kinetic G := h
      _ = kinetic G := Fin.sum_univ_one _
  · intro h
    rw [kineticInequality_iff_real]
    intro u G hre hGre hH hO
    have hn : l2Inner (fun x => ((|(u 0 x).re| : ℝ) : ℂ))
        (fun x => ((|(u 0 x).re| : ℝ) : ℂ)) = 1 := by
      have h1 := hO 0 0
      rw [if_pos rfl] at h1
      rw [← h1]
      unfold l2Inner
      congr 1
      funext x
      rw [conj_mul_self_of_im_eq_zero (by simp), conj_mul_self_of_im_eq_zero (hre 0 x),
        Complex.ofReal_re, abs_mul_abs_self]
    have key := h (fun x => ((|(u 0 x).re| : ℝ) : ℂ)) _
      (fun x => ⟨by simp, by simp⟩) (fun i x => by simp) (isH1_absRe (hH 0)) hn
    have hd : ∀ x, density u x = ‖(((|(u 0 x).re| : ℝ)) : ℂ)‖ ^ 2 := fun x => by
      simp only [density, Fin.sum_univ_one]
      rw [Complex.sq_norm, Complex.normSq_apply, hre 0 x, Complex.norm_real, Real.norm_eq_abs,
        abs_abs, sq_abs]
      ring
    calc ENNReal.ofReal Kcl3 * ∫⁻ x, ENNReal.ofReal (density u x ^ ((5 : ℝ) / 3))
        = ENNReal.ofReal Kcl3 *
            ∫⁻ x, ENNReal.ofReal ((‖(((|(u 0 x).re| : ℝ)) : ℂ)‖ ^ 2) ^ ((5 : ℝ) / 3)) := by
          congr 1
          refine lintegral_congr fun x => ?_
          rw [hd x]
      _ ≤ _ := key
      _ = kinetic (G 0) := kinetic_absRe (hH 0) (hGre 0)
      _ = ∑ j : Fin 1, kinetic (G j) := (Fin.sum_univ_one fun j => kinetic (G j)).symm

end LiebThirringSum

end CopyKatoReal

section KatoFeed

namespace LiebThirringSum

/-- The case `N = 0`: the empty family has density `0`. -/
theorem kineticInequality_zero : KineticInequality 0 := by
  intro u G _ _
  simp [density, Real.zero_rpow (show (5 : ℝ) / 3 ≠ 0 by norm_num)]

/-- Kato feeds the bridge: the case `N = 1` for nonnegative real functions with real gradients
and the kinetic energy inequality for every `N ≥ 2` give the spectral form `Statement`. -/
theorem statement_of_kineticInequalityOneNonneg (h1 : KineticInequalityOneNonneg)
    (h : ∀ N, 2 ≤ N → KineticInequality N) : Statement := by
  refine statement_of_kinetic fun N ↦ ?_
  rcases N with _ | _ | n
  · exact kineticInequality_zero
  · exact kineticInequality_one_iff_nonneg.2 h1
  · exact h (n + 2) (by omega)

end LiebThirringSum

end KatoFeed

import LiebThirringPair.MollifierDeriv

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

namespace LiebThirringPair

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

end LiebThirringPair

import LiebThirringSum.KatoChain

set_option autoImplicit false

/-!
# Eigenfunctions behind `negEigenvalueSum`, and the translation law of `H¹(ℝ³)`

`exists_weakEigenfunction_of_negEigenvalueSum_ne_zero`: a nonzero value of `negEigenvalueSum V`
gives a negative `E` and a nonzero `f ∈ L²(ℝ³)` that is a weak eigenfunction of `-Δ - V` with
eigenvalue `E`. A lower bound for `negEigenvalueSum` is therefore an existence theorem for
eigenfunctions; a bound for the variational value `sup Σ_j (∫ V |u_j|² - ∫ |∇u_j|²)` over
orthonormal families does not give it.

The translation law `lintegral_translate_sub_le`: for `u ∈ H¹(ℝ³)` with weak gradient `G` and
`t ∈ ℝ³`, `∫ |u(x - t) - u(x)|² dx ≤ |t|² ∫ |G|²`. It is proved for the mollifications `ρₙ ⋆ u`
by the segment formula `w(x - t) - w(x) = -∫₀¹ Dw(x - s t) t ds` and Cauchy–Schwarz in the three
coordinates, then passed to the `L²` limit. The mollification rate `lintegral_mollify_sub_le`: for
a normed bump `ρ` of outer radius `r`, `∫ |ρ ⋆ u - u|² ≤ r² ∫ |G|²`; the rate depends on `u` only
through its kinetic energy, so it is uniform on bounded sets of `H¹(ℝ³)`.
-/

open MeasureTheory Filter Set Function ContinuousLinearMap
open scoped Topology ENNReal Convolution ContDiff

namespace LiebThirringSum

/-- A nonzero `negEigenvalueSum V` gives a nonzero weak eigenfunction with a negative
eigenvalue. -/
theorem exists_weakEigenfunction_of_negEigenvalueSum_ne_zero (V : E3 → ℝ)
    (h : negEigenvalueSum V ≠ 0) :
    ∃ E : ℝ, E < 0 ∧ ∃ f : Lp ℂ 2 (volume : Measure E3), f ≠ 0 ∧ IsWeakEigenfunction V E f := by
  obtain ⟨E, hE⟩ : ∃ E : Set.Iio (0 : ℝ),
      ENNReal.ofReal |(E : ℝ)| * eigenMultiplicity V E ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (ENNReal.tsum_eq_zero.2 hc)
  have hm : eigenMultiplicity V E ≠ 0 := right_ne_zero_of_mul hE
  have hne : eigenspace V E ≠ ⊥ := by
    intro hb
    apply hm
    have h0 : Module.rank ℂ (eigenspace V E) = 0 := by
      rw [hb]
      simp
    simp [eigenMultiplicity, h0]
  rw [eigenspace, Ne, Submodule.span_eq_bot] at hne
  push Not at hne
  obtain ⟨f, hfS, hf0⟩ := hne
  exact ⟨E, E.2, f, hf0, hfS⟩

/-- Cauchy–Schwarz against a measure of total mass one: `(∫ b)² ≤ ∫ b²`. -/
theorem lintegral_sq_le_of_measure_univ {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ : μ univ = 1) {b : α → ℝ≥0∞} (hb : AEMeasurable b μ) :
    (∫⁻ x, b x ∂μ) ^ 2 ≤ ∫⁻ x, b x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_norm_pow_le (aemeasurable_const (b := (1 : ℝ≥0∞)))
    (hb.pow_const 2) (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have e : ∀ x, (b x ^ 2) ^ (1 / 2 : ℝ) = b x := by
    intro x
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h1 : ∫⁻ x, b x ∂μ ≤ (∫⁻ x, b x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    simp only [lintegral_const, hμ, one_mul, ENNReal.one_rpow, e] at h
    exact h
  calc (∫⁻ x, b x ∂μ) ^ 2 ≤ ((∫⁻ x, b x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = ∫⁻ x, b x ^ 2 ∂μ := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num

/-- Cauchy–Schwarz in the three coordinates: `|L t|² ≤ |t|² Σᵢ |L eᵢ|²`. -/
theorem norm_apply_sq_le (L : E3 →L[ℝ] ℂ) (t : E3) :
    ‖L t‖ ^ 2 ≤ ‖t‖ ^ 2 * ∑ i : Fin 3, ‖L (EuclideanSpace.single i 1)‖ ^ 2 := by
  have ht := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr t
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at ht
  have hLt : L t = ∑ i : Fin 3, t i • L (EuclideanSpace.single i 1) := by
    conv_lhs => rw [← ht]
    simp only [map_sum, map_smul]
  have h1 : ‖L t‖ ≤ ∑ i : Fin 3, |t i| * ‖L (EuclideanSpace.single i 1)‖ := by
    rw [hLt]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
  have h2 : (∑ i : Fin 3, |t i| * ‖L (EuclideanSpace.single i 1)‖) ^ 2 ≤
      (∑ i : Fin 3, |t i| ^ 2) * ∑ i : Fin 3, ‖L (EuclideanSpace.single i 1)‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ i : Fin 3, |t i| ^ 2 = ‖t‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [sq_abs]
  calc ‖L t‖ ^ 2 ≤ (∑ i : Fin 3, |t i| * ‖L (EuclideanSpace.single i 1)‖) ^ 2 := by gcongr
    _ ≤ (∑ i : Fin 3, |t i| ^ 2) * ∑ i : Fin 3, ‖L (EuclideanSpace.single i 1)‖ ^ 2 := h2
    _ = ‖t‖ ^ 2 * ∑ i : Fin 3, ‖L (EuclideanSpace.single i 1)‖ ^ 2 := by rw [h3]

/-- The segment formula with Cauchy–Schwarz on `[0, 1]`: for `w ∈ C¹`,
`|w(x - t) - w(x)|² ≤ ∫₀¹ |Dw(x - s t) t|² ds`. -/
theorem enorm_sub_sq_le_segment {w : E3 → ℂ} (hw : ContDiff ℝ 1 w) (x t : E3) :
    ‖w (x - t) - w x‖ₑ ^ 2 ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - s • t) t‖ₑ ^ 2 := by
  have hpath : Continuous fun s : ℝ ↦ x - s • t :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hgc : Continuous fun s : ℝ ↦ fderiv ℝ w (x - s • t) t :=
    ((hw.continuous_fderiv one_ne_zero).comp hpath).clm_apply continuous_const
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun s : ℝ ↦ w (x - s • t)) (-fderiv ℝ w (x - s • t) t) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ ↦ x - s • t) (-t) s := by
      simpa using ((hasDerivAt_id s).smul_const t).const_sub x
    have h2 := ((hw.differentiable one_ne_zero) (x - s • t)).hasFDerivAt.comp_hasDerivAt s h1
    simpa [Function.comp_def, map_neg] using h2
  have hftc : ∫ s in (0 : ℝ)..1, -fderiv ℝ w (x - s • t) t = w (x - t) - w x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hgc.neg.intervalIntegrable 0 1)]
    simp
  have hnorm : ‖w (x - t) - w x‖ₑ ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - s • t) t‖ₑ := by
    rw [← hftc, intervalIntegral.integral_of_le zero_le_one]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    simp_rw [enorm_neg]
  have hμ : (volume.restrict (Ioc (0 : ℝ) 1)) univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num
  calc ‖w (x - t) - w x‖ₑ ^ 2
      ≤ (∫⁻ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - s • t) t‖ₑ) ^ 2 := by gcongr
    _ ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - s • t) t‖ₑ ^ 2 :=
      lintegral_sq_le_of_measure_univ hμ hgc.enorm.aemeasurable

/-- The translation law for `w ∈ C¹`:
`∫ |w(x - t) - w(x)|² ≤ |t|² Σᵢ ∫ |∂ᵢ w|²`. -/
theorem lintegral_translate_sub_le_of_contDiff {w : E3 → ℂ} (hw : ContDiff ℝ 1 w) (t : E3) :
    ∫⁻ x, ‖w (x - t) - w x‖ₑ ^ 2 ≤
      ENNReal.ofReal (‖t‖ ^ 2) *
        ∑ i : Fin 3, ∫⁻ y, ‖fderiv ℝ w y (EuclideanSpace.single i 1)‖ₑ ^ 2 := by
  have hDc : Continuous fun y ↦ fderiv ℝ w y := hw.continuous_fderiv one_ne_zero
  have hmeas : AEMeasurable (uncurry fun (x : E3) (s : ℝ) ↦ ‖fderiv ℝ w (x - s • t) t‖ₑ ^ 2)
      ((volume : Measure E3).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hc : Continuous fun p : E3 × ℝ ↦ fderiv ℝ w (p.1 - p.2 • t) t :=
      (hDc.comp (continuous_fst.sub (continuous_snd.smul continuous_const))).clm_apply
        continuous_const
    exact (hc.enorm.measurable.pow_const 2).aemeasurable
  have e : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
    intro z
    rw [ENNReal.ofReal_pow (norm_nonneg z), ofReal_norm]
  have hpt : ∀ y : E3, ‖fderiv ℝ w y t‖ₑ ^ 2 ≤ ENNReal.ofReal (‖t‖ ^ 2) *
      ∑ i : Fin 3, ‖fderiv ℝ w y (EuclideanSpace.single i 1)‖ₑ ^ 2 := by
    intro y
    have h := norm_apply_sq_le (fderiv ℝ w y) t
    simp only [e]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h
  have hmeasi : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      AEMeasurable (fun y ↦ ‖fderiv ℝ w y (EuclideanSpace.single i 1)‖ₑ ^ 2) volume :=
    fun i _ ↦ ((hDc.clm_apply continuous_const).enorm.measurable.pow_const 2).aemeasurable
  calc ∫⁻ x, ‖w (x - t) - w x‖ₑ ^ 2
      ≤ ∫⁻ x, ∫⁻ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - s • t) t‖ₑ ^ 2 :=
        lintegral_mono fun x ↦ enorm_sub_sq_le_segment hw x t
    _ = ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x, ‖fderiv ℝ w (x - s • t) t‖ₑ ^ 2 :=
        lintegral_lintegral_swap hmeas
    _ = ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ y, ‖fderiv ℝ w y t‖ₑ ^ 2 := by
        refine lintegral_congr fun s ↦ ?_
        exact lintegral_sub_right_eq_self (fun y ↦ ‖fderiv ℝ w y t‖ₑ ^ 2) (s • t)
    _ = ∫⁻ y, ‖fderiv ℝ w y t‖ₑ ^ 2 := by
        rw [setLIntegral_const, Real.volume_Ioc]
        norm_num
    _ ≤ ∫⁻ y, ENNReal.ofReal (‖t‖ ^ 2) *
          ∑ i : Fin 3, ‖fderiv ℝ w y (EuclideanSpace.single i 1)‖ₑ ^ 2 := lintegral_mono hpt
    _ = ENNReal.ofReal (‖t‖ ^ 2) *
          ∑ i : Fin 3, ∫⁻ y, ‖fderiv ℝ w y (EuclideanSpace.single i 1)‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ hmeasi]

/-- The kinetic energy as a sum of `lintegral`s of `‖·‖ₑ²`. -/
theorem kinetic_eq_sum_lintegral_enorm (G : Fin 3 → E3 → ℂ) :
    kinetic G = ∑ i : Fin 3, ∫⁻ x, ‖G i x‖ₑ ^ 2 := by
  unfold kinetic
  refine Finset.sum_congr rfl fun i _ ↦ lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Passing a uniform bound on `∫ |gₙ|²` to an `L²` limit. -/
theorem lintegral_enorm_sq_le_of_tendsto {f : E3 → ℂ} {g : ℕ → E3 → ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : ∀ n, AEStronglyMeasurable (g n) volume)
    (hlim : Tendsto (fun n ↦ eLpNorm (f - g n) 2 volume) atTop (𝓝 0)) {C : ℝ≥0∞}
    (hC : ∀ n, ∫⁻ x, ‖g n x‖ₑ ^ 2 ≤ C) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ≤ C := by
  have hnorm : ∀ h : E3 → ℂ, eLpNorm h 2 volume = (∫⁻ x, ‖h x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    intro h
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have hle : ∀ n, eLpNorm f 2 volume ≤ eLpNorm (f - g n) 2 volume + C ^ (1 / 2 : ℝ) := by
    intro n
    calc eLpNorm f 2 volume = eLpNorm ((f - g n) + g n) 2 volume := by rw [sub_add_cancel]
      _ ≤ eLpNorm (f - g n) 2 volume + eLpNorm (g n) 2 volume :=
          eLpNorm_add_le (hf.sub (hg n)) (hg n) one_le_two
      _ ≤ eLpNorm (f - g n) 2 volume + C ^ (1 / 2 : ℝ) := by
          rw [hnorm (g n)]
          gcongr
          exact hC n
  have hlim2 : Tendsto (fun n ↦ eLpNorm (f - g n) 2 volume + C ^ (1 / 2 : ℝ)) atTop
      (𝓝 (C ^ (1 / 2 : ℝ))) := by
    simpa using hlim.add_const (C ^ (1 / 2 : ℝ))
  have h1 : eLpNorm f 2 volume ≤ C ^ (1 / 2 : ℝ) := ge_of_tendsto' hlim2 hle
  rw [hnorm f] at h1
  calc ∫⁻ x, ‖f x‖ₑ ^ 2 = ((∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
        rw [← ENNReal.rpow_mul]
        norm_num
    _ ≤ (C ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow h1 (by norm_num)
    _ = C := by
        rw [← ENNReal.rpow_mul]
        norm_num

/-- **The translation law of `H¹(ℝ³)`.** For `u ∈ H¹(ℝ³)` with weak gradient `G`,
`∫ |u(x - t) - u(x)|² dx ≤ |t|² ∫ |G|²`. -/
theorem lintegral_translate_sub_le {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ}
    (hu : IsH1WithGradient u G) (t : E3) :
    ∫⁻ x, ‖u (x - t) - u x‖ₑ ^ 2 ≤ ENNReal.ofReal (‖t‖ ^ 2) * kinetic G := by
  have hloc : LocallyIntegrable u volume := hu.1.locallyIntegrable (by norm_num)
  have hum : AEStronglyMeasurable u volume := hu.1.aestronglyMeasurable
  set w : ℕ → E3 → ℂ := fun n ↦ (mollBump (E := E3) n).normed volume ⋆[lsmul ℝ ℝ, volume] u
    with hw_def
  have hwd : ∀ n, ContDiff ℝ 1 (w n) := fun n ↦
    (contDiff_mollify hloc (mollBump n)).of_le (by exact_mod_cast le_top)
  have hwg : ∀ n, ∑ i : Fin 3, ∫⁻ y, ‖fderiv ℝ (w n) y (EuclideanSpace.single i 1)‖ₑ ^ 2 ≤
      kinetic G := by
    intro n
    rw [kinetic_eq_sum_lintegral_enorm]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have e : ∀ y, fderiv ℝ (w n) y (EuclideanSpace.single i 1) =
        ((mollBump (E := E3) n).normed volume ⋆[lsmul ℝ ℝ, volume] G i) y :=
      fun y ↦ fderiv_mollify_apply hloc (hu.2 i).2 (mollBump n) y
    simp only [e]
    exact lintegral_enorm_convolution_sq_le volume (mollBump n) (hu.2 i).1.aestronglyMeasurable
  have hbound : ∀ n, ∫⁻ x, ‖w n (x - t) - w n x‖ₑ ^ 2 ≤
      ENNReal.ofReal (‖t‖ ^ 2) * kinetic G := by
    intro n
    refine (lintegral_translate_sub_le_of_contDiff (hwd n) t).trans ?_
    gcongr
    exact hwg n
  have hwm : ∀ n, AEStronglyMeasurable (w n) volume :=
    fun n ↦ (hwd n).continuous.aestronglyMeasurable
  have hmp : MeasurePreserving (fun x : E3 ↦ x - t) volume volume :=
    measurePreserving_sub_right volume t
  have hdiff : ∀ n, eLpNorm ((fun x ↦ u (x - t) - u x) - fun x ↦ w n (x - t) - w n x) 2 volume ≤
      eLpNorm (u - w n) 2 volume + eLpNorm (u - w n) 2 volume := by
    intro n
    have hv : AEStronglyMeasurable (u - w n) volume := hum.sub (hwm n)
    have e : ((fun x ↦ u (x - t) - u x) - fun x ↦ w n (x - t) - w n x) =
        (fun x ↦ (u - w n) (x - t)) - (u - w n) := by
      ext x
      simp only [Pi.sub_apply]
      ring
    rw [e]
    calc eLpNorm ((fun x ↦ (u - w n) (x - t)) - (u - w n)) 2 volume
        ≤ eLpNorm (fun x ↦ (u - w n) (x - t)) 2 volume + eLpNorm (u - w n) 2 volume :=
          eLpNorm_sub_le (hv.comp_measurePreserving hmp) hv one_le_two
      _ = eLpNorm (u - w n) 2 volume + eLpNorm (u - w n) 2 volume := by
          rw [show (fun x ↦ (u - w n) (x - t)) = (u - w n) ∘ fun x ↦ x - t from rfl,
            eLpNorm_comp_measurePreserving hv hmp]
  have ht0 : Tendsto (fun n ↦ eLpNorm (u - w n) 2 volume) atTop (𝓝 0) :=
    (tendsto_eLpNorm_mollify_sub volume hu.1).congr fun n ↦ eLpNorm_sub_comm _ _ _ _
  have hlim : Tendsto (fun n ↦ eLpNorm ((fun x ↦ u (x - t) - u x) -
      fun x ↦ w n (x - t) - w n x) 2 volume) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n ↦ eLpNorm (u - w n) 2 volume + eLpNorm (u - w n) 2 volume) atTop
        (𝓝 0) := by
      simpa using ht0.add ht0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ ↦ bot_le) hdiff
  refine lintegral_enorm_sq_le_of_tendsto (f := fun x ↦ u (x - t) - u x)
    (g := fun n x ↦ w n (x - t) - w n x)
    ((hum.comp_measurePreserving hmp).sub hum) (fun n ↦ ?_) hlim hbound
  exact (((hwd n).continuous.comp (continuous_id.sub continuous_const)).sub
    (hwd n).continuous).aestronglyMeasurable

/-- **The mollification rate of `H¹(ℝ³)`.** For `u ∈ H¹(ℝ³)` with weak gradient `G` and a
normed bump `ρ` of outer radius `r`, `∫ |ρ ⋆ u - u|² ≤ r² ∫ |G|²`. -/
theorem lintegral_mollify_sub_le {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ}
    (hu : IsH1WithGradient u G) (φ : ContDiffBump (0 : E3)) :
    ∫⁻ x, ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) x - u x‖ₑ ^ 2 ≤
      ENNReal.ofReal (φ.rOut ^ 2) * kinetic G := by
  have hloc : LocallyIntegrable u volume := hu.1.locallyIntegrable (by norm_num)
  have hum : AEStronglyMeasurable u volume := hu.1.aestronglyMeasurable
  have hpt : ∀ x, ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) x - u x‖ₑ ^ 2 ≤
      ∫⁻ s, ENNReal.ofReal (φ.normed volume s) * ‖u (x - s) - u x‖ₑ ^ 2 := by
    intro x
    have hf0 : AEStronglyMeasurable (fun y ↦ u y - u x) volume :=
      hum.sub aestronglyMeasurable_const
    have h := enorm_convolution_sq_le volume φ hf0 x
    have hex : Integrable (fun s ↦ φ.normed volume s • u (x - s)) volume := by
      have := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left (lsmul ℝ ℝ)
        (φ.continuous_normed (μ := volume)) hloc x
      simpa only [ConvolutionExistsAt, lsmul_apply] using this
    have hconv : (φ.normed volume ⋆[lsmul ℝ ℝ, volume] fun y ↦ u y - u x) x =
        (φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) x - u x := by
      rw [convolution_def, convolution_def]
      simp only [lsmul_apply, smul_sub]
      rw [integral_sub hex (φ.integrable_normed.smul_const (u x)), integral_smul_const,
        φ.integral_normed, one_smul]
    rw [hconv] at h
    exact h
  have hmeas : AEMeasurable
      (uncurry fun x s ↦ ENNReal.ofReal (φ.normed volume s) * ‖u (x - s) - u x‖ₑ ^ 2)
      ((volume : Measure E3).prod volume) := by
    have h1 : AEMeasurable (fun p : E3 × E3 ↦ ENNReal.ofReal (φ.normed volume p.2))
        ((volume : Measure E3).prod volume) :=
      (φ.continuous_normed.measurable.ennreal_ofReal.comp measurable_snd).aemeasurable
    have h2 : AEStronglyMeasurable (fun p : E3 × E3 ↦ u (p.1 - p.2))
        ((volume : Measure E3).prod volume) :=
      hum.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)
    have h3 : AEStronglyMeasurable (fun p : E3 × E3 ↦ u p.1)
        ((volume : Measure E3).prod volume) :=
      hum.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact h1.mul ((h2.sub h3).enorm.pow_const 2)
  have hkey : ∀ s, ENNReal.ofReal (φ.normed volume s) * ∫⁻ x, ‖u (x - s) - u x‖ₑ ^ 2 ≤
      ENNReal.ofReal (φ.normed volume s) * (ENNReal.ofReal (φ.rOut ^ 2) * kinetic G) := by
    intro s
    by_cases h0 : φ.normed volume s = 0
    · simp [h0]
    · have hs : s ∈ Metric.ball (0 : E3) φ.rOut := by
        rw [← φ.support_normed_eq (μ := volume)]
        exact h0
      have hs' : ‖s‖ ≤ φ.rOut := (mem_ball_zero_iff.1 hs).le
      gcongr
      refine (lintegral_translate_sub_le hu s).trans ?_
      gcongr
  have hint1 : ∫⁻ s, ENNReal.ofReal (φ.normed volume s) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
      (Eventually.of_forall φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]
  calc ∫⁻ x, ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) x - u x‖ₑ ^ 2
      ≤ ∫⁻ x, ∫⁻ s, ENNReal.ofReal (φ.normed volume s) * ‖u (x - s) - u x‖ₑ ^ 2 :=
        lintegral_mono hpt
    _ = ∫⁻ s, ∫⁻ x, ENNReal.ofReal (φ.normed volume s) * ‖u (x - s) - u x‖ₑ ^ 2 :=
        lintegral_lintegral_swap hmeas
    _ = ∫⁻ s, ENNReal.ofReal (φ.normed volume s) * ∫⁻ x, ‖u (x - s) - u x‖ₑ ^ 2 :=
        lintegral_congr fun s ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ∫⁻ s, ENNReal.ofReal (φ.normed volume s) *
          (ENNReal.ofReal (φ.rOut ^ 2) * kinetic G) := lintegral_mono hkey
    _ = ENNReal.ofReal (φ.rOut ^ 2) * kinetic G := by
        rw [lintegral_mul_const _ φ.continuous_normed.measurable.ennreal_ofReal, hint1, one_mul]

end LiebThirringSum

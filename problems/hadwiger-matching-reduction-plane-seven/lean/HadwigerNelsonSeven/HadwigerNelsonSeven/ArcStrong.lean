import HadwigerNelsonSeven.PairStrong

set_option autoImplicit false

/-!
# (5.6): strong convergence of a palette indicator along converging arc maps

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), proof of Lemma 5.2,
assertion 3:

> zn + rn f = x + sn(f) + tn(f), where sn, tn are nonparallel and converge to s, t in C1 on the
> smaller arc. Shrinking the arc if necessary, s is a diffeomorphism with derivative bounded away
> from zero, and the sn have uniformly bounded inverse derivatives for large n.
> For Di = Dx,i, these facts imply
> 1_{Di}(sn(f)) −→ 1_{Di}(s(f)) in L1 on the smaller arc. (5.6)
> To verify it, approximate 1_{Di} on a common image interval by a continuous function in angular
> L1. Change of variables and the inverse-derivative bounds control the errors of composition
> uniformly for sn and for s. Uniform convergence of sn handles the continuous approximant.

The abstract step is `tendsto_lintegral_edist_comp`: on a finite measure space, a bounded measurable
`f : ℝ → ℝ` composed with maps `s n` converging uniformly (almost everywhere) to a bounded `sl`
converges in `L¹`, once every `s n` and `sl` pulls the Lebesgue integral back with a common factor
`K` (the inverse-derivative bound). On the arc `[a, b]` that factor is `m⁻¹` for injective maps
with `m ≤ |s'|` (`lintegral_comp_le_of_deriv`, change of variables). (5.6) itself is
`tendsto_setLIntegral_indicator_comp`; `indicator_comp_hyps_witness` is the satisfiability witness
of its hypotheses at the identity maps of `[0, 1]`.
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Topology Set
open scoped ENNReal

/-- `L¹` continuity of composition with a bounded measurable function along uniformly converging
maps whose pullbacks of Lebesgue measure have a common density bound `K`. -/
theorem tendsto_lintegral_edist_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : ℝ → ℝ} (hf : Measurable f) (hf1 : ∀ z, |f z| ≤ 1)
    {s : ℕ → α → ℝ} {sl : α → ℝ} (hsm : ∀ n, AEMeasurable (s n) μ)
    {R : ℝ} (hR : ∀ᵐ a ∂μ, |sl a| ≤ R)
    (hu : ∀ ε > 0, ∀ᶠ n in atTop, ∀ᵐ a ∂μ, |s n a - sl a| < ε)
    {K : ℝ} (hK : 0 ≤ K)
    (hpb : ∀ n, ∀ g : ℝ → ℝ≥0∞, ∫⁻ a, g (s n a) ∂μ ≤ ENNReal.ofReal K * ∫⁻ z, g z)
    (hpbl : ∀ g : ℝ → ℝ≥0∞, ∫⁻ a, g (sl a) ∂μ ≤ ENNReal.ofReal K * ∫⁻ z, g z) :
    Tendsto (fun n => ∫⁻ a, edist (f (s n a)) (f (sl a)) ∂μ) atTop (𝓝 0) := by
  set KS : Set ℝ := Icc (-(R + 1)) (R + 1)
  have hKm : MeasurableSet KS := measurableSet_Icc
  set fK : ℝ → ℝ := KS.indicator f
  have hfKm : Measurable fK := hf.indicator hKm
  have hfK : Integrable fK volume := by
    refine IntegrableOn.integrable_indicator ?_ hKm
    exact Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne)
      hf.aestronglyMeasurable (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hf1 z)
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨e, -, he0, heε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have he : 0 < e := ENNReal.ofReal_pos.1 he0
  set δ0 : ℝ := e / (3 * (K + 1))
  have hδ0 : 0 < δ0 := by positivity
  have hKδ : K * δ0 ≤ e / 3 := by
    rw [mul_comm, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨φ, hφs, hφA, hφc, -⟩ := hfK.exists_hasCompactSupport_lintegral_sub_le
    (ε := ENNReal.ofReal δ0) (by simp [hδ0])
  set g : ℝ → ℝ≥0∞ := fun z => edist (fK z) (φ z)
  have hgm : Measurable g := hfKm.edist hφc.measurable
  have hgA : ∫⁻ z, g z ≤ ENNReal.ofReal δ0 := by
    simpa only [g, edist_eq_enorm_sub] using hφA
  set M : ℝ := (μ univ).toReal
  have hM : μ univ = ENNReal.ofReal M := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  set θ : ℝ := e / (3 * (M + 1))
  have hθ : 0 < θ := by positivity
  have hθM : θ * M ≤ e / 3 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨ρ, hρ, hφu⟩ := Metric.uniformContinuous_iff.1
    (hφs.uniformContinuous_of_continuous hφc) θ hθ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu (min ρ 1) (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  have hpt : ∀ᵐ a ∂μ, edist (f (s n a)) (f (sl a)) ≤
      g (s n a) + ENNReal.ofReal θ + g (sl a) := by
    filter_upwards [hN n hn, hR] with a ha hRa
    have h1 := abs_lt.1 (ha.trans_le (min_le_right _ _))
    have h2 := abs_le.1 hRa
    have hz : s n a ∈ KS := ⟨by linarith, by linarith⟩
    have hw : sl a ∈ KS := ⟨by linarith, by linarith⟩
    have hfz : f (s n a) = fK (s n a) := (indicator_of_mem hz f).symm
    have hfw : f (sl a) = fK (sl a) := (indicator_of_mem hw f).symm
    have hmid : edist (φ (s n a)) (φ (sl a)) ≤ ENNReal.ofReal θ := by
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal (hφu ?_).le
      rw [Real.dist_eq]
      exact ha.trans_le (min_le_left _ _)
    rw [hfz, hfw]
    calc edist (fK (s n a)) (fK (sl a))
        ≤ edist (fK (s n a)) (φ (s n a)) + edist (φ (s n a)) (φ (sl a)) +
          edist (φ (sl a)) (fK (sl a)) := edist_triangle4 _ _ _ _
      _ ≤ g (s n a) + ENNReal.ofReal θ + g (sl a) := by
          rw [edist_comm (φ (sl a))]
          gcongr
  have hm1 : AEMeasurable (fun a => g (s n a) + ENNReal.ofReal θ) μ :=
    (hgm.comp_aemeasurable (hsm n)).add aemeasurable_const
  calc ∫⁻ a, edist (f (s n a)) (f (sl a)) ∂μ
      ≤ ∫⁻ a, (g (s n a) + ENNReal.ofReal θ + g (sl a)) ∂μ := lintegral_mono_ae hpt
    _ = ∫⁻ a, g (s n a) ∂μ + ENNReal.ofReal θ * μ univ + ∫⁻ a, g (sl a) ∂μ := by
        have hm0 : AEMeasurable (fun a => g (s n a)) μ := hgm.comp_aemeasurable (hsm n)
        rw [lintegral_add_left' hm1, lintegral_add_left' hm0, lintegral_const]
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal δ0 + ENNReal.ofReal θ * ENNReal.ofReal M +
        ENNReal.ofReal K * ENNReal.ofReal δ0 := by
        rw [hM]
        gcongr
        · exact (hpb n g).trans (by gcongr)
        · exact (hpbl g).trans (by gcongr)
    _ = ENNReal.ofReal (K * δ0 + θ * M + K * δ0) := by
        rw [← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul hθ.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal e := ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ε := heε.le

/-- Change of variables on an arc: an injective map with derivative at least `m > 0` in absolute
value pulls the Lebesgue integral back with the factor `m⁻¹`. -/
theorem lintegral_comp_le_of_deriv {a b m : ℝ} (hm : 0 < m) {s s' : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt s (s' x) (Icc a b) x) (hinj : InjOn s (Icc a b))
    (hs' : ∀ x ∈ Icc a b, m ≤ |s' x|) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Icc a b, g (s x) ≤ ENNReal.ofReal m⁻¹ * ∫⁻ z, g z := by
  calc ∫⁻ x in Icc a b, g (s x)
      ≤ ∫⁻ x in Icc a b, ENNReal.ofReal m⁻¹ * (ENNReal.ofReal |s' x| * g (s x)) := by
        refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
        have h1 : 1 ≤ ENNReal.ofReal m⁻¹ * ENNReal.ofReal |s' x| := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hm.le), ENNReal.one_le_ofReal, inv_mul_eq_div,
            one_le_div hm]
          exact hs' x hx
        calc g (s x) = 1 * g (s x) := (one_mul _).symm
          _ ≤ ENNReal.ofReal m⁻¹ * ENNReal.ofReal |s' x| * g (s x) := by gcongr
          _ = _ := mul_assoc _ _ _
    _ = ENNReal.ofReal m⁻¹ * ∫⁻ x in Icc a b, ENNReal.ofReal |s' x| * g (s x) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal m⁻¹ * ∫⁻ z in s '' Icc a b, g z := by
        rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hd hinj]
    _ ≤ ENNReal.ofReal m⁻¹ * ∫⁻ z, g z := by
        gcongr
        exact Measure.restrict_le_self

/-- **(5.6)** of Lemma 5.2: on an arc `[a, b]`, for injective maps `s n`, `sl` with derivatives at
least `m > 0` in absolute value and `s n → sl` uniformly, and every measurable `D`,
`1_D (s n f) → 1_D (sl f)` in `L¹` of the arc. -/
theorem tendsto_setLIntegral_indicator_comp {a b m : ℝ} (hm : 0 < m) {D : Set ℝ}
    (hD : MeasurableSet D) {s s' : ℕ → ℝ → ℝ} {sl sl' : ℝ → ℝ}
    (hd : ∀ n, ∀ x ∈ Icc a b, HasDerivWithinAt (s n) (s' n x) (Icc a b) x)
    (hinj : ∀ n, InjOn (s n) (Icc a b)) (hs' : ∀ n, ∀ x ∈ Icc a b, m ≤ |s' n x|)
    (hdl : ∀ x ∈ Icc a b, HasDerivWithinAt sl (sl' x) (Icc a b) x)
    (hinjl : InjOn sl (Icc a b)) (hsl' : ∀ x ∈ Icc a b, m ≤ |sl' x|)
    (hu : TendstoUniformlyOn s sl atTop (Icc a b)) :
    Tendsto (fun n => ∫⁻ x in Icc a b,
      edist (D.indicator (fun _ => (1 : ℝ)) (s n x)) (D.indicator (fun _ => (1 : ℝ)) (sl x)))
      atTop (𝓝 0) := by
  have hcont : ∀ n, ContinuousOn (s n) (Icc a b) := fun n x hx => (hd n x hx).continuousWithinAt
  have hcontl : ContinuousOn sl (Icc a b) := fun x hx => (hdl x hx).continuousWithinAt
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontl
  refine tendsto_lintegral_edist_comp (μ := volume.restrict (Icc a b))
    (measurable_const.indicator hD) (fun z => ?_)
    (fun n => (hcont n).aemeasurable measurableSet_Icc)
    (R := R) ?_ (fun ε hε => ?_) (inv_nonneg.2 hm.le)
    (fun n g => lintegral_comp_le_of_deriv hm (hd n) (hinj n) (hs' n) g)
    (fun g => lintegral_comp_le_of_deriv hm hdl hinjl hsl' g)
  · by_cases h : z ∈ D <;> simp [h]
  · exact (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx => by
      simpa [Real.norm_eq_abs] using hR x hx)
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε] with n hn
    refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx => ?_)
    rw [← Real.dist_eq, dist_comm]
    exact hn x hx

/-- Satisfiability witness (regression guard, one fixed instance): the identity maps of `[0, 1]`
with derivative `1` and `m = 1` satisfy every hypothesis of `tendsto_setLIntegral_indicator_comp`
on the maps. -/
theorem indicator_comp_hyps_witness :
    (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (id : ℝ → ℝ) 1 (Icc 0 1) x) ∧
      InjOn (id : ℝ → ℝ) (Icc 0 1) ∧ (∀ x ∈ Icc (0 : ℝ) 1, (1 : ℝ) ≤ |(fun _ : ℝ => (1 : ℝ)) x|) ∧
      TendstoUniformlyOn (fun _ : ℕ => (id : ℝ → ℝ)) id atTop (Icc 0 1) :=
  ⟨fun x _ => hasDerivWithinAt_id x _, injOn_id _, fun _ _ => by simp,
    Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ x _ => by simpa using hε⟩

end HadwigerNelsonSeven

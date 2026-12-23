import HadwigerNelsonSeven.PaletteAnnulus
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

set_option autoImplicit false

/-!
# A typical centre does not carry its own label in its palette

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Lemma 5.2, assertion 2:

> If e is an angular density-one point of Dx,i = {e′ : i ∈ Px (e′)}, then for each v nonparallel
> to e, the spatial density of Ai at x + e + v is zero.

Applied at the centre `q` itself with `i = c q`: the points `q + e + v` with `e` a
density point of `D = {s | c q ∈ P s}` fill, in polar coordinates about `q`, the set
`θ - arccos (ρ / 2) ∈ D` (`e = θ - arccos (ρ / 2)`, `v = θ + arccos (ρ / 2)`,
`unitVec e + unitVec v = ρ • unitVec θ`), whose share of every small disc about `q` is
`|D ∩ (0, 2π]| / (2π)` by periodicity. The colour class of `c q` has density zero
there, so a positive share contradicts density one at the typical point `q`.
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Topology Real Metric Set
open scoped ENNReal

/-- Polar coordinates about a centre `q` of the plane. -/
theorem lintegral_polar (q : Plane) {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * g (q + p.1 • unitVec p.2) := by
  have hφ : MeasurePreserving
      (fun z : ℝ × ℝ => q + WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm z)) volume volume :=
    (measurePreserving_add_left volume q).comp
      ((PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm)
  rw [← hφ.lintegral_comp hg, ← lintegral_comp_polarCoord_symm]
  refine lintegral_congr fun p => ?_
  rw [smul_eq_mul]
  congr 2
  ext j
  fin_cases j <;> simp [unitVec, MeasurableEquiv.finTwoArrow, polarCoord_symm_apply]

/-- The point `q + ρ • unitVec θ` lies at distance `|ρ|` from `q`. -/
theorem dist_add_smul_unitVec (q : Plane) (ρ θ : ℝ) : dist (q + ρ • unitVec θ) q = |ρ| := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs]

/-- A sector integral in polar coordinates: the indicator of `θ - a ρ ∈ E` over the disc of
radius `h` about `q`, when every window `(-π - a ρ, π - a ρ)` meets `E` in measure `m`. -/
theorem lintegral_polar_sector (q : Plane) {h : ℝ} (hh : 0 ≤ h) {E : Set ℝ} (hE : MeasurableSet E)
    {a : ℝ → ℝ} (ha : Measurable a) {m : ℝ≥0∞}
    (hm : ∀ ρ, volume (E ∩ Ioo (-π - a ρ) (π - a ρ)) = m) :
    ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
      ((closedBall q h).indicator 1 (q + p.1 • unitVec p.2) * E.indicator 1 (p.2 - a p.1)) =
      m * ENNReal.ofReal (h ^ 2 / 2) := by
  have hΨ : Continuous fun p : ℝ × ℝ => q + p.1 • unitVec p.2 :=
    continuous_const.add (continuous_fst.smul (continuous_unitVec.comp continuous_snd))
  have hmeas : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 *
      ((closedBall q h).indicator 1 (q + p.1 • unitVec p.2) * E.indicator 1 (p.2 - a p.1)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (((measurable_one.indicator measurableSet_closedBall).comp hΨ.measurable).mul
        ((measurable_one.indicator hE).comp (measurable_snd.sub (ha.comp measurable_fst))))
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ hmeas.aemeasurable]
  have hin : ∀ ρ ∈ Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (ρ, θ).1 *
      ((closedBall q h).indicator 1 (q + (ρ, θ).1 • unitVec (ρ, θ).2) *
        E.indicator 1 ((ρ, θ).2 - a (ρ, θ).1)) =
      m * (Iic h).indicator (fun ρ => ENNReal.ofReal ρ) ρ := by
    intro ρ hρ
    have hball : ∀ θ, (closedBall q h).indicator (1 : Plane → ℝ≥0∞) (q + ρ • unitVec θ) =
        (Iic h).indicator 1 ρ := by
      intro θ
      have hiff : q + ρ • unitVec θ ∈ closedBall q h ↔ ρ ∈ Iic h := by
        rw [mem_closedBall, dist_add_smul_unitVec, abs_of_pos hρ, mem_Iic]
      by_cases hρh : ρ ∈ Iic h
      · rw [indicator_of_mem (hiff.2 hρh), indicator_of_mem hρh]
        rfl
      · rw [indicator_of_notMem (fun h' => hρh (hiff.1 h')), indicator_of_notMem hρh]
    simp only [hball]
    have hpre : MeasurableSet ((fun θ => θ + -a ρ) ⁻¹' E) := hE.preimage (measurable_add_const _)
    have hwin : ∫⁻ θ in Ioo (-π) π, E.indicator (1 : ℝ → ℝ≥0∞) (θ - a ρ) = m := by
      have e1 : (fun θ => E.indicator (1 : ℝ → ℝ≥0∞) (θ - a ρ)) =
          ((fun θ => θ + -a ρ) ⁻¹' E).indicator 1 := by
        funext θ
        rw [sub_eq_add_neg]
        rfl
      rw [e1, lintegral_indicator_one hpre, Measure.restrict_apply hpre]
      have e2 : (fun θ => θ + -a ρ) ⁻¹' E ∩ Ioo (-π) π =
          (fun θ => θ + -a ρ) ⁻¹' (E ∩ Ioo (-π - a ρ) (π - a ρ)) := by
        ext θ
        simp only [mem_inter_iff, mem_preimage, mem_Ioo]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, by linarith, by linarith⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, by linarith, by linarith⟩
      rw [e2, measure_preimage_add_right, hm]
    have hmE : Measurable fun θ : ℝ => E.indicator (1 : ℝ → ℝ≥0∞) (θ - a ρ) :=
      (measurable_one.indicator hE).comp (measurable_sub_const _)
    simp only [← mul_assoc]
    rw [lintegral_const_mul _ hmE, hwin]
    by_cases hρh : ρ ≤ h
    · rw [indicator_of_mem (show ρ ∈ Iic h from hρh), indicator_of_mem (show ρ ∈ Iic h from hρh),
        Pi.one_apply, mul_one]
      ring
    · rw [indicator_of_notMem (show ρ ∉ Iic h from hρh),
        indicator_of_notMem (show ρ ∉ Iic h from hρh)]
      simp
  rw [setLIntegral_congr_fun measurableSet_Ioi hin,
    lintegral_const_mul _ (ENNReal.measurable_ofReal.indicator measurableSet_Iic),
    lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi]
  congr 1
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le hh, integral_id]
    congr 1
    ring
  · exact (continuous_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hx.1.le

/-- A `2π`-periodic measurable set meets every half-open window of length `2π` in the same
measure. -/
theorem volume_inter_Ioc_periodic {D : Set ℝ} (hD : MeasurableSet D)
    (hper : ∀ s, s + 2 * π ∈ D ↔ s ∈ D) (a : ℝ) :
    volume (D ∩ Ioc a (a + 2 * π)) = volume (D ∩ Ioc 0 (2 * π)) := by
  have hf : Function.Periodic (D.indicator (1 : ℝ → ℝ)) (2 * π) := by
    intro s
    by_cases hs : s ∈ D
    · rw [indicator_of_mem hs, indicator_of_mem ((hper s).2 hs)]
      rfl
    · rw [indicator_of_notMem hs, indicator_of_notMem fun h => hs ((hper s).1 h)]
  have h := hf.intervalIntegral_add_eq a 0
  rw [zero_add, intervalIntegral.integral_of_le (by linarith [pi_pos]),
    intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_indicator_one hD,
    integral_indicator_one hD, measureReal_restrict_apply hD, measureReal_restrict_apply hD] at h
  have hfin : ∀ b : ℝ, volume (D ∩ Ioc b (b + 2 * π)) ≠ ⊤ := fun b =>
    ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono inter_subset_right)
  have := (ENNReal.toReal_eq_toReal_iff' (hfin a) (by simpa using hfin 0)).1 h
  simpa using this

/-- `unitVec (θ - α) + unitVec (θ + α) = ρ • unitVec θ` for `α = arccos (ρ / 2)`, `|ρ| ≤ 2`. -/
theorem unitVec_sub_add_arccos (θ ρ : ℝ) (h0 : -2 ≤ ρ) (h2 : ρ ≤ 2) :
    unitVec (θ - arccos (ρ / 2)) + unitVec (θ + arccos (ρ / 2)) = ρ • unitVec θ := by
  have hc : cos (arccos (ρ / 2)) = ρ / 2 := cos_arccos (by linarith) (by linarith)
  ext j
  fin_cases j
  · simp [unitVec, cos_sub, cos_add, hc]
    ring
  · simp [unitVec, sin_sub, sin_add, hc]
    ring

/-- For `0 < ρ < 2` the two directions `θ ∓ arccos (ρ / 2)` are nonparallel. -/
theorem sin_two_arccos_ne_zero {ρ : ℝ} (h0 : 0 < ρ) (h2 : ρ < 2) (θ : ℝ) :
    sin ((θ + arccos (ρ / 2)) - (θ - arccos (ρ / 2))) ≠ 0 := by
  have hpos : 0 < arccos (ρ / 2) := arccos_pos.2 (by linarith)
  have hlt : arccos (ρ / 2) < π / 2 := arccos_lt_pi_div_two.2 (by linarith)
  refine (sin_pos_of_pos_of_lt_pi ?_ ?_).ne' <;> linarith

/-- **Set form.** Let `A` be a measurable set of the plane with density one at `q`, and `D` a
measurable `2π`-periodic set of angles such that `A` has density zero at `q + unitVec e + unitVec v`
for every density-one point `e` of `D` and every `v` nonparallel to `e` (assertion 2 of Lemma 5.2 at
the centre `q`). Then `D` is null. -/
theorem volume_eq_zero_of_polar_density {A : Set Plane} (hA : MeasurableSet A) {q : Plane}
    (hq : Tendsto (fun h => volume (A ∩ closedBall q h) / volume (closedBall q h))
      (𝓝[>] 0) (𝓝 1))
    {D : Set ℝ} (hD : MeasurableSet D) (hper : ∀ s, s + 2 * π ∈ D ↔ s ∈ D)
    (hden : ∀ e v, Tendsto (fun h => volume (D ∩ closedBall e h) / volume (closedBall e h))
        (𝓝[>] 0) (𝓝 1) → sin (v - e) ≠ 0 →
      Tendsto (fun h => volume (A ∩ closedBall (q + unitVec e + unitVec v) h) /
        volume (closedBall (q + unitVec e + unitVec v) h)) (𝓝[>] 0) (𝓝 0)) :
    volume D = 0 := by
  by_contra hD0
  set m := volume (D ∩ Ioc 0 (2 * π)) with hm_def
  have hg : Function.Periodic (fun s => s ∈ D) (2 * π) := fun s => propext (hper s)
  -- the share of the palette set on one period is positive
  have hm0 : m ≠ 0 := by
    intro hm
    apply hD0
    have h1 : ∀ᵐ s ∂angleMeasure, s ∉ D := by
      refine measure_eq_zero_iff_ae_notMem.1 ?_
      rw [angleMeasure, Measure.restrict_apply hD]
      exact hm
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_comp_toIocMod h1] with s hs hsD
    apply hs
    have := hg.sub_zsmul_eq (x := s) (toIocDiv two_pi_pos 0 s)
    rw [self_sub_toIocDiv_zsmul] at this
    change (toIocMod two_pi_pos 0 s ∈ D) = (s ∈ D) at this
    rw [this]
    exact hsD
  have hmtop : m ≠ ⊤ := ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono inter_subset_right)
  -- every window of length 2π
  have hwin : ∀ a : ℝ, volume (D ∩ Ioo (-π - a) (π - a)) = m := by
    intro a
    rw [measure_congr ((ae_eq_refl D).inter (Ioo_ae_eq_Ioc (μ := volume))),
      show π - a = (-π - a) + 2 * π by ring]
    exact volume_inter_Ioc_periodic hD hper _
  -- density points of D
  have hDd := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) D
  rw [ae_restrict_iff' hD] at hDd
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hDd)
  have hD₀m : MeasurableSet (D \ N) := hD.diff hNm
  have hD₀d : ∀ e ∈ D \ N, Tendsto (fun h => volume (D ∩ closedBall e h) /
      volume (closedBall e h)) (𝓝[>] 0) (𝓝 1) := by
    intro e he
    by_contra hne
    exact he.2 (hNsub fun h => hne (h he.1))
  have hD₀win : ∀ a : ℝ, volume ((D \ N) ∩ Ioo (-π - a) (π - a)) = m := by
    intro a
    rw [← hwin a]
    exact measure_congr ((sdiff_null_ae_eq_self hN0).inter (ae_eq_refl _))
  -- points of A without density one: null, and null in polar coordinates about q
  have hAd := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure Plane) A
  rw [ae_restrict_iff' hA] at hAd
  obtain ⟨NA, hNAsub, hNAm, hNA0⟩ := exists_measurable_superset_of_null (ae_iff.1 hAd)
  have hΨ : Continuous fun p : ℝ × ℝ => q + p.1 • unitVec p.2 :=
    continuous_const.add (continuous_fst.smul (continuous_unitVec.comp continuous_snd))
  have hnull : ∀ᵐ p ∂(volume.restrict polarCoord.target), q + p.1 • unitVec p.2 ∉ NA := by
    have h0 := lintegral_polar q (measurable_one.indicator hNAm)
    rw [lintegral_indicator_one hNAm, hNA0, eq_comm] at h0
    have hmN : Measurable fun p : ℝ × ℝ =>
        ENNReal.ofReal p.1 * NA.indicator 1 (q + p.1 • unitVec p.2) :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul
        ((measurable_one.indicator hNAm).comp hΨ.measurable)
    filter_upwards [(lintegral_eq_zero_iff hmN).1 h0,
      ae_restrict_mem polarCoord.open_target.measurableSet] with p hp hpt hpN
    have hρ : 0 < p.1 := hpt.1
    have hp' : ENNReal.ofReal p.1 * NA.indicator 1 (q + p.1 • unitVec p.2) = 0 := hp
    rw [indicator_of_mem hpN, Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero] at hp'
    linarith
  -- the polar inequality on every small disc
  have hkey : ∀ h : ℝ, 0 < h → h < 2 →
      volume (A ∩ closedBall q h) / volume (closedBall q h) + m / ENNReal.ofReal (2 * π) ≤ 1 := by
    intro h hh0 hh2
    set X := ENNReal.ofReal (h ^ 2 / 2) with hX
    have hX0 : X ≠ 0 := by rw [hX, Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hXtop : X ≠ ⊤ := ENNReal.ofReal_ne_top
    have hball : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
        (closedBall q h).indicator 1 (q + p.1 • unitVec p.2) = ENNReal.ofReal (2 * π) * X := by
      have := lintegral_polar_sector q hh0.le MeasurableSet.univ (a := fun _ => 0)
        measurable_const (m := ENNReal.ofReal (2 * π)) (fun ρ => by
          rw [univ_inter, Real.volume_Ioo]
          congr 1
          ring)
      rw [← this]
      refine lintegral_congr fun p => ?_
      simp
    have hvolB : volume (closedBall q h) = ENNReal.ofReal (2 * π) * X := by
      rw [← lintegral_indicator_one measurableSet_closedBall,
        lintegral_polar q (measurable_one.indicator measurableSet_closedBall), hball]
    have hsec := lintegral_polar_sector q hh0.le hD₀m
      (a := fun ρ => arccos (ρ / 2)) (continuous_arccos.measurable.comp
        (measurable_id.div_const 2)) (fun ρ => hD₀win _)
    have hAB : MeasurableSet (A ∩ closedBall q h) := hA.inter measurableSet_closedBall
    have hfA : Measurable fun p : ℝ × ℝ =>
        ENNReal.ofReal p.1 * (A ∩ closedBall q h).indicator 1 (q + p.1 • unitVec p.2) :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul
        ((measurable_one.indicator hAB).comp hΨ.measurable)
    have hineq : volume (A ∩ closedBall q h) + m * X ≤ ENNReal.ofReal (2 * π) * X := by
      rw [← lintegral_indicator_one hAB, lintegral_polar q (measurable_one.indicator hAB),
        ← hsec, ← hball, ← lintegral_add_left hfA]
      refine lintegral_mono_ae ?_
      filter_upwards [hnull, ae_restrict_mem polarCoord.open_target.measurableSet] with p hpN hpt
      have hρ : 0 < p.1 := hpt.1
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      set x := q + p.1 • unitVec p.2 with hx
      by_cases hxB : x ∈ closedBall q h
      · rw [indicator_of_mem hxB, Pi.one_apply, one_mul]
        have hρh : p.1 ≤ h := by
          have := mem_closedBall.1 hxB
          rwa [hx, dist_add_smul_unitVec, abs_of_pos hρ] at this
        by_cases hxA : x ∈ A
        · rw [indicator_of_mem (show x ∈ A ∩ closedBall q h from ⟨hxA, hxB⟩), Pi.one_apply]
          by_cases he : p.2 - arccos (p.1 / 2) ∈ D \ N
          · exfalso
            have hrep : q + unitVec (p.2 - arccos (p.1 / 2)) + unitVec (p.2 + arccos (p.1 / 2)) =
                x := by
              rw [add_assoc, unitVec_sub_add_arccos _ _ (by linarith) (by linarith)]
            have h0 := hden _ _ (hD₀d _ he) (sin_two_arccos_ne_zero hρ (by linarith) p.2)
            rw [hrep] at h0
            have h1 : Tendsto (fun r => volume (A ∩ closedBall x r) / volume (closedBall x r))
                (𝓝[>] 0) (𝓝 1) := by
              by_contra hne
              exact hpN (hNAsub fun himp => hne (himp hxA))
            exact zero_ne_one (tendsto_nhds_unique h0 h1)
          · rw [indicator_of_notMem he, add_zero]
        · rw [indicator_of_notMem (show x ∉ A ∩ closedBall q h from fun h' => hxA h'.1), zero_add]
          by_cases he : p.2 - arccos (p.1 / 2) ∈ D \ N
          · rw [indicator_of_mem he, Pi.one_apply]
          · rw [indicator_of_notMem he]
            exact zero_le
      · rw [indicator_of_notMem hxB, indicator_of_notMem
          (show x ∉ A ∩ closedBall q h from fun h' => hxB h'.2), zero_mul, add_zero]
    have hden0 : ENNReal.ofReal (2 * π) * X ≠ 0 :=
      mul_ne_zero (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity) hX0
    have hdentop : ENNReal.ofReal (2 * π) * X ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXtop
    rw [hvolB, ← ENNReal.mul_div_mul_right m (ENNReal.ofReal (2 * π)) hX0 hXtop,
      ← ENNReal.add_div, ← ENNReal.div_self hden0 hdentop]
    exact ENNReal.div_le_div_right hineq _
  -- the limit
  set κ := m / ENNReal.ofReal (2 * π) with hκ
  have hκ0 : κ ≠ 0 := ENNReal.div_ne_zero.2 ⟨hm0, ENNReal.ofReal_ne_top⟩
  have hlim : Tendsto (fun h => volume (A ∩ closedBall q h) / volume (closedBall q h) + κ)
      (𝓝[>] 0) (𝓝 (1 + κ)) := hq.add tendsto_const_nhds
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      volume (A ∩ closedBall q h) / volume (closedBall q h) + κ ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with h hh
    exact hkey h hh.1 hh.2
  exact absurd (le_of_tendsto hlim hev) (not_le.2 (ENNReal.lt_add_right ENNReal.one_ne_top hκ0))

/-- At a typical centre `q`, a measurable `2π`-periodic palette with assertion 2 of Lemma 5.2 for
the label `c q` omits `c q` at almost every angle. -/
theorem IsTypical.ae_not_mem_palette {k : ℕ} {c : Plane → Fin k} (hc : Measurable c) {q : Plane}
    (hq : IsTypical c q) {P : ℝ → Finset (Fin k)} (hPm : MeasurableSet {s | c q ∈ P s})
    (hper : Function.Periodic P (2 * π))
    (hPd : ∀ e v, Tendsto (fun h => volume ({s | c q ∈ P s} ∩ closedBall e h) /
          volume (closedBall e h)) (𝓝[>] 0) (𝓝 1) → sin (v - e) ≠ 0 →
        Tendsto (fun h => volume (c ⁻¹' {c q} ∩ closedBall (q + unitVec e + unitVec v) h) /
          volume (closedBall (q + unitVec e + unitVec v) h)) (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ s, c q ∉ P s :=
  measure_eq_zero_iff_ae_notMem.1 (volume_eq_zero_of_polar_density
    (hc (measurableSet_singleton _)) hq hPm (fun s => by
      change c q ∈ P (s + 2 * π) ↔ c q ∈ P s
      rw [hper s]) hPd)

/-- Satisfiability witness (regression guard, one fixed instance): the constant colouring with the
empty palette satisfies every hypothesis of `IsTypical.ae_not_mem_palette`. -/
theorem palette_not_mem_hyps_witness :
    Measurable (fun _ : Plane => (0 : Fin 1)) ∧ IsTypical (fun _ : Plane => (0 : Fin 1)) 0 ∧
      MeasurableSet {_s : ℝ | (0 : Fin 1) ∈ (∅ : Finset (Fin 1))} ∧
      Function.Periodic (fun _ : ℝ => (∅ : Finset (Fin 1))) (2 * π) ∧
      ∀ e v : ℝ, Tendsto (fun h => volume ({_s : ℝ | (0 : Fin 1) ∈ (∅ : Finset (Fin 1))} ∩
          closedBall e h) / volume (closedBall e h)) (𝓝[>] 0) (𝓝 1) → sin (v - e) ≠ 0 →
        Tendsto (fun h => volume ((fun _ : Plane => (0 : Fin 1)) ⁻¹' {0} ∩
          closedBall ((0 : Plane) + unitVec e + unitVec v) h) /
          volume (closedBall ((0 : Plane) + unitVec e + unitVec v) h)) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨measurable_const, ?_, by simp, fun _ => rfl, fun e v he _ => ?_⟩
  · unfold IsTypical
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [preimage_const_of_mem (mem_singleton _), univ_inter,
      ENNReal.div_self (measure_closedBall_pos _ _ hr).ne' measure_closedBall_lt_top.ne]
  · have h0 : Tendsto (fun h => volume ({_s : ℝ | (0 : Fin 1) ∈ (∅ : Finset (Fin 1))} ∩
        closedBall e h) / volume (closedBall e h)) (𝓝[>] 0) (𝓝 0) := by
      simp
    exact absurd (tendsto_nhds_unique h0 he) zero_ne_one

end HadwigerNelsonSeven

import HadwigerNelsonSeven.PairExclusion
import HadwigerNelsonSeven.PairDensity
import HadwigerNelsonSeven.TracePaletteMap

set_option autoImplicit false

/-!
# Assertion 2 of Lemma 5.2: zero density of a colour class off its palette

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Lemma 5.2, assertion 2:

> If e is an angular density-one point of Dx,i = {e′ : i ∈ Px (e′)}, then for each v nonparallel
> to e, the spatial density of Ai at x + e + v is zero.

and its proof:

> Next fix an angular density-one point e of Dx,i and any nonparallel direction v. The map
> (e′, v′) ↦ x + e′ + v′ is a smooth local diffeomorphism near (e, v). Choose real angular
> coordinates near e, v and an inverse branch on a plane neighborhood of x + e + v. For small h, the
> inverse image under this branch of B(x + e + v, h) lies in a product of angular intervals of
> length O(h) about e, v, and its change-of-variables factors are bounded. On this branch, (5.2)
> implies that a point of Ai has first coordinate outside Dx,i, apart from a spatial null set.
> Therefore |Ai ∩ B(x + e + v, h)| ≤ Ch |[e − Ch, e + Ch] \ Dx,i| = o(h²).

Here the inverse branch is the local inverse of mathlib's inverse function theorem
(`exists_pairMap_local_inverse`), with the linear radius from the derivative of the inverse.
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Topology Real Metric
open scoped ENNReal

/-- The pair map is smooth. -/
theorem contDiff_pairMap (y : Plane) (r : ℝ) : ContDiff ℝ 1 (pairMap y r) := by
  have hf : pairMap y r = fun x : Fin 2 → ℝ =>
      ![y 0 + r * cos (x 0) + cos (x 1), y 1 + r * sin (x 0) + sin (x 1)] :=
    funext (pairMap_apply y r)
  rw [hf, contDiff_pi]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    fun_prop
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    fun_prop

/-- **X0a.** A local inverse of the pair map at a nonparallel angle pair, with a linear radius:
small balls about the image point are images of angle boxes of comparable size, on a set where the
pair map is injective. -/
theorem exists_pairMap_local_inverse (y : Plane) {a : Fin 2 → ℝ} (ha : sin (a 1 - a 0) ≠ 0) :
    ∃ U : Set (Fin 2 → ℝ), IsOpen U ∧ a ∈ U ∧ Set.InjOn (pairMap y 1) U ∧
      ∃ K : ℝ, 0 < K ∧ ∃ h0 : ℝ, 0 < h0 ∧ ∀ h : ℝ, 0 < h → h ≤ h0 →
        closedBall (pairMap y 1 a) h ⊆ pairMap y 1 '' (U ∩ closedBall a (K * h)) := by
  have hdet : (pairMapDeriv 1 a).det ≠ 0 := by
    rw [pairMapDeriv_det, one_mul]
    exact ha
  set E := (pairMapDeriv 1 a).toContinuousLinearEquivOfDetNeZero hdet
  have hs : HasStrictFDerivAt (pairMap y 1) (E : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) a := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (contDiff_pairMap y 1).contDiffAt.hasStrictFDerivAt' (hasFDerivAt_pairMap y 1 a)
      one_ne_zero
  set g := hs.localInverse (pairMap y 1) E a
  obtain ⟨U, hUl, hUo, haU⟩ := _root_.eventually_nhds_iff.1 hs.eventually_left_inverse
  have hinj : Set.InjOn (pairMap y 1) U := fun z1 h1 z2 h2 h12 => by
    rw [← hUl z1 h1, ← hUl z2 h2, h12]
  obtain ⟨C, hC, hCw⟩ := hs.to_localInverse.hasFDerivAt.isBigO_sub.exists_pos
  have hev : ∀ᶠ w in 𝓝 (pairMap y 1 a), pairMap y 1 (g w) = w ∧ g w ∈ U ∧
      ‖g w - a‖ ≤ C * ‖w - pairMap y 1 a‖ := by
    filter_upwards [hs.eventually_right_inverse, hs.localInverse_tendsto (hUo.mem_nhds haU),
      hCw.bound] with w h1 h2 h3
    refine ⟨h1, h2, ?_⟩
    rw [hs.localInverse_apply_image] at h3
    exact h3
  obtain ⟨ε, hε, hεw⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨U, hUo, haU, hinj, C, hC, ε / 2, half_pos hε, fun h _ hh0 w hw => ?_⟩
  have hw' : dist w (pairMap y 1 a) < ε := lt_of_le_of_lt (mem_closedBall.1 hw) (by linarith)
  obtain ⟨h1, h2, h3⟩ := hεw hw'
  refine ⟨g w, ⟨h2, ?_⟩, h1⟩
  rw [mem_closedBall, dist_eq_norm]
  calc ‖g w - a‖ ≤ C * ‖w - pairMap y 1 a‖ := h3
    _ ≤ C * h := by
      gcongr
      rw [← dist_eq_norm]
      exact mem_closedBall.1 hw

/-- The coordinates of a Euclidean closed ball lie in the sup-metric closed ball of the same
radius. -/
theorem toLp_preimage_closedBall_subset (p : Plane) {h : ℝ} (hh : 0 ≤ h) :
    WithLp.toLp 2 ⁻¹' closedBall p h ⊆ closedBall (WithLp.ofLp p) h := by
  intro z hz
  rw [Set.mem_preimage, mem_closedBall] at hz
  rw [mem_closedBall, dist_pi_le_iff hh]
  intro i
  have := PiLp.dist_apply_le (WithLp.toLp 2 z) p i
  simpa using this.trans hz

/-- The area bound on an injective branch: a set of the plane met by the image of a branch has
measure at most that of any measurable set of angle pairs that contains, up to a null set, every
branch point mapped into it (the Jacobian `|sin (v - e)|` is at most one). -/
theorem volume_inter_image_le {y : Plane} {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S)
    (hinj : Set.InjOn (pairMap y 1) S) {A' T : Set (Fin 2 → ℝ)} (hA' : MeasurableSet A')
    (hT : MeasurableSet T) (hae : ∀ᵐ z, z ∈ S → pairMap y 1 z ∈ A' → z ∈ T) :
    volume (A' ∩ pairMap y 1 '' S) ≤ volume T := by
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun z _ => (hasFDerivAt_pairMap y 1 z).hasFDerivWithinAt) hinj (A'.indicator 1)
  simp_rw [pairMapDeriv_det, one_mul] at hcov
  calc volume (A' ∩ pairMap y 1 '' S)
      = ∫⁻ z in pairMap y 1 '' S, A'.indicator 1 z := by
        rw [lintegral_indicator_one hA', Measure.restrict_apply hA']
    _ = ∫⁻ z in S, ENNReal.ofReal |sin (z 1 - z 0)| * A'.indicator 1 (pairMap y 1 z) := hcov
    _ ≤ ∫⁻ z in S, T.indicator 1 z := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hS] with z hz hzS
        by_cases hA : pairMap y 1 z ∈ A'
        · rw [Set.indicator_of_mem hA, Set.indicator_of_mem (hz hzS hA), Pi.one_apply, mul_one,
            Pi.one_apply]
          exact ENNReal.ofReal_le_one.2 (abs_sin_le_one _)
        · rw [Set.indicator_of_notMem hA, mul_zero]
          exact zero_le
    _ ≤ ∫⁻ z, T.indicator 1 z := setLIntegral_le_lintegral _ _
    _ = volume T := lintegral_indicator_one hT

/-- Volume of a coordinate box of angle pairs. -/
theorem volume_coord_box {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    volume {z : Fin 2 → ℝ | z 0 ∈ s ∧ z 1 ∈ t} = volume s * volume t := by
  have h := (volume_preserving_finTwoArrow ℝ).measure_preimage (s := s ×ˢ t)
    (hs.prod ht).nullMeasurableSet
  rw [Measure.volume_eq_prod, Measure.prod_prod] at h
  exact h

/-- **X0b** (the core of assertion 2 of Lemma 5.2): if, for almost every angle pair, a first angle
in `D` sends `y + e + v` outside `A`, then at
every density-one point `e` of `D` and every `v` nonparallel to
`e`, the set `A` has density zero at `y + e + v`. -/
theorem density_zero_of_ae_pair_exclusion {A : Set Plane} (hA : MeasurableSet A) (y : Plane)
    {D : Set ℝ} (hD : MeasurableSet D)
    (H : ∀ᵐ p : ℝ × ℝ, p.1 ∈ D → y + unitVec p.1 + unitVec p.2 ∉ A) {e v : ℝ}
    (he : Tendsto (fun h => volume (D ∩ closedBall e h) / volume (closedBall e h)) (𝓝[>] 0)
      (𝓝 1))
    (hv : sin (v - e) ≠ 0) :
    Tendsto (fun h => volume (A ∩ closedBall (y + unitVec e + unitVec v) h) /
      volume (closedBall (y + unitVec e + unitVec v) h)) (𝓝[>] 0) (𝓝 0) := by
  set a : Fin 2 → ℝ := ![e, v] with ha_def
  have ha : sin (a 1 - a 0) ≠ 0 := by simpa [a] using hv
  obtain ⟨U, hUo, -, hinj, K, hK, h0, hh0, hball⟩ := exists_pairMap_local_inverse y ha
  set P := y + unitVec e + unitVec v with hP_def
  have hfa : pairMap y 1 a = WithLp.ofLp P := by simp [pairMap, a, P]
  have hvp := PiLp.volume_preserving_toLp (Fin 2)
  set A' : Set (Fin 2 → ℝ) := WithLp.toLp 2 ⁻¹' A with hA'_def
  have hA' : MeasurableSet A' := hA.preimage hvp.measurable
  have H' : ∀ᵐ z : Fin 2 → ℝ, z 0 ∈ D → pairMap y 1 z ∉ A' := by
    have := (volume_preserving_finTwoArrow ℝ).quasiMeasurePreserving.ae H
    filter_upwards [this] with z hz
    simpa [A', pairMap, MeasurableEquiv.finTwoArrow] using hz
  set V1 : ℝ≥0∞ := volume (closedBall (0 : Plane) 1)
  have hV0 : V1 ≠ 0 := (measure_closedBall_pos volume (0 : Plane) one_pos).ne'
  have hVt : V1 ≠ ∞ := measure_closedBall_lt_top.ne
  set c0 : ℝ≥0∞ := ENNReal.ofReal (4 * K ^ 2) * V1⁻¹ with hc0_def
  have hc0 : c0 ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hV0)
  have hbound : ∀ h, 0 < h → h ≤ h0 →
      volume (A ∩ closedBall P h) / volume (closedBall P h) ≤
        c0 * (1 - volume (D ∩ closedBall e (K * h)) / volume (closedBall e (K * h))) := by
    intro h hh hhh
    have hρ : 0 < K * h := mul_pos hK hh
    have hS : MeasurableSet (U ∩ closedBall a (K * h)) :=
      hUo.measurableSet.inter measurableSet_closedBall
    have hT : MeasurableSet {z : Fin 2 → ℝ | z 0 ∈ closedBall e (K * h) \ D ∧
        z 1 ∈ closedBall v (K * h)} :=
      ((measurableSet_closedBall.diff hD).preimage (measurable_pi_apply 0)).inter
        (measurableSet_closedBall.preimage (measurable_pi_apply 1))
    have hae : ∀ᵐ z, z ∈ U ∩ closedBall a (K * h) → pairMap y 1 z ∈ A' →
        z ∈ {z : Fin 2 → ℝ | z 0 ∈ closedBall e (K * h) \ D ∧ z 1 ∈ closedBall v (K * h)} := by
      filter_upwards [H'] with z hz hzS hzA
      have hzb := mem_closedBall.1 hzS.2
      rw [dist_pi_le_iff hρ.le] at hzb
      refine ⟨⟨?_, fun hzD => hz hzD hzA⟩, ?_⟩
      · simpa [a] using hzb 0
      · simpa [a] using hzb 1
    have h1 : volume (A ∩ closedBall P h) ≤
        volume (A' ∩ pairMap y 1 '' (U ∩ closedBall a (K * h))) := by
      rw [← hvp.measure_preimage (hA.inter measurableSet_closedBall).nullMeasurableSet]
      refine measure_mono fun z hz => ⟨hz.1, hball h hh hhh ?_⟩
      rw [hfa]
      exact toLp_preimage_closedBall_subset P hh.le hz.2
    have h2 := volume_inter_image_le hS (hinj.mono Set.inter_subset_left) hA' hT hae
    rw [volume_coord_box (measurableSet_closedBall.diff hD) measurableSet_closedBall,
      Real.volume_closedBall] at h2
    have hcb : volume (closedBall e (K * h)) = ENNReal.ofReal (2 * (K * h)) :=
      Real.volume_closedBall e (K * h)
    have hcb0 : volume (closedBall e (K * h)) ≠ 0 := by
      rw [hcb]
      simpa using hρ
    have hcbt : volume (closedBall e (K * h)) ≠ ∞ := by
      rw [hcb]
      exact ENNReal.ofReal_ne_top
    have hDt : volume (D ∩ closedBall e (K * h)) ≠ ∞ :=
      ne_top_of_le_ne_top hcbt (measure_mono Set.inter_subset_right)
    have h4 : volume (closedBall e (K * h) \ D) ≤
        volume (closedBall e (K * h)) *
          (1 - volume (D ∩ closedBall e (K * h)) / volume (closedBall e (K * h))) := by
      rw [ENNReal.mul_sub (fun _ _ => hcbt), mul_one, ENNReal.mul_div_cancel hcb0 hcbt]
      have hadd := measure_sdiff_add_inter (μ := volume) (closedBall e (K * h)) hD
      rw [Set.inter_comm] at hadd
      exact (ENNReal.eq_sub_of_add_eq hDt hadd).le
    have hPv : volume (closedBall P h) = ENNReal.ofReal (h ^ 2) * V1 := by
      rw [Measure.addHaar_closedBall' volume P hh.le, finrank_euclideanSpace_fin]
    rw [hPv]
    apply ENNReal.div_le_of_le_mul
    have e1 : ENNReal.ofReal (2 * (K * h)) * ENNReal.ofReal (2 * (K * h)) =
        ENNReal.ofReal (4 * K ^ 2) * ENNReal.ofReal (h ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    have e2 : V1⁻¹ * V1 = 1 := ENNReal.inv_mul_cancel hV0 hVt
    set w := 1 - volume (D ∩ closedBall e (K * h)) / volume (closedBall e (K * h))
    calc volume (A ∩ closedBall P h)
        ≤ volume (closedBall e (K * h) \ D) * ENNReal.ofReal (2 * (K * h)) := h1.trans h2
      _ ≤ volume (closedBall e (K * h)) * w * ENNReal.ofReal (2 * (K * h)) := by gcongr
      _ = (ENNReal.ofReal (2 * (K * h)) * ENNReal.ofReal (2 * (K * h))) * w := by
        rw [hcb]
        ring
      _ = ENNReal.ofReal (4 * K ^ 2) * ENNReal.ofReal (h ^ 2) * w * (V1⁻¹ * V1) := by
        rw [e1, e2, mul_one]
      _ = c0 * w * (ENNReal.ofReal (h ^ 2) * V1) := by
        rw [hc0_def]
        ring
  have hK' : Tendsto (fun h => K * h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := ((continuous_const_mul K).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with h hh using mul_pos hK hh
  have hlim : Tendsto (fun h => c0 *
      (1 - volume (D ∩ closedBall e (K * h)) / volume (closedBall e (K * h)))) (𝓝[>] 0)
      (𝓝 0) := by
    have h1 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) (he.comp hK')
      (Or.inl ENNReal.one_ne_top)
    rw [tsub_self] at h1
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr hc0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioc_mem_nhdsGT hh0] with h hh using hbound h hh.1 hh.2

/-- Satisfiability witness of the hypotheses of `density_zero_of_ae_pair_exclusion`
(regression guard): `A = ∅`, `D = univ`, `e = 0`, `v = π / 2`. -/
theorem density_zero_hyps_witness :
    MeasurableSet (∅ : Set Plane) ∧ MeasurableSet (Set.univ : Set ℝ) ∧
      (∀ᵐ p : ℝ × ℝ, p.1 ∈ (Set.univ : Set ℝ) →
        (0 : Plane) + unitVec p.1 + unitVec p.2 ∉ (∅ : Set Plane)) ∧
      Tendsto (fun h => volume ((Set.univ : Set ℝ) ∩ closedBall 0 h) /
        volume (closedBall (0 : ℝ) h)) (𝓝[>] 0) (𝓝 1) ∧ sin (π / 2 - 0) ≠ 0 := by
  refine ⟨MeasurableSet.empty, MeasurableSet.univ, Eventually.of_forall fun _ _ h => h, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [Set.univ_inter, ENNReal.div_self]
    · rw [Real.volume_closedBall]
      simpa using (Set.mem_Ioi.1 hh)
    · rw [Real.volume_closedBall]
      exact ENNReal.ofReal_ne_top
  · rw [sub_zero, sin_pi_div_two]
    exact one_ne_zero

/-- **X0c**: the `2π`-periodic palette at a centre, and for every label a countable family of trace
supports whose union is the palette set. -/
theorem exists_periodic_palette_countable {k : ℕ} {c : Plane → Fin k} (hc : Measurable c)
    (x : Plane) :
    ∃ P : ℝ → Finset (Fin k), (∀ i, MeasurableSet {s | i ∈ P s}) ∧
      Function.Periodic P (2 * π) ∧
      (∀ bl ∈ traceSet angleMeasure hc x, ∀ᵐ s, ∀ i,
        0 < bl (toIocMod two_pi_pos 0 s) i → i ∈ P s) ∧
      (∀ᵐ s, (P s).Nonempty) ∧
      ∀ i, ∃ G : Set (Set ℝ), G.Countable ∧
        (∀ S ∈ G, ∃ bl ∈ traceSet angleMeasure hc x, S = {s | 0 < bl s i}) ∧
        ∀ s, i ∈ P s ↔ ∃ S ∈ G, toIocMod two_pi_pos 0 s ∈ S := by
  classical
  have hF : ∀ i : Fin k, ∀ S ∈ {S : Set ℝ | ∃ bl ∈ traceSet angleMeasure hc x,
      S = {s | 0 < bl s i}}, MeasurableSet S := by
    rintro i S ⟨bl, -, rfl⟩
    exact measurableSet_pos_coord bl i
  choose G hGF hGc hGn using fun i => exists_countable_essUnion angleMeasure _ (hF i)
  set P0 : ℝ → Finset (Fin k) := fun s => Finset.univ.filter fun i => s ∈ ⋃₀ G i with hP0
  have hm0 : ∀ i, MeasurableSet {s | i ∈ P0 s} := fun i => by
    simp only [P0, Finset.mem_filter, Finset.mem_univ, true_and]
    exact MeasurableSet.sUnion (hGc i) fun S hS => hF i S (hGF i hS)
  have hcov0 : ∀ bl ∈ traceSet angleMeasure hc x, ∀ᵐ s ∂angleMeasure, ∀ i,
      0 < bl s i → i ∈ P0 s := by
    intro bl hbl
    refine ae_all_iff.2 fun i => ae_iff.2 (measure_mono_null (fun s hs => ?_)
      (hGn i _ ⟨bl, hbl, rfl⟩))
    have hs' : ¬ (0 < bl s i → i ∈ P0 s) := hs
    rw [Classical.not_imp] at hs'
    exact ⟨hs'.1, fun h => hs'.2 (by simpa [P0] using h)⟩
  have hne0 : ∀ᵐ s ∂angleMeasure, (P0 s).Nonempty := by
    obtain ⟨bl, hbl⟩ := traceSet_nonempty angleMeasure hc x
    filter_upwards [simplex_of_mem_traceSet angleMeasure hc hbl, hcov0 bl hbl] with s hs hc'
    have hex : ∃ i, 0 < bl s i := by
      by_contra hne
      simp only [not_exists, not_lt] at hne
      have : ∑ i, bl s i ≤ 0 := Finset.sum_nonpos fun i _ => hne i
      linarith [hs.2]
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, hc' i hi⟩
  refine ⟨fun s => P0 (toIocMod two_pi_pos 0 s), fun i => measurable_toIocMod_two_pi (hm0 i),
    fun s => by simp only [toIocMod_periodic two_pi_pos 0 s],
    fun bl hbl => ae_comp_toIocMod (hcov0 bl hbl), ae_comp_toIocMod hne0,
    fun i => ⟨G i, hGc i, fun S hS => hGF i hS, fun s => ?_⟩⟩
  simp only [P0, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sUnion]

/-- A property of almost every angle pair of `(0, 2π]²` holds, at the reduced angles, for almost
every pair of real numbers. -/
theorem ae_prod_comp_toIocMod {p : ℝ × ℝ → Prop}
    (h : ∀ᵐ q ∂(angleMeasure.prod angleMeasure), p q) :
    ∀ᵐ q : ℝ × ℝ, p (toIocMod two_pi_pos 0 q.1, toIocMod two_pi_pos 0 q.2) := by
  rw [angleMeasure, Measure.prod_restrict,
    ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc), ← Measure.volume_eq_prod,
    ae_iff] at h
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_iUnion_null fun m : ℤ × ℤ =>
    (measure_preimage_add_right (volume : Measure (ℝ × ℝ))
      ((m.1 • (2 * π), m.2 • (2 * π)) : ℝ × ℝ) _).trans h)
  intro q hq
  refine Set.mem_iUnion.2 ⟨(-toIocDiv two_pi_pos 0 q.1, -toIocDiv two_pi_pos 0 q.2), ?_⟩
  have he1 : q.1 + (-toIocDiv two_pi_pos 0 q.1) • (2 * π) = toIocMod two_pi_pos 0 q.1 := by
    rw [neg_zsmul, ← sub_eq_add_neg, self_sub_toIocDiv_zsmul]
  have he2 : q.2 + (-toIocDiv two_pi_pos 0 q.2) • (2 * π) = toIocMod two_pi_pos 0 q.2 := by
    rw [neg_zsmul, ← sub_eq_add_neg, self_sub_toIocDiv_zsmul]
  have hm1 := toIocMod_mem_Ioc two_pi_pos 0 q.1
  have hm2 := toIocMod_mem_Ioc two_pi_pos 0 q.2
  rw [zero_add] at hm1 hm2
  have hq' : q + ((-toIocDiv two_pi_pos 0 q.1) • (2 * π), (-toIocDiv two_pi_pos 0 q.2) • (2 * π))
      = (toIocMod two_pi_pos 0 q.1, toIocMod two_pi_pos 0 q.2) :=
    Prod.ext (by simpa using he1) (by simpa using he2)
  change ¬ (q + ((-toIocDiv two_pi_pos 0 q.1) • (2 * π), (-toIocDiv two_pi_pos 0 q.2) • (2 * π))
    ∈ Set.Ioc 0 (2 * π) ×ˢ Set.Ioc 0 (2 * π) →
      p (q + ((-toIocDiv two_pi_pos 0 q.1) • (2 * π), (-toIocDiv two_pi_pos 0 q.2) • (2 * π))))
  rw [hq']
  exact fun hcontra => hq (hcontra ⟨hm1, hm2⟩)

/-- `unitVec` at the reduced angle. -/
theorem unitVec_toIocMod (t : ℝ) : unitVec (toIocMod two_pi_pos 0 t) = unitVec t := by
  rw [← self_sub_toIocDiv_zsmul, zsmul_eq_mul, unitVec, unitVec, Real.cos_sub_int_mul_two_pi,
    Real.sin_sub_int_mul_two_pi]

/-- **X0c** ((5.2) for the palette on the whole line): for a palette set generated by a countable
family of trace supports, almost every angle pair with first angle in the palette set of `i`
sends `x + e + v` outside the colour class of `i`. -/
theorem IsWeakMeasurableColouring.ae_palette_pair_exclusion {k : ℕ} {c : Plane → Fin k}
    (hw : IsWeakMeasurableColouring c) (hc : Measurable c) {x : Plane} {P : ℝ → Finset (Fin k)}
    {i : Fin k} {G : Set (Set ℝ)} (hG : G.Countable)
    (hGt : ∀ S ∈ G, ∃ bl ∈ traceSet angleMeasure hc x, S = {s | 0 < bl s i})
    (hP : ∀ s, i ∈ P s ↔ ∃ S ∈ G, toIocMod two_pi_pos 0 s ∈ S) :
    ∀ᵐ p : ℝ × ℝ, i ∈ P p.1 → c (x + unitVec p.1 + unitVec p.2) ≠ i := by
  have hbox : ∀ᵐ q ∂(angleMeasure.prod angleMeasure), ∀ S ∈ G,
      q.1 ∈ S → c (x + unitVec q.1 + unitVec q.2) ≠ i := by
    refine (ae_ball_iff hG).2 fun S hS => ?_
    obtain ⟨bl, hbl, rfl⟩ := hGt S hS
    filter_upwards [hw.ae_trace_mul_classIndicator_pair hc hbl i] with q hq hq1 hci
    rw [classIndicator, if_pos hci, ENNReal.toReal_one, mul_one] at hq
    exact hq1.ne' hq
  filter_upwards [ae_prod_comp_toIocMod hbox] with q hq hi
  obtain ⟨S, hS, hqS⟩ := (hP q.1).1 hi
  have h := hq S hS hqS
  rwa [unitVec_toIocMod, unitVec_toIocMod] at h

/-- **X0d.** At every centre of a weak measurable colouring there is a periodic palette, generated
by countably many trace supports, such that (5.2) holds on the whole line and, at every density-one
point `e` of the palette set of `i` and every `v` nonparallel to `e`, the colour class of `i` has
spatial density zero at `x + e + v`. -/
theorem IsWeakMeasurableColouring.exists_palette_density_zero {k : ℕ} {c : Plane → Fin k}
    (hw : IsWeakMeasurableColouring c) (hc : Measurable c) (x : Plane) :
    ∃ P : ℝ → Finset (Fin k), (∀ i, MeasurableSet {s | i ∈ P s}) ∧
      Function.Periodic P (2 * π) ∧
      (∀ bl ∈ traceSet angleMeasure hc x, ∀ᵐ s, ∀ i,
        0 < bl (toIocMod two_pi_pos 0 s) i → i ∈ P s) ∧
      (∀ᵐ s, (P s).Nonempty) ∧
      (∀ i, ∃ G : Set (Set ℝ), G.Countable ∧
        (∀ S ∈ G, ∃ bl ∈ traceSet angleMeasure hc x, S = {s | 0 < bl s i}) ∧
        ∀ s, i ∈ P s ↔ ∃ S ∈ G, toIocMod two_pi_pos 0 s ∈ S) ∧
      (∀ i, ∀ᵐ p : ℝ × ℝ, i ∈ P p.1 → c (x + unitVec p.1 + unitVec p.2) ≠ i) ∧
      ∀ i e v, Tendsto (fun h => volume ({s | i ∈ P s} ∩ closedBall e h) /
          volume (closedBall e h)) (𝓝[>] 0) (𝓝 1) → sin (v - e) ≠ 0 →
        Tendsto (fun h => volume (c ⁻¹' {i} ∩ closedBall (x + unitVec e + unitVec v) h) /
          volume (closedBall (x + unitVec e + unitVec v) h)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨P, hm, hper, hcov, hne, hgen⟩ := exists_periodic_palette_countable hc x
  have hex : ∀ i, ∀ᵐ p : ℝ × ℝ, i ∈ P p.1 → c (x + unitVec p.1 + unitVec p.2) ≠ i := by
    intro i
    obtain ⟨G, hG, hGt, hP⟩ := hgen i
    exact hw.ae_palette_pair_exclusion hc hG hGt hP
  refine ⟨P, hm, hper, hcov, hne, hgen, hex, fun i e v he hv => ?_⟩
  exact density_zero_of_ae_pair_exclusion (hc (measurableSet_singleton i)) x (hm i) (hex i) he hv

theorem exists_density_point_of_ae_nonempty {k : ℕ} {P : ℝ → Finset (Fin k)}
    (hne : ∀ᵐ s, (P s).Nonempty) :
    ∃ i e, Tendsto (fun h => volume ({s | i ∈ P s} ∩ closedBall e h) /
      volume (closedBall e h)) (𝓝[>] 0) (𝓝 1) := by
  have hex : ∃ i, volume {s | i ∈ P s} ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : volume (⋃ i, {s | i ∈ P s}) = 0 := measure_iUnion_null hall
    have hnot : ∀ᵐ s : ℝ, s ∉ ⋃ i, {s | i ∈ P s} := measure_eq_zero_iff_ae_notMem.1 h0
    have hbot : ∀ᵐ _s : ℝ, False := by
      filter_upwards [hnot, hne] with s hs hn
      obtain ⟨i, hi⟩ := hn
      exact hs (Set.mem_iUnion.2 ⟨i, hi⟩)
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at hbot
    exact (NeZero.ne (volume : Measure ℝ)) hbot
  obtain ⟨i, hi⟩ := hex
  have hd := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) {s | i ∈ P s}
  have : (ae (volume.restrict {s | i ∈ P s})).NeBot :=
    ae_neBot.2 (by rwa [Ne, Measure.restrict_eq_zero])
  obtain ⟨e, he⟩ := hd.exists
  exact ⟨i, e, he⟩

end HadwigerNelsonSeven

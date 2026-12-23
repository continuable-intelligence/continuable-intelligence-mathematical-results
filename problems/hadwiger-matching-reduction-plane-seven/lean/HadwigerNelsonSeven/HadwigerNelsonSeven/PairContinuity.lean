import HadwigerNelsonSeven.PairDensity

set_option autoImplicit false

/-!
# Strong convergence (5.5) of the second factor

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), proof of Lemma 5.2:

> We need the following strong convergence for the second factor:
> ai (yn + rn e + v) −→ ai ( x + e + v) in L1 (S × S). (5.5)
> [...] For δ > 0, discard the angular pairs with |sin(arg v − arg e)| ≤ δ. Their measure tends to
> zero with δ. [...] Approximate ai on a compact neighborhood of those images by a continuous
> function taking values in [0, 1], in plane L1. The density bounds control its composition errors
> uniformly. For the continuous approximant the compositions converge uniformly, since yn → x and
> rn → 1. First making the approximation error small, then letting n → ∞, and finally letting
> δ ↓ 0, proves (5.5).

The proof is split as the source splits it. The density bound of `PairDensity` controls the
composition errors in the Jacobian-weighted norm (`tendsto_lintegral_sin_mul_edist_pair`); the cut
at `δ` is taken once, by `tendsto_lintegral_of_weighted` (a bounded sequence whose weighted
integrals tend to zero, with a weight vanishing only on a null set); the colouring form follows
through `angle_prod_pair_null` (`tendsto_lintegral_classIndicator_pair`).
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Topology Real
open scoped ENNReal

/-- The cut at `δ`: on a finite measure space, a sequence bounded by two whose integrals against a
weight `w` tend to zero has integrals tending to zero, when `w` vanishes only on a null set. -/
theorem tendsto_lintegral_of_weighted {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {w : α → ℝ≥0∞} (hw : Measurable w) (hw0 : μ {a | w a = 0} = 0)
    {h : ℕ → α → ℝ≥0∞} (hh : ∀ n a, h n a ≤ 2)
    (hlim : Tendsto (fun n => ∫⁻ a, w a * h n a ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ a, h n a ∂μ) atTop (𝓝 0) := by
  set s : ℕ → Set α := fun m => {a | w a ≤ ((m : ℝ≥0∞) + 1)⁻¹}
  have hsm : ∀ m, MeasurableSet (s m) := fun m => measurableSet_le hw measurable_const
  have hanti : Antitone s := by
    intro m m' hmm' a ha
    exact ha.trans (ENNReal.inv_le_inv.2 (by gcongr))
  have hinter : (⋂ m, s m) = {a | w a = 0} := by
    ext a
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, s]
    constructor
    · intro ha
      by_contra hne
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
      exact absurd ((ha n).trans (ENNReal.inv_le_inv.2 le_self_add)) (not_le.2 hn)
    · intro ha m
      rw [ha]
      exact zero_le
  have hs0 : Tendsto (fun m => μ (s m)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := μ) (fun m => (hsm m).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rwa [hinter, hw0] at this
  rw [ENNReal.tendsto_atTop_zero] at hs0 hlim ⊢
  intro ε hε
  have hε2 : ε / 2 ≠ 0 := (ENNReal.div_pos_iff.2 ⟨hε.ne', ENNReal.ofNat_ne_top⟩).ne'
  obtain ⟨m, hm⟩ := hs0 (ε / 2 / 2) (ENNReal.div_pos_iff.2 ⟨hε2, ENNReal.ofNat_ne_top⟩)
  have hm1 : ((m : ℝ≥0∞) + 1) ≠ ∞ := by simp
  have hm0 : ((m : ℝ≥0∞) + 1) ≠ 0 := by simp
  obtain ⟨N, hN⟩ := hlim (ε / 2 / ((m : ℝ≥0∞) + 1)) (ENNReal.div_pos_iff.2 ⟨hε2, hm1⟩)
  refine ⟨N, fun n hn => ?_⟩
  have hpt : ∀ a, h n a ≤ (s m).indicator (fun _ => (2 : ℝ≥0∞)) a +
      ((m : ℝ≥0∞) + 1) * (w a * h n a) := by
    intro a
    by_cases ha : a ∈ s m
    · rw [Set.indicator_of_mem ha]
      exact (hh n a).trans le_self_add
    · rw [Set.indicator_of_notMem ha, zero_add]
      have hlt : ((m : ℝ≥0∞) + 1)⁻¹ < w a := not_le.1 ha
      have h1 : 1 ≤ ((m : ℝ≥0∞) + 1) * w a :=
        calc (1 : ℝ≥0∞) = ((m : ℝ≥0∞) + 1) * ((m : ℝ≥0∞) + 1)⁻¹ :=
              (ENNReal.mul_inv_cancel hm0 hm1).symm
          _ ≤ ((m : ℝ≥0∞) + 1) * w a := by gcongr
      calc h n a = 1 * h n a := (one_mul _).symm
        _ ≤ ((m : ℝ≥0∞) + 1) * w a * h n a := by gcongr
        _ = ((m : ℝ≥0∞) + 1) * (w a * h n a) := mul_assoc _ _ _
  calc ∫⁻ a, h n a ∂μ ≤ ∫⁻ a, ((s m).indicator (fun _ => (2 : ℝ≥0∞)) a +
        ((m : ℝ≥0∞) + 1) * (w a * h n a)) ∂μ := lintegral_mono hpt
    _ = 2 * μ (s m) + ((m : ℝ≥0∞) + 1) * ∫⁻ a, w a * h n a ∂μ := by
        rw [lintegral_add_left (measurable_const.indicator (hsm m)),
          lintegral_indicator_const (hsm m), lintegral_const_mul' _ _ hm1]
    _ ≤ 2 * (ε / 2 / 2) + ((m : ℝ≥0∞) + 1) * (ε / 2 / ((m : ℝ≥0∞) + 1)) := by
        gcongr
        · exact hm m le_rfl
        · exact hN n hn
    _ ≤ ε / 2 + ε / 2 := add_le_add ENNReal.mul_div_le ENNReal.mul_div_le
    _ = ε := ENNReal.add_halves ε

theorem norm_unitVec (t : ℝ) : ‖unitVec t‖ = 1 := by
  have h := dist_add_unitVec 0 t
  rwa [zero_add, dist_zero_left] at h

/-- (5.5) with the Jacobian weight, for a measurable function bounded by one: the composition
errors are controlled by the density bound `lintegral_angle_prod_pair_le`, the continuous
approximant converges uniformly. -/
theorem tendsto_lintegral_sin_mul_edist_pair {f : Plane → ℝ} (hf : Measurable f)
    (hf1 : ∀ z, |f z| ≤ 1) {x : Plane} {y : ℕ → Plane} {r : ℕ → ℝ}
    (hy : Tendsto y atTop (𝓝 x)) (hr : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n => ∫⁻ p, ENNReal.ofReal |sin (p.2 - p.1)| *
      edist (f (y n + r n • unitVec p.1 + unitVec p.2)) (f (x + unitVec p.1 + unitVec p.2))
      ∂(angleMeasure.prod angleMeasure)) atTop (𝓝 0) := by
  set K : Set Plane := Metric.closedBall x 4
  have hKm : MeasurableSet K := measurableSet_closedBall
  set fK : Plane → ℝ := K.indicator f
  have hfKm : Measurable fK := hf.indicator hKm
  have hfK : Integrable fK volume := by
    refine IntegrableOn.integrable_indicator ?_ hKm
    exact Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne)
      hf.aestronglyMeasurable (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hf1 z)
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨e, -, he0, heε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have he : 0 < e := ENNReal.ofReal_pos.1 he0
  obtain ⟨φ, hφs, hφA, hφc, -⟩ := hfK.exists_hasCompactSupport_lintegral_sub_le
    (ε := ENNReal.ofReal (e / 12)) (by simp [he])
  set g : Plane → ℝ≥0∞ := fun z => edist (fK z) (φ z)
  have hgm : Measurable g := hfKm.edist hφc.measurable
  have hgA : ∫⁻ z, g z ≤ ENNReal.ofReal (e / 12) := by
    simpa only [g, edist_eq_enorm_sub] using hφA
  set M : ℝ := ((angleMeasure.prod angleMeasure) Set.univ).toReal
  have hM : (angleMeasure.prod angleMeasure) Set.univ = ENNReal.ofReal M :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  set θ : ℝ := e / (3 * (M + 1))
  have hθ : 0 < θ := by positivity
  have hθM : θ * M ≤ e / 3 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨ρ, hρ, hφu⟩ := Metric.uniformContinuous_iff.1
    (hφs.uniformContinuous_of_continuous hφc) θ hθ
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hy (min (ρ / 2) 1) (by positivity)
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 hr (min (ρ / 2) (1 / 2)) (by positivity)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hyn := hN1 n (le_of_max_le_left hn)
  have hrn := hN2 n (le_of_max_le_right hn)
  rw [Real.dist_eq] at hrn
  have hyn1 : dist (y n) x < 1 := hyn.trans_le (min_le_right _ _)
  have hynρ : dist (y n) x < ρ / 2 := hyn.trans_le (min_le_left _ _)
  have hrn1 : |r n - 1| < 1 / 2 := hrn.trans_le (min_le_right _ _)
  have hrnρ : |r n - 1| < ρ / 2 := hrn.trans_le (min_le_left _ _)
  have hr0 : 1 / 2 ≤ r n := by linarith [(abs_lt.1 hrn1).1]
  have hr2 : r n ≤ 3 / 2 := by linarith [(abs_lt.1 hrn1).2]
  have hrpos : 0 < r n := by linarith
  -- the two points of a pair, and where they lie
  have hzK : ∀ p : ℝ × ℝ, y n + r n • unitVec p.1 + unitVec p.2 ∈ K := by
    intro p
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : y n + r n • unitVec p.1 + unitVec p.2 - x =
        (y n - x) + r n • unitVec p.1 + unitVec p.2 := by abel
    rw [h1]
    calc ‖(y n - x) + r n • unitVec p.1 + unitVec p.2‖
        ≤ ‖y n - x‖ + ‖r n • unitVec p.1‖ + ‖unitVec p.2‖ := norm_add₃_le
      _ = ‖y n - x‖ + r n + 1 := by
          rw [norm_smul, norm_unitVec, norm_unitVec, Real.norm_eq_abs, abs_of_pos hrpos, mul_one]
      _ ≤ 4 := by rw [← dist_eq_norm]; linarith
  have hwK : ∀ p : ℝ × ℝ, x + unitVec p.1 + unitVec p.2 ∈ K := by
    intro p
    rw [Metric.mem_closedBall, dist_eq_norm, add_assoc, add_sub_cancel_left]
    calc ‖unitVec p.1 + unitVec p.2‖ ≤ ‖unitVec p.1‖ + ‖unitVec p.2‖ := norm_add_le _ _
      _ ≤ 4 := by rw [norm_unitVec, norm_unitVec]; norm_num
  have hzw : ∀ p : ℝ × ℝ,
      dist (y n + r n • unitVec p.1 + unitVec p.2) (x + unitVec p.1 + unitVec p.2) < ρ := by
    intro p
    rw [dist_eq_norm]
    have h1 : y n + r n • unitVec p.1 + unitVec p.2 - (x + unitVec p.1 + unitVec p.2) =
        (y n - x) + (r n - 1) • unitVec p.1 := by rw [sub_smul, one_smul]; abel
    rw [h1]
    calc ‖(y n - x) + (r n - 1) • unitVec p.1‖ ≤ ‖y n - x‖ + ‖(r n - 1) • unitVec p.1‖ :=
          norm_add_le _ _
      _ = dist (y n) x + |r n - 1| := by
          rw [norm_smul, norm_unitVec, Real.norm_eq_abs, mul_one, dist_eq_norm]
      _ < ρ := by linarith
  -- the pointwise bound
  have hpt : ∀ p : ℝ × ℝ, ENNReal.ofReal |sin (p.2 - p.1)| *
      edist (f (y n + r n • unitVec p.1 + unitVec p.2)) (f (x + unitVec p.1 + unitVec p.2)) ≤
      2 * (ENNReal.ofReal |r n * sin (p.2 - p.1)| * g (y n + r n • unitVec p.1 + unitVec p.2)) +
        ENNReal.ofReal θ +
        ENNReal.ofReal |(1 : ℝ) * sin (p.2 - p.1)| *
          g (x + (1 : ℝ) • unitVec p.1 + unitVec p.2) := by
    intro p
    set z := y n + r n • unitVec p.1 + unitVec p.2
    set w := x + unitVec p.1 + unitVec p.2
    have hw1 : x + (1 : ℝ) • unitVec p.1 + unitVec p.2 = w := by rw [one_smul]
    rw [hw1, one_mul]
    have hfz : f z = fK z := (Set.indicator_of_mem (hzK p) f).symm
    have hfw : f w = fK w := (Set.indicator_of_mem (hwK p) f).symm
    have hs1 : ENNReal.ofReal |sin (p.2 - p.1)| ≤ 1 :=
      ENNReal.ofReal_le_one.2 (abs_sin_le_one _)
    have hs2 : ENNReal.ofReal |sin (p.2 - p.1)| ≤ 2 * ENNReal.ofReal |r n * sin (p.2 - p.1)| := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_mul, abs_of_pos hrpos]
      nlinarith [abs_nonneg (sin (p.2 - p.1))]
    have hmid : edist (φ z) (φ w) ≤ ENNReal.ofReal θ := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (hφu (hzw p)).le
    have htri : edist (f z) (f w) ≤ g z + edist (φ z) (φ w) + g w := by
      rw [hfz, hfw]
      calc edist (fK z) (fK w) ≤ edist (fK z) (φ z) + edist (φ z) (φ w) + edist (φ w) (fK w) :=
            edist_triangle4 _ _ _ _
        _ = g z + edist (φ z) (φ w) + g w := by rw [edist_comm (φ w)]
    calc ENNReal.ofReal |sin (p.2 - p.1)| * edist (f z) (f w)
        ≤ ENNReal.ofReal |sin (p.2 - p.1)| * (g z + edist (φ z) (φ w) + g w) := by gcongr
      _ = ENNReal.ofReal |sin (p.2 - p.1)| * g z +
          ENNReal.ofReal |sin (p.2 - p.1)| * edist (φ z) (φ w) +
          ENNReal.ofReal |sin (p.2 - p.1)| * g w := by ring
      _ ≤ 2 * ENNReal.ofReal |r n * sin (p.2 - p.1)| * g z + 1 * ENNReal.ofReal θ +
          ENNReal.ofReal |sin (p.2 - p.1)| * g w := by gcongr
      _ = _ := by ring
  have hGc : Continuous fun p : ℝ × ℝ => y n + r n • unitVec p.1 + unitVec p.2 :=
    (continuous_const.add ((continuous_unitVec.comp continuous_fst).const_smul (r n))).add
      (continuous_unitVec.comp continuous_snd)
  have hsc : Measurable fun p : ℝ × ℝ => ENNReal.ofReal |r n * sin (p.2 - p.1)| :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => |r n * sin (p.2 - p.1)|).measurable.ennreal_ofReal
  have hmeas1 : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal |r n * sin (p.2 - p.1)| * g (y n + r n • unitVec p.1 + unitVec p.2) :=
    hsc.mul (hgm.comp hGc.measurable)
  have hmeas2 : Measurable fun p : ℝ × ℝ =>
      2 * (ENNReal.ofReal |r n * sin (p.2 - p.1)| * g (y n + r n • unitVec p.1 + unitVec p.2)) +
        ENNReal.ofReal θ :=
    (hmeas1.const_mul 2).add measurable_const
  have hA := lintegral_angle_prod_pair_le (y n) hrpos hgm
  have hB := lintegral_angle_prod_pair_le x one_pos hgm
  calc ∫⁻ p, ENNReal.ofReal |sin (p.2 - p.1)| *
        edist (f (y n + r n • unitVec p.1 + unitVec p.2)) (f (x + unitVec p.1 + unitVec p.2))
        ∂(angleMeasure.prod angleMeasure)
      ≤ ∫⁻ p, (2 * (ENNReal.ofReal |r n * sin (p.2 - p.1)| *
          g (y n + r n • unitVec p.1 + unitVec p.2)) + ENNReal.ofReal θ +
          ENNReal.ofReal |(1 : ℝ) * sin (p.2 - p.1)| *
            g (x + (1 : ℝ) • unitVec p.1 + unitVec p.2)) ∂(angleMeasure.prod angleMeasure) :=
        lintegral_mono hpt
    _ = 2 * ∫⁻ p, ENNReal.ofReal |r n * sin (p.2 - p.1)| *
          g (y n + r n • unitVec p.1 + unitVec p.2) ∂(angleMeasure.prod angleMeasure) +
        ENNReal.ofReal θ * (angleMeasure.prod angleMeasure) Set.univ +
        ∫⁻ p, ENNReal.ofReal |(1 : ℝ) * sin (p.2 - p.1)| *
            g (x + (1 : ℝ) • unitVec p.1 + unitVec p.2) ∂(angleMeasure.prod angleMeasure) := by
        rw [lintegral_add_left hmeas2, lintegral_add_left (hmeas1.const_mul 2),
          lintegral_const_mul _ hmeas1, lintegral_const]
    _ ≤ 2 * (2 * ENNReal.ofReal (e / 12)) + ENNReal.ofReal θ * ENNReal.ofReal M +
        2 * ENNReal.ofReal (e / 12) := by
        rw [hM]
        gcongr
        · exact hA.trans (by gcongr)
        · exact hB.trans (by gcongr)
    _ = ENNReal.ofReal (4 * (e / 12) + θ * M + 2 * (e / 12)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hθ.le,
          ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
        norm_num
    _ ≤ ENNReal.ofReal e := ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ε := heε.le

end HadwigerNelsonSeven

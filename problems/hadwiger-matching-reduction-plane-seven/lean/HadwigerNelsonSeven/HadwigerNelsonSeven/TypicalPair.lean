import HadwigerNelsonSeven.TernaryAnnulus
import HadwigerNelsonSeven.TraceVector

set_option autoImplicit false

/-!
# Lemma 4.3 at typical points

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Lemma 4.3:

> Lemma 4.3 (Density-point properness). In a weak measurable k-coloring with classes
> A1 , . . . , Ak , the full-density-point set of each Ai contains no unit pair.

> Proof. Suppose x and y = x + u, with |u| = 1, both have density one of Ai . For h > 0 small,
> choose x′ uniformly in B(x, h) and independently choose u′ uniformly on an arc of positive
> angular measure satisfying |u′ − u| < h. [...] Its density is bounded by 1/(πh2), and its
> support is in B(y, 2h).

Sec. 5.1: "By Lemma 4.3, any unit pair of typical points has different colors."

5.1 sentence.

The proof below is the same estimate without probability. With `A` a measurable set equal to the
colour class of `c p = c q` up to a null set, `w = q - p` and `I = {t | dist (unitVec t) w < h}`
(positive angular measure, `angleMeasure_near_ne_zero`), every pair
`(x, t) ∈ closedBall p h × I` has
`1 ≤ 1_{Aᶜ}(x) + 1_{Aᶜ}(x + unitVec t) + 1_A(x) 1_A(x + unitVec t)`. Integrating, the weak
condition kills the last term and translation invariance bounds the middle one by
`|I| · |closedBall q (2h) \ A|`, so `|closedBall p h| ≤ |closedBall p h \ A| + |closedBall q
(2h) \ A|`
(`measure_le_of_pair_integral_eq_zero`); density one at `p` and at `q` makes the right side smaller
than `|closedBall p h|/2 + |closedBall q (2h)|/8 = |closedBall p h|` for small `h`
(`pair_integral_ne_zero`). The colouring `c` is only almost everywhere measurable; `A` is the class
of a measurable modification minus a measurable null hull of the set where the two differ.
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Topology Real Metric
open scoped ENNReal

/-- Every unit vector of the plane is `unitVec θ` for an angle `θ ∈ (0, 2π]`. -/
theorem exists_unitVec_eq {w : Plane} (hw : ‖w‖ = 1) :
    ∃ θ ∈ Set.Ioc 0 (2 * π), unitVec θ = w := by
  have hz : ‖toComplex w‖ = 1 := by
    have h := norm_toComplex_sub w 0
    rw [sub_zero, dist_zero_right, hw] at h
    exact h
  have hc : cos (Complex.arg (toComplex w)) = w 0 := by
    have h := Complex.norm_mul_cos_arg (toComplex w)
    rw [hz, one_mul] at h
    simpa [toComplex] using h
  have hs : sin (Complex.arg (toComplex w)) = w 1 := by
    have h := Complex.norm_mul_sin_arg (toComplex w)
    rw [hz, one_mul] at h
    simpa [toComplex] using h
  refine ⟨toIocMod two_pi_pos 0 (Complex.arg (toComplex w)), ?_, ?_⟩
  · have h := toIocMod_mem_Ioc two_pi_pos 0 (Complex.arg (toComplex w))
    rwa [zero_add] at h
  · have hc' : cos (toIocMod two_pi_pos 0 (Complex.arg (toComplex w))) = w 0 := by
      rw [← self_sub_toIocDiv_zsmul two_pi_pos 0, zsmul_eq_mul, cos_sub_int_mul_two_pi, hc]
    have hs' : sin (toIocMod two_pi_pos 0 (Complex.arg (toComplex w))) = w 1 := by
      rw [← self_sub_toIocDiv_zsmul two_pi_pos 0, zsmul_eq_mul, sin_sub_int_mul_two_pi, hs]
    ext j
    fin_cases j
    · simp [unitVec, hc']
    · simp [unitVec, hs']

/-- The angles of `(0, 2π]` whose unit vector lies within `h > 0` of a unit vector `w` have
positive measure. -/
theorem angleMeasure_near_ne_zero {w : Plane} (hw : ‖w‖ = 1) {h : ℝ} (hh : 0 < h) :
    angleMeasure {t | dist (unitVec t) w < h} ≠ 0 := by
  obtain ⟨θ, hθ, hθw⟩ := exists_unitVec_eq hw
  have hcont := Metric.continuousAt_iff.1 (continuous_unitVec.continuousAt (x := θ))
  obtain ⟨δ, hδ, hδh⟩ := hcont h hh
  have hU : Set.Ioo (max (θ - δ) 0) θ ⊆ {t | dist (unitVec t) w < h} ∩ Set.Ioc 0 (2 * π) := by
    intro t ht
    have h1 := (le_max_left _ _).trans_lt ht.1
    have h0 := (le_max_right _ _).trans_lt ht.1
    refine ⟨?_, h0, ht.2.le.trans hθ.2⟩
    change dist (unitVec t) w < h
    rw [← hθw]
    apply hδh
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [ht.2]
  have hpos : volume (Set.Ioo (max (θ - δ) 0) θ) ≠ 0 := by
    rw [Real.volume_Ioo, Ne, ENNReal.ofReal_eq_zero, not_le, sub_pos]
    exact max_lt (by linarith) hθ.1
  intro h0
  apply hpos
  rw [angleMeasure, Measure.restrict_apply' measurableSet_Ioc] at h0
  exact measure_mono_null hU h0

/-- Density one of a measurable set at `p`, in the form used below: for every `ε > 0` the
complement fills less than the fraction `ε` of small closed balls about `p`. -/
theorem eventually_measure_diff_lt {A : Set Plane} (hA : MeasurableSet A) {p : Plane}
    (hp : Tendsto (fun r => volume (A ∩ closedBall p r) / volume (closedBall p r)) (𝓝[>] 0)
      (𝓝 1))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), volume (closedBall p r \ A) < ε * volume (closedBall p r) := by
  have hlim : Tendsto (fun r => 1 - volume (A ∩ closedBall p r) / volume (closedBall p r))
      (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.Tendsto.sub tendsto_const_nhds hp (Or.inl ENNReal.one_ne_top)
    simpa using h
  filter_upwards [hlim.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with r hr hr0
  have hV0 : volume (closedBall p r) ≠ 0 := (measure_closedBall_pos volume p hr0).ne'
  have hVt : volume (closedBall p r) ≠ ∞ := measure_closedBall_lt_top.ne
  have hd : volume (closedBall p r \ A) =
      volume (closedBall p r) - volume (A ∩ closedBall p r) := by
    have h1 := measure_inter_add_sdiff (μ := volume) (closedBall p r) hA
    rw [Set.inter_comm] at h1
    exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top hVt (measure_mono Set.inter_subset_right))
      (by rw [add_comm]; exact h1)
  rw [← ENNReal.div_lt_iff (Or.inl hV0) (Or.inl hVt), hd,
    ENNReal.sub_div (fun _ _ => hV0), ENNReal.div_self hV0 hVt]
  exact hr

/-- The pair integral of Definition 1.2 over `B × I`: if it vanishes on a set `U ⊇ B` and the
translates `x + unitVec t` (`x ∈ B`, `t ∈ I`) stay in `S`, then
`|B| · |I| ≤ (|B \ A| + |S \ A|) · |I|`. -/
theorem measure_le_of_pair_integral_eq_zero {A B S U : Set Plane} (hA : MeasurableSet A)
    (hS : MeasurableSet S) (hBU : B ⊆ U) {I : Set ℝ}
    (hIS : ∀ t ∈ I, ∀ x ∈ B, x + unitVec t ∈ S)
    (hz : ∫⁻ x in U, ∫⁻ t, A.indicator 1 x * A.indicator 1 (x + unitVec t) ∂angleMeasure = 0) :
    volume B * angleMeasure I ≤ (volume (B \ A) + volume (S \ A)) * angleMeasure I := by
  set m := angleMeasure I
  set g : Plane → ℝ≥0∞ := Aᶜ.indicator 1 with hg_def
  have hg : Measurable g := measurable_one.indicator hA.compl
  have hu : Measurable fun z : Plane × ℝ => z.1 + unitVec z.2 :=
    measurable_fst.add (continuous_unitVec.measurable.comp measurable_snd)
  have hg2 : Measurable fun z : Plane × ℝ => g (z.1 + unitVec z.2) := hg.comp hu
  have hpt : ∀ x t, (1 : ℝ≥0∞) ≤ g x + g (x + unitVec t) +
      A.indicator 1 x * A.indicator 1 (x + unitVec t) := by
    intro x t
    by_cases hx : x ∈ A <;> by_cases hy : x + unitVec t ∈ A <;> simp [g, hx, hy]
  have h3 : ∫⁻ x in B, ∫⁻ t in I, A.indicator 1 x * A.indicator 1 (x + unitVec t)
      ∂angleMeasure = 0 := by
    refine le_antisymm (le_trans ?_ hz.le) zero_le
    exact (lintegral_mono fun x => setLIntegral_le_lintegral _ _).trans (lintegral_mono_set hBU)
  have h1 : ∫⁻ x in B, ∫⁻ _t in I, g x ∂angleMeasure = volume (B \ A) * m := by
    simp_rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    rw [lintegral_mul_const _ hg, lintegral_indicator_one hA.compl,
      Measure.restrict_apply hA.compl, Set.sdiff_eq, Set.inter_comm]
  have h2 : ∫⁻ x in B, ∫⁻ t in I, g (x + unitVec t) ∂angleMeasure ≤ volume (S \ A) * m := by
    rw [lintegral_lintegral_swap hg2.aemeasurable]
    calc ∫⁻ t in I, (∫⁻ x in B, g (x + unitVec t)) ∂angleMeasure
        ≤ ∫⁻ _t in I, volume (S \ A) ∂angleMeasure := by
          refine setLIntegral_mono measurable_const fun t ht => ?_
          calc ∫⁻ x in B, g (x + unitVec t)
              ≤ ∫⁻ x in B, (S \ A).indicator 1 (x + unitVec t) := by
                refine setLIntegral_mono
                  ((measurable_one.indicator (hS.diff hA)).comp (measurable_add_const _))
                  fun x hx => ?_
                have hxS := hIS t ht x hx
                by_cases hy : x + unitVec t ∈ A <;> simp [g, hy, hxS]
            _ ≤ ∫⁻ x, (S \ A).indicator 1 (x + unitVec t) := setLIntegral_le_lintegral _ _
            _ = volume (S \ A) := by
                rw [lintegral_add_right_eq_self (fun y => (S \ A).indicator (1 : Plane → ℝ≥0∞) y),
                  lintegral_indicator_one (hS.diff hA)]
      _ = volume (S \ A) * m := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have Ma : Measurable fun x => ∫⁻ _t in I, g x ∂angleMeasure :=
    (hg.comp measurable_fst).lintegral_prod_right'
  have Mb : Measurable fun x => ∫⁻ t in I, g (x + unitVec t) ∂angleMeasure :=
    hg2.lintegral_prod_right'
  calc volume B * m = ∫⁻ _x in B, ∫⁻ _t in I, (1 : ℝ≥0∞) ∂angleMeasure := by
        simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
          Set.univ_inter]
        ring
    _ ≤ ∫⁻ x in B, ∫⁻ t in I, ((g x + g (x + unitVec t)) +
          A.indicator 1 x * A.indicator 1 (x + unitVec t)) ∂angleMeasure :=
        lintegral_mono fun x => lintegral_mono fun t => hpt x t
    _ = (∫⁻ x in B, ∫⁻ _t in I, g x ∂angleMeasure) +
          (∫⁻ x in B, ∫⁻ t in I, g (x + unitVec t) ∂angleMeasure) +
          (∫⁻ x in B, ∫⁻ t in I, A.indicator 1 x * A.indicator 1 (x + unitVec t)
            ∂angleMeasure) := by
        have Mab : Measurable fun x => (∫⁻ _t in I, g x ∂angleMeasure) +
            ∫⁻ t in I, g (x + unitVec t) ∂angleMeasure := Ma.add Mb
        rw [← lintegral_add_left Ma, ← lintegral_add_left Mab]
        refine lintegral_congr fun x => ?_
        have Mt : Measurable fun t => g x + g (x + unitVec t) :=
          measurable_const.add (hg.comp (measurable_const.add continuous_unitVec.measurable))
        rw [lintegral_add_left Mt, lintegral_add_left measurable_const]
    _ ≤ volume (B \ A) * m + volume (S \ A) * m + 0 := by
        rw [h1, h3]
        gcongr
    _ = (volume (B \ A) + volume (S \ A)) * m := by rw [add_zero, add_mul]

/-- Two points of density one of a measurable set `A` at distance one: the pair integral of
Definition 1.2 for `A` over `ball 0 (‖p‖ + 1)` does not vanish. -/
theorem pair_integral_ne_zero {A : Set Plane} (hA : MeasurableSet A) {p q : Plane}
    (hpq : dist p q = 1)
    (hp : Tendsto (fun r => volume (A ∩ closedBall p r) / volume (closedBall p r)) (𝓝[>] 0)
      (𝓝 1))
    (hq : Tendsto (fun r => volume (A ∩ closedBall q r) / volume (closedBall q r)) (𝓝[>] 0)
      (𝓝 1)) :
    ∫⁻ x in ball (0 : Plane) (‖p‖ + 1), ∫⁻ t, A.indicator 1 x * A.indicator 1 (x + unitVec t)
      ∂angleMeasure ≠ 0 := by
  intro hz
  have h2 : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun r hr => ?_⟩
    · have h := ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h
    · simp only [Set.mem_Ioi] at hr ⊢
      linarith
  have hevp := eventually_measure_diff_lt hA hp (ε := ENNReal.ofReal (1 / 2))
    (ENNReal.ofReal_pos.2 (by norm_num))
  have hevq := h2.eventually (eventually_measure_diff_lt hA hq (ε := ENNReal.ofReal (1 / 8))
    (ENNReal.ofReal_pos.2 (by norm_num)))
  have hev1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  have hev0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨h, ⟨⟨hp', hq'⟩, h1⟩, h0⟩ := (((hevp.and hevq).and hev1).and hev0).exists
  have hq2 : volume (closedBall q (2 * h) \ A) <
      ENNReal.ofReal (1 / 8) * volume (closedBall q (2 * h)) := hq'
  have hw : ‖q - p‖ = 1 := by rw [← dist_eq_norm, dist_comm, hpq]
  have hI0 : angleMeasure {t | dist (unitVec t) (q - p) < h} ≠ 0 :=
    angleMeasure_near_ne_zero hw h0
  have hIt : angleMeasure {t | dist (unitVec t) (q - p) < h} ≠ ∞ := measure_ne_top _ _
  have hBU : closedBall p h ⊆ ball (0 : Plane) (‖p‖ + 1) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball, dist_zero_right]
    have := norm_sub_norm_le x p
    linarith
  have hIS : ∀ t ∈ {t | dist (unitVec t) (q - p) < h}, ∀ x ∈ closedBall p h,
      x + unitVec t ∈ closedBall q (2 * h) := by
    intro t ht x hx
    rw [mem_closedBall] at hx ⊢
    have ht' : dist (unitVec t) (q - p) < h := ht
    have hq_eq : q = p + (q - p) := by abel
    rw [hq_eq]
    calc dist (x + unitVec t) (p + (q - p)) ≤ dist x p + dist (unitVec t) (q - p) :=
          dist_add_add_le _ _ _ _
      _ ≤ 2 * h := by linarith
  have key := measure_le_of_pair_integral_eq_zero hA measurableSet_closedBall hBU hIS hz
  rw [ENNReal.mul_le_mul_iff_left hI0 hIt] at key
  have hVq : volume (closedBall q (2 * h)) =
      ENNReal.ofReal 4 * volume (closedBall p h) := by
    rw [Measure.addHaar_closedBall _ _ (by positivity), Measure.addHaar_closedBall _ _ h0.le,
      finrank_euclideanSpace_fin, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    congr 2
    ring
  rw [hVq] at hq2
  have hlt : volume (closedBall p h \ A) + volume (closedBall q (2 * h) \ A) <
      volume (closedBall p h) := by
    calc _ < ENNReal.ofReal (1 / 2) * volume (closedBall p h) +
          ENNReal.ofReal (1 / 8) * (ENNReal.ofReal 4 * volume (closedBall p h)) :=
          ENNReal.add_lt_add hp' hq2
      _ = volume (closedBall p h) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← add_mul,
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
  exact absurd key (not_le.2 hlt)

/-- Two typical points at distance one carry different labels of a weak measurable colouring. -/
theorem IsWeakMeasurableColouring.ne_of_isTypical {k : ℕ} {c : Plane → Fin k}
    (hc : IsWeakMeasurableColouring c) {p q : Plane} (hp : IsTypical c p) (hq : IsTypical c q)
    (hpq : dist p q = 1) : c p ≠ c q := by
  intro heq
  obtain ⟨hae, hweak⟩ := hc
  have hc' : Measurable (hae.mk c) := hae.measurable_mk
  have hN : volume (toMeasurable volume {x | c x ≠ hae.mk c x}) = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hae.ae_eq_mk
  set N := toMeasurable volume {x | c x ≠ hae.mk c x}
  set A := hae.mk c ⁻¹' {c p} \ N
  have hA : MeasurableSet A :=
    (hc' (measurableSet_singleton _)).diff (measurableSet_toMeasurable _ _)
  have hcx : ∀ x, x ∉ N → c x = hae.mk c x := fun x hx => by
    by_contra h
    exact hx (subset_toMeasurable _ _ h)
  have hAsub : A ⊆ c ⁻¹' {c p} := by
    intro x hx
    simp only [A, Set.mem_sdiff, Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
    rw [hcx x hx.2]
    exact hx.1
  have hvol : ∀ s : Set Plane, volume (c ⁻¹' {c p} ∩ s) = volume (A ∩ s) := by
    intro s
    refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_left _ hAsub))
    calc volume (c ⁻¹' {c p} ∩ s) ≤ volume ((A ∩ s) ∪ N) := by
          refine measure_mono fun x hx => ?_
          by_cases hxN : x ∈ N
          · exact Or.inr hxN
          · refine Or.inl ⟨⟨?_, hxN⟩, hx.2⟩
            have h1 := hx.1
            simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 ⊢
            rw [← hcx x hxN]
            exact h1
      _ ≤ volume (A ∩ s) + volume N := measure_union_le _ _
      _ = volume (A ∩ s) := by rw [hN, add_zero]
  have hpA : Tendsto (fun r => volume (A ∩ closedBall p r) / volume (closedBall p r)) (𝓝[>] 0)
      (𝓝 1) := by
    have h := hp
    unfold IsTypical at h
    simpa only [hvol] using h
  have hqA : Tendsto (fun r => volume (A ∩ closedBall q r) / volume (closedBall q r)) (𝓝[>] 0)
      (𝓝 1) := by
    have h := hq
    unfold IsTypical at h
    rw [← heq] at h
    simpa only [hvol] using h
  apply pair_integral_ne_zero hA hpq hpA hqA
  have hind : ∀ y, A.indicator (1 : Plane → ℝ≥0∞) y ≤ classIndicator c (c p) y := by
    intro y
    by_cases hy : y ∈ A
    · have h := hAsub hy
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at h
      simp [Set.indicator_of_mem hy, classIndicator, h]
    · simp [Set.indicator_of_notMem hy]
  have hsum := hweak (‖p‖ + 1) (by positivity)
  have h0 := (Finset.sum_eq_zero_iff.1 hsum) (c p) (Finset.mem_univ _)
  refine le_antisymm (le_trans ?_ h0.le) zero_le
  exact lintegral_mono fun x => lintegral_mono fun t => mul_le_mul' (hind x) (hind _)

end HadwigerNelsonSeven

import HadwigerNelsonSeven.PairStrong
import HadwigerNelsonSeven.SamplingPair
import HadwigerNelsonSeven.TraceSampling
import HadwigerNelsonSeven.TraceWeakPairing

set_option autoImplicit false

/-!
# Exclusion of the palette, assertion 1 of Lemma 5.2

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Lemma 5.2:

> 1. For almost every independent-angle pair (e, v) ∈ S × S, c(x + e + v) ∉ Px(e) ∪ Px(v). (5.2)
>
> Set Bn(e) = ai(yn + rn e) and Q(e, v) = ai(x + e + v). The error in replacing the second factor
> of (5.4) by Q, after integration, is at most the L1 error in (5.5). Weak-* convergence of Bn then
> applies to the fixed L1(S) test ∫_S Q(e, v) dσ(v). We obtain
> ∫_{S×S} bi(e) ai(x + e + v) dσ(e) dσ(v) = 0.
> Both factors are nonnegative, so their product is zero almost everywhere. [...] Interchanging
> e, v proves exclusion of Px(v), and gives (5.2).

Over the `L²` trace layer the averaged second factor `e ↦ ∫ aᵢ(y + r e + v) dv` is `pairAvg`, with
class `pairVec` in `L²`. (5.5) (`tendsto_lintegral_classIndicator_pair`) gives the norm convergence
of the classes (`tendsto_pairVec`); Nonnegativity and Fubini give the product forms on `S × S` in
both orders of the angle pair (`ae_trace_mul_classIndicator_pair`,
`ae_trace_mul_classIndicator_pair_swap`).
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Topology Real
open scoped ENNReal RealInnerProductSpace

theorem measurable_classIndicator_toReal {k : ℕ} {c : Plane → Fin k} (hc : Measurable c)
    (i : Fin k) : Measurable fun z => (classIndicator c i z).toReal := by
  unfold classIndicator
  exact (Measurable.ite (p := fun z => c z = i) (hc (measurableSet_singleton i)) measurable_const
    measurable_const).ennreal_toReal

theorem classIndicator_toReal_le_one {k : ℕ} (c : Plane → Fin k) (i : Fin k) (z : Plane) :
    (classIndicator c i z).toReal ≤ 1 := by
  unfold classIndicator
  split_ifs <;> simp

theorem norm_classIndicator_toReal_le_one {k : ℕ} (c : Plane → Fin k) (i : Fin k) (z : Plane) :
    ‖(classIndicator c i z).toReal‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact classIndicator_toReal_le_one c i z

theorem measurable_pairIndicator {k : ℕ} {c : Plane → Fin k} (hc : Measurable c) (i : Fin k)
    (y : Plane) (r : ℝ) :
    Measurable fun p : ℝ × ℝ => (classIndicator c i (y + r • unitVec p.1 + unitVec p.2)).toReal :=
  (measurable_classIndicator_toReal hc i).comp
    ((continuous_const.add ((continuous_unitVec.comp continuous_fst).const_smul r)).add
      (continuous_unitVec.comp continuous_snd)).measurable

/-- The average over the second angle of the label indicator at `y + r e + v`. -/
noncomputable def pairAvg {k : ℕ} (c : Plane → Fin k) (i : Fin k) (y : Plane) (r e : ℝ) : ℝ :=
  ∫ v, (classIndicator c i (y + r • unitVec e + unitVec v)).toReal ∂angleMeasure

theorem pairAvg_nonneg {k : ℕ} (c : Plane → Fin k) (i : Fin k) (y : Plane) (r e : ℝ) :
    0 ≤ pairAvg c i y r e :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

theorem integrable_pairSlice {k : ℕ} {c : Plane → Fin k} (hc : Measurable c) (i : Fin k)
    (y : Plane) (r e : ℝ) :
    Integrable (fun v => (classIndicator c i (y + r • unitVec e + unitVec v)).toReal)
      angleMeasure :=
  Integrable.of_bound
    ((measurable_pairIndicator hc i y r).comp measurable_prodMk_left).aestronglyMeasurable 1
    (ae_of_all _ fun _ => norm_classIndicator_toReal_le_one c i _)

theorem abs_pairAvg_le {k : ℕ} (c : Plane → Fin k) (i : Fin k) (y : Plane) (r e : ℝ) :
    |pairAvg c i y r e| ≤ angleMeasure.real Set.univ := by
  have h := norm_integral_le_of_norm_le_const (μ := angleMeasure) (C := 1)
    (f := fun v => (classIndicator c i (y + r • unitVec e + unitVec v)).toReal)
    (ae_of_all _ fun _ => norm_classIndicator_toReal_le_one c i _)
  rw [one_mul, Real.norm_eq_abs] at h
  exact h

theorem stronglyMeasurable_pairAvg {k : ℕ} {c : Plane → Fin k} (hc : Measurable c) (i : Fin k)
    (y : Plane) (r : ℝ) : StronglyMeasurable (pairAvg c i y r) :=
  (measurable_pairIndicator hc i y r).stronglyMeasurable.integral_prod_right' (ν := angleMeasure)

theorem memLp_pairAvg {k : ℕ} {c : Plane → Fin k} (hc : Measurable c) (i : Fin k) (y : Plane)
    (r : ℝ) : MemLp (pairAvg c i y r) 2 angleMeasure :=
  MemLp.of_bound (stronglyMeasurable_pairAvg hc i y r).aestronglyMeasurable
    (angleMeasure.real Set.univ)
    (ae_of_all _ fun e => by rw [Real.norm_eq_abs]; exact abs_pairAvg_le c i y r e)

/-- The class of `pairAvg` in `L²` of the angular measure. -/
noncomputable def pairVec {k : ℕ} {c : Plane → Fin k} (hc : Measurable c) (i : Fin k) (y : Plane)
    (r : ℝ) : Lp ℝ 2 angleMeasure :=
  (memLp_pairAvg hc i y r).toLp _

theorem enorm_pairAvg_sub_le {k : ℕ} {c : Plane → Fin k} (hc : Measurable c) (i : Fin k)
    (y x : Plane) (r e : ℝ) :
    ‖pairAvg c i y r e - pairAvg c i x 1 e‖ₑ ≤
      ∫⁻ v, edist (classIndicator c i (y + r • unitVec e + unitVec v)).toReal
        (classIndicator c i (x + unitVec e + unitVec v)).toReal ∂angleMeasure := by
  unfold pairAvg
  rw [← integral_sub (integrable_pairSlice hc i y r e) (integrable_pairSlice hc i x 1 e)]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun v => ?_))
  rw [one_smul, Real.enorm_eq_ofReal_abs, edist_dist, Real.dist_eq]

/-- (5.5) carried to the averages: the classes `pairVec` converge in `L²`. -/
theorem tendsto_pairVec {k : ℕ} {c : Plane → Fin k} (hc : Measurable c) (i : Fin k) {x : Plane}
    {y : ℕ → Plane} {r : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 x)) (hr : Tendsto r atTop (𝓝 1))
    (hr0 : ∀ n, 0 < r n) :
    Tendsto (fun n => pairVec hc i (y n) (r n)) atTop (𝓝 (pairVec hc i x 1)) := by
  unfold pairVec
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => pairAvg c i (y n) (r n))
    (fun n => memLp_pairAvg hc i (y n) (r n)) (pairAvg c i x 1) (memLp_pairAvg hc i x 1)).2 ?_
  have hL := tendsto_lintegral_classIndicator_pair hc.aemeasurable i hy hr hr0
  have hL' := ENNReal.Tendsto.const_mul hL
    (Or.inr (ENNReal.ofReal_ne_top (r := angleMeasure.real Set.univ)))
  rw [mul_zero] at hL'
  have hlim := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hL'
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    fun n => ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have hDm : Measurable fun p : ℝ × ℝ =>
      edist (classIndicator c i (y n + r n • unitVec p.1 + unitVec p.2)).toReal
        (classIndicator c i (x + unitVec p.1 + unitVec p.2)).toReal :=
    (measurable_pairIndicator hc i (y n) (r n)).edist
      (by simpa only [one_smul] using measurable_pairIndicator hc i x 1)
  calc ∫⁻ e, ‖(pairAvg c i (y n) (r n) - pairAvg c i x 1) e‖ₑ ^ (2 : ℝ) ∂angleMeasure
      ≤ ∫⁻ e, ENNReal.ofReal (angleMeasure.real Set.univ) *
          ∫⁻ v, edist (classIndicator c i (y n + r n • unitVec e + unitVec v)).toReal
            (classIndicator c i (x + unitVec e + unitVec v)).toReal ∂angleMeasure
          ∂angleMeasure := by
        refine lintegral_mono fun e => ?_
        rw [Pi.sub_apply, ENNReal.rpow_two, sq]
        have hb : ‖pairAvg c i (y n) (r n) e - pairAvg c i x 1 e‖ₑ ≤
            ENNReal.ofReal (angleMeasure.real Set.univ) := by
          rw [Real.enorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := abs_le.1 (abs_pairAvg_le c i (y n) (r n) e)
          have h2 := abs_le.1 (abs_pairAvg_le c i x 1 e)
          have h3 := pairAvg_nonneg c i (y n) (r n) e
          have h4 := pairAvg_nonneg c i x 1 e
          exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
        exact mul_le_mul' hb (enorm_pairAvg_sub_le hc i (y n) x (r n) e)
    _ = ENNReal.ofReal (angleMeasure.real Set.univ) *
          ∫⁻ p, edist (classIndicator c i (y n + r n • unitVec p.1 + unitVec p.2)).toReal
            (classIndicator c i (x + unitVec p.1 + unitVec p.2)).toReal
            ∂(angleMeasure.prod angleMeasure) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod _ hDm.aemeasurable]

theorem IsWeakMeasurableColouring.ae_trace_mul_pairAvg_eq_zero {k : ℕ} {c : Plane → Fin k}
    (hw : IsWeakMeasurableColouring c) (hc : Measurable c) {x : Plane}
    {bl : Lp (EuclideanSpace ℝ (Fin k)) 2 angleMeasure} (hb : bl ∈ traceSet angleMeasure hc x)
    (i : Fin k) : ∀ᵐ e ∂angleMeasure, bl e i * pairAvg c i x 1 e = 0 := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨y, r, hy, hr, hpos, hweak⟩ := id hb
  have hbd : ∀ n, ‖traceVec angleMeasure hc (y n) (r n)‖ ≤
      (measureUnivNNReal angleMeasure : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * 1 := fun n =>
    Lp.norm_le_of_ae_bound zero_le_one
      ((traceVec_simplex angleMeasure hc _ _).mono fun s hs => norm_le_one_of_simplex hs.1 hs.2)
  have h0 : ∀ n, ∫ s, traceVec angleMeasure hc (y n) (r n) s i * pairVec hc i (y n) (r n) s
      ∂angleMeasure = 0 := fun n => by
    refine integral_eq_zero_of_ae ?_
    have hslice := Measure.ae_ae_of_ae_prod
      (hw.ae_classIndicator_mul_eq_zero (hpos n).1 (hpos n).2 i)
    filter_upwards [MemLp.coeFn_toLp (memLp_traceFun angleMeasure hc (y n) (r n)),
      MemLp.coeFn_toLp (memLp_pairAvg hc i (y n) (r n)), hslice] with s h1 h2 h3
    rw [Pi.zero_apply]
    simp only [traceVec, pairVec]
    rw [h1, h2]
    by_cases hci : c (y n + r n • unitVec s) = i
    · have hz : pairAvg c i (y n) (r n) s = 0 := by
        refine integral_eq_zero_of_ae (h3.mono fun v hv => ?_)
        simp [classIndicator, hci] at hv
        simp [classIndicator, hv]
      rw [hz, mul_zero]
    · have hne : i ≠ c (y n + r n • unitVec s) := fun h => hci h.symm
      simp [traceFun, hne]
  have hG := tendsto_pairVec hc i hy hr fun n => (hpos n).1
  have hbl : ∀ᵐ s ∂angleMeasure, 0 ≤ bl s i :=
    (simplex_of_mem_traceSet angleMeasure hc hb).mono fun s hs => hs.1 i
  have hGl : ∀ᵐ s ∂angleMeasure, 0 ≤ pairVec hc i x 1 s :=
    (MemLp.coeFn_toLp (memLp_pairAvg hc i x 1)).mono fun s hs => by
      simp only [pairVec]
      rw [hs]
      exact pairAvg_nonneg c i x 1 s
  have h := coord_mul_ae_eq_zero_of_weak hbd hweak hG i h0 hbl hGl
  filter_upwards [h, MemLp.coeFn_toLp (memLp_pairAvg hc i x 1)] with s hs hs'
  simp only [pairVec] at hs
  rwa [hs'] at hs

theorem IsWeakMeasurableColouring.ae_trace_mul_classIndicator_pair {k : ℕ} {c : Plane → Fin k}
    (hw : IsWeakMeasurableColouring c) (hc : Measurable c) {x : Plane}
    {bl : Lp (EuclideanSpace ℝ (Fin k)) 2 angleMeasure} (hb : bl ∈ traceSet angleMeasure hc x)
    (i : Fin k) :
    ∀ᵐ p ∂(angleMeasure.prod angleMeasure),
      bl p.1 i * (classIndicator c i (x + unitVec p.1 + unitVec p.2)).toReal = 0 := by
  have hb1 : Measurable fun t : ℝ => bl t i :=
    (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin k) => w i).measurable.comp
      (Lp.stronglyMeasurable bl).measurable
  have hmeas : MeasurableSet {p : ℝ × ℝ |
      bl p.1 i * (classIndicator c i (x + unitVec p.1 + unitVec p.2)).toReal = 0} :=
    measurableSet_eq_fun ((hb1.comp measurable_fst).mul
      (by simpa only [one_smul] using measurable_pairIndicator hc i x 1)) measurable_const
  rw [Measure.ae_prod_iff_ae_ae hmeas]
  filter_upwards [hw.ae_trace_mul_pairAvg_eq_zero hc hb i] with e he
  rcases mul_eq_zero.1 he with h | h
  · exact Eventually.of_forall fun v => by simp [h]
  · have hf : 0 ≤ fun v => (classIndicator c i (x + unitVec e + unitVec v)).toReal :=
      fun v => ENNReal.toReal_nonneg
    have hi := (integral_eq_zero_iff_of_nonneg hf
      (by simpa only [one_smul] using integrable_pairSlice hc i x 1 e)).1
      (by simpa only [pairAvg, one_smul] using h)
    filter_upwards [hi] with v hv
    simp only [Pi.zero_apply] at hv
    rw [hv, mul_zero]

theorem IsWeakMeasurableColouring.ae_trace_mul_classIndicator_pair_swap {k : ℕ}
    {c : Plane → Fin k} (hw : IsWeakMeasurableColouring c) (hc : Measurable c) {x : Plane}
    {bl : Lp (EuclideanSpace ℝ (Fin k)) 2 angleMeasure} (hb : bl ∈ traceSet angleMeasure hc x)
    (i : Fin k) :
    ∀ᵐ p ∂(angleMeasure.prod angleMeasure),
      bl p.2 i * (classIndicator c i (x + unitVec p.1 + unitVec p.2)).toReal = 0 := by
  have h := (Measure.measurePreserving_swap (μ := angleMeasure)
    (ν := angleMeasure)).quasiMeasurePreserving.ae (hw.ae_trace_mul_classIndicator_pair hc hb i)
  filter_upwards [h] with p hp
  rwa [Prod.fst_swap, Prod.snd_swap, add_right_comm x] at hp

end HadwigerNelsonSeven

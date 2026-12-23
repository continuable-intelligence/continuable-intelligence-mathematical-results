import HadwigerNelsonSeven.PairContinuity

set_option autoImplicit false

/-!
# (5.5) in `L¹(S × S)`, and its colouring form

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), proof of Lemma 5.2:

> We need the following strong convergence for the second factor:
> ai (yn + rn e + v) −→ ai ( x + e + v) in L1 (S × S). (5.5)
> Here is a change-of-variables proof which also covers arbitrary measurable color
> boundaries. For δ > 0, discard the angular pairs with |sin(arg v − arg e)| ≤ δ. Their
> measure tends to zero with δ.

The weighted form `tendsto_lintegral_sin_mul_edist_pair` loses its weight by
`tendsto_lintegral_of_weighted` on the null parallel locus `prod_sin_sub_eq_zero_null`
(`tendsto_lintegral_edist_pair`). For a colouring that is only almost everywhere measurable
(Definition 1.2) the class indicator is replaced by that of a measurable version; the two
compositions agree for almost every angle pair by `angle_prod_pair_null`
(`tendsto_lintegral_classIndicator_pair`).
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Topology Real
open scoped ENNReal

/-- (5.5) for a measurable function bounded by one: `f (yₙ + rₙ e + v) → f (x + e + v)` in
`L¹(S × S)`. -/
theorem tendsto_lintegral_edist_pair {f : Plane → ℝ} (hf : Measurable f)
    (hf1 : ∀ z, |f z| ≤ 1) {x : Plane} {y : ℕ → Plane} {r : ℕ → ℝ}
    (hy : Tendsto y atTop (𝓝 x)) (hr : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n => ∫⁻ p, edist (f (y n + r n • unitVec p.1 + unitVec p.2))
      (f (x + unitVec p.1 + unitVec p.2)) ∂(angleMeasure.prod angleMeasure)) atTop (𝓝 0) := by
  refine tendsto_lintegral_of_weighted (w := fun p : ℝ × ℝ => ENNReal.ofReal |sin (p.2 - p.1)|)
    ?_ ?_ (fun n p => ?_) (tendsto_lintegral_sin_mul_edist_pair hf hf1 hy hr)
  · exact (by fun_prop : Continuous fun p : ℝ × ℝ => |sin (p.2 - p.1)|).measurable.ennreal_ofReal
  · have hset : {p : ℝ × ℝ | ENNReal.ofReal |sin (p.2 - p.1)| = 0} =
        {p | sin (p.2 - p.1) = 0} := by
      ext p
      simp [ENNReal.ofReal_eq_zero, abs_nonpos_iff]
    rw [hset, angleMeasure, Measure.prod_restrict]
    exact nonpos_iff_eq_zero.1
      ((Measure.restrict_apply_le _ _).trans prod_sin_sub_eq_zero_null.le)
  · have h1 := abs_le.1 (hf1 (y n + r n • unitVec p.1 + unitVec p.2))
    have h2 := abs_le.1 (hf1 (x + unitVec p.1 + unitVec p.2))
    rw [edist_dist, Real.dist_eq]
    calc ENNReal.ofReal
          |f (y n + r n • unitVec p.1 + unitVec p.2) - f (x + unitVec p.1 + unitVec p.2)|
        ≤ ENNReal.ofReal 2 :=
          ENNReal.ofReal_le_ofReal (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩)
      _ = 2 := ENNReal.ofReal_ofNat 2

/-- **(5.5)** for a weak measurable colouring's class indicators: for an almost everywhere
measurable `c`, `yₙ → x`, `rₙ → 1`, `rₙ > 0`, and every label `i`,
`aᵢ (yₙ + rₙ e + v) → aᵢ (x + e + v)` in `L¹(S × S)`. -/
theorem tendsto_lintegral_classIndicator_pair {k : ℕ} {c : Plane → Fin k}
    (hc : AEMeasurable c (volume : Measure Plane)) (i : Fin k) {x : Plane} {y : ℕ → Plane}
    {r : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 x)) (hr : Tendsto r atTop (𝓝 1))
    (hr0 : ∀ n, 0 < r n) :
    Tendsto (fun n => ∫⁻ p,
      edist (classIndicator c i (y n + r n • unitVec p.1 + unitVec p.2)).toReal
        (classIndicator c i (x + unitVec p.1 + unitVec p.2)).toReal
      ∂(angleMeasure.prod angleMeasure)) atTop (𝓝 0) := by
  set c' := hc.mk c
  have hc' : Measurable c' := hc.measurable_mk
  set f : Plane → ℝ := fun z => (classIndicator c' i z).toReal
  have hfm : Measurable f := by
    have hfi : f = (c' ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) := by
      ext z
      by_cases h : c' z = i <;> simp [f, classIndicator, h, Set.indicator]
    rw [hfi]
    exact measurable_const.indicator (hc' (measurableSet_singleton i))
  have hf1 : ∀ z, |f z| ≤ 1 := by
    intro z
    by_cases h : c' z = i <;> simp [f, classIndicator, h]
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hc.ae_eq_mk)
  have hgood : ∀ z, z ∉ N → classIndicator c i z = classIndicator c' i z := by
    intro z hz
    have hcz : c z = c' z := by
      by_contra h
      exact hz (hNsub h)
    simp [classIndicator, hcz]
  refine (tendsto_lintegral_edist_pair hfm hf1 hy hr).congr' (Eventually.of_forall fun n => ?_)
  refine lintegral_congr_ae ?_
  have h1 : ∀ᵐ p ∂(angleMeasure.prod angleMeasure),
      y n + r n • unitVec p.1 + unitVec p.2 ∉ N := by
    rw [ae_iff]
    simpa only [not_not] using angle_prod_pair_null (y n) (hr0 n) hNm hN0
  have h2 : ∀ᵐ p ∂(angleMeasure.prod angleMeasure), x + unitVec p.1 + unitVec p.2 ∉ N := by
    rw [ae_iff]
    simpa only [not_not, one_smul] using angle_prod_pair_null x one_pos hNm hN0
  filter_upwards [h1, h2] with p hp1 hp2
  rw [hgood _ hp1, hgood _ hp2]

end HadwigerNelsonSeven

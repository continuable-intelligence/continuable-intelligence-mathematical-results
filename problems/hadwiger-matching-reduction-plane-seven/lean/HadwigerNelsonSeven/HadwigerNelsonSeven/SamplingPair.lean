import HadwigerNelsonSeven.TraceSampling
import HadwigerNelsonSeven.TypicalPair

set_option autoImplicit false

/-!
# (5.4) at typical circle samplings

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), proof of Lemma 5.2:

> For every n, the point yn + rn e is typical for almost every e. The second point yn + rn e + v
> is typical for almost every pair (e, v): in angular coordinates the map
> Gn (e, v) = yn + rn e + v has Jacobian of absolute value rn |sin(arg v − arg e)|, which is
> nonsingular off a product-null set. [...] The two typical points have distance one. Lemma 4.3
> therefore gives ai (yn + rn e) ai (yn + rn e + v) = 0 for almost every (e, v). (5.4)

The proof below needs no cover by coordinate patches: on each of the two sets
`{±sin (v - e) > 0}` of `(0, 2π]²` the pair map is injective
(`eq_of_dist_eq_one`: a point at distance one from `r a` and from `r c`
with the same orientation fixes `a = c`), its Jacobian determinant is
`r sin (v - e)`, and the change of variables formula
(`lintegral_image_eq_lintegral_abs_det_fderiv_mul`) pulls a plane-null set back to a
null set (`volume_pairSignSet_inter_preimage`); the parallel locus is null by Fubini
(`prod_sin_sub_eq_zero_null`).
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Topology Real
open scoped ENNReal

/-- Two angles of `(0, 2π]` with the same cosine and sine are equal. -/
theorem eq_of_cos_sin_eq {a b : ℝ} (ha : a ∈ Set.Ioc 0 (2 * π)) (hb : b ∈ Set.Ioc 0 (2 * π))
    (hc : cos a = cos b) (hs : sin a = sin b) : a = b := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  have h1 : k < 1 := by
    by_contra h
    have h' : (1 : ℝ) ≤ k := by exact_mod_cast not_lt.1 h
    have := mul_le_mul_of_nonneg_left h' two_pi_pos.le
    linarith [ha.2, hb.1]
  have h2 : -1 < k := by
    by_contra h
    have h' : (k : ℝ) ≤ -1 := by exact_mod_cast not_lt.1 h
    have := mul_le_mul_of_nonneg_left h' two_pi_pos.le
    linarith [ha.1, hb.2]
  have hk0 : k = 0 := by omega
  rw [hk0, Int.cast_zero, mul_zero] at hk
  linarith

/-- Algebraic core of the injectivity of the pair map: unit vectors `a`, `c` with
`|z - r a| = |z - r c| = 1` and the same orientation of `(a, z)` and
`(c, z)` are equal. -/
theorem eq_of_dist_eq_one {r a0 a1 c0 c1 z0 z1 : ℝ} (hr : 0 < r)
    (ha : a0 ^ 2 + a1 ^ 2 = 1) (hc : c0 ^ 2 + c1 ^ 2 = 1)
    (hza : (z0 - r * a0) ^ 2 + (z1 - r * a1) ^ 2 = 1)
    (hzc : (z0 - r * c0) ^ 2 + (z1 - r * c1) ^ 2 = 1)
    (hs : 0 < (a0 * z1 - a1 * z0) * (c0 * z1 - c1 * z0)) : a0 = c0 ∧ a1 = c1 := by
  have hdot : a0 * z0 + a1 * z1 = c0 * z0 + c1 * z1 := by
    have h : 2 * r * ((a0 * z0 + a1 * z1) - (c0 * z0 + c1 * z1)) = 0 := by
      linear_combination r ^ 2 * ha - hza - r ^ 2 * hc + hzc
    have h2r : 2 * r ≠ 0 := by positivity
    linarith [(mul_eq_zero.1 h).resolve_left h2r]
  have hsq : (a0 * z1 - a1 * z0) ^ 2 = (c0 * z1 - c1 * z0) ^ 2 := by
    have e1 : (a0 * z1 - a1 * z0) ^ 2 + (a0 * z0 + a1 * z1) ^ 2 = z0 ^ 2 + z1 ^ 2 := by
      linear_combination (z0 ^ 2 + z1 ^ 2) * ha
    have e2 : (c0 * z1 - c1 * z0) ^ 2 + (c0 * z0 + c1 * z1) ^ 2 = z0 ^ 2 + z1 ^ 2 := by
      linear_combination (z0 ^ 2 + z1 ^ 2) * hc
    rw [hdot] at e1
    linarith
  have hXY : a0 * z1 - a1 * z0 = c0 * z1 - c1 * z0 := by
    have h := mul_eq_zero.1 (show ((a0 * z1 - a1 * z0) - (c0 * z1 - c1 * z0)) *
        ((a0 * z1 - a1 * z0) + (c0 * z1 - c1 * z0)) = 0 by linear_combination hsq)
    rcases h with h | h
    · linarith
    · have hY : c0 * z1 - c1 * z0 = -(a0 * z1 - a1 * z0) := by linarith
      rw [hY] at hs
      nlinarith [sq_nonneg (a0 * z1 - a1 * z0)]
  have hz : z0 ^ 2 + z1 ^ 2 ≠ 0 := by
    intro h
    have h0 : z0 = 0 := by nlinarith [sq_nonneg z0, sq_nonneg z1]
    have h1 : z1 = 0 := by nlinarith [sq_nonneg z0, sq_nonneg z1]
    rw [h0, h1] at hs
    simp at hs
  have e0 : (z0 ^ 2 + z1 ^ 2) * a0 = (z0 ^ 2 + z1 ^ 2) * c0 := by
    linear_combination z0 * hdot + z1 * hXY
  have e1 : (z0 ^ 2 + z1 ^ 2) * a1 = (z0 ^ 2 + z1 ^ 2) * c1 := by
    linear_combination z1 * hdot - z0 * hXY
  exact ⟨mul_left_cancel₀ hz e0, mul_left_cancel₀ hz e1⟩

/-- The pair map `(e, v) ↦ y + r e + v` in the coordinates of `Fin 2 → ℝ`. -/
noncomputable def pairMap (y : Plane) (r : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  WithLp.ofLp (y + r • unitVec (x 0) + unitVec (x 1))

theorem pairMap_apply (y : Plane) (r : ℝ) (x : Fin 2 → ℝ) :
    pairMap y r x = ![y 0 + r * cos (x 0) + cos (x 1), y 1 + r * sin (x 0) + sin (x 1)] := by
  ext i
  fin_cases i <;> simp [pairMap, unitVec]

/-- The derivative of the pair map, as a matrix. -/
noncomputable def pairMapDeriv (r : ℝ) (x : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin' !![-(r * sin (x 0)), -sin (x 1); r * cos (x 0), cos (x 1)])

/-- The Jacobian determinant of the pair map is `r sin (v - e)`. -/
theorem pairMapDeriv_det (r : ℝ) (x : Fin 2 → ℝ) :
    (pairMapDeriv r x).det = r * sin (x 1 - x 0) := by
  rw [pairMapDeriv, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin',
    Matrix.det_fin_two_of, sin_sub]
  ring

theorem hasFDerivAt_pairMap (y : Plane) (r : ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (pairMap y r) (pairMapDeriv r x) x := by
  have hf : pairMap y r = fun x : Fin 2 → ℝ =>
      ![y 0 + r * cos (x 0) + cos (x 1), y 1 + r * sin (x 0) + sin (x 1)] :=
    funext (pairMap_apply y r)
  rw [hf]
  refine hasFDerivAt_pi'' fun i => ?_
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0 x
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 1 x
  fin_cases i
  · have h := ((h0.cos.const_mul r).const_add (y 0)).add h1.cos
    refine HasFDerivAt.congr_fderiv
      (h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)) ?_
    · simp
    · refine ContinuousLinearMap.ext fun v => ?_
      simp [pairMapDeriv, dotProduct, Fin.sum_univ_two]
      ring
  · have h := ((h0.sin.const_mul r).const_add (y 1)).add h1.sin
    refine HasFDerivAt.congr_fderiv
      (h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)) ?_
    · simp
    · refine ContinuousLinearMap.ext fun v => ?_
      simp [pairMapDeriv, dotProduct, Fin.sum_univ_two]
      ring

/-- The two sign sets of `(0, 2π]²` on which the pair map is injective. -/
def pairSignSet (ε : ℝ) : Set (Fin 2 → ℝ) :=
  {x | x 0 ∈ Set.Ioc 0 (2 * π) ∧ x 1 ∈ Set.Ioc 0 (2 * π) ∧ 0 < ε * sin (x 1 - x 0)}

theorem measurableSet_pairSignSet (ε : ℝ) : MeasurableSet (pairSignSet ε) := by
  have hm : Measurable fun x : Fin 2 → ℝ => ε * sin (x 1 - x 0) :=
    (by fun_prop : Continuous fun x : Fin 2 → ℝ => ε * sin (x 1 - x 0)).measurable
  exact (measurableSet_Ioc.preimage (measurable_pi_apply 0)).inter
    ((measurableSet_Ioc.preimage (measurable_pi_apply 1)).inter
      (measurableSet_lt measurable_const hm))

theorem injOn_pairMap (y : Plane) {r : ℝ} (hr : 0 < r) (ε : ℝ) :
    Set.InjOn (pairMap y r) (pairSignSet ε) := by
  intro x hx x' hx' hxx
  rw [pairMap_apply, pairMap_apply] at hxx
  have h0 := congrFun hxx 0
  have h1 := congrFun hxx 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hz0 : r * cos (x 0) + cos (x 1) = r * cos (x' 0) + cos (x' 1) := by linarith
  have hz1 : r * sin (x 0) + sin (x 1) = r * sin (x' 0) + sin (x' 1) := by linarith
  have hp : 0 < sin (x 1 - x 0) * sin (x' 1 - x' 0) := by
    have h := mul_pos hx.2.2 hx'.2.2
    have e : ε * sin (x 1 - x 0) * (ε * sin (x' 1 - x' 0)) =
        ε ^ 2 * (sin (x 1 - x 0) * sin (x' 1 - x' 0)) := by ring
    rw [e] at h
    exact pos_of_mul_pos_right h (sq_nonneg ε)
  have key := eq_of_dist_eq_one (r := r) (a0 := cos (x 0)) (a1 := sin (x 0))
    (c0 := cos (x' 0)) (c1 := sin (x' 0)) (z0 := r * cos (x 0) + cos (x 1))
    (z1 := r * sin (x 0) + sin (x 1)) hr (cos_sq_add_sin_sq _) (cos_sq_add_sin_sq _)
    (by linear_combination cos_sq_add_sin_sq (x 1))
    (by
      rw [hz0, hz1]
      linear_combination cos_sq_add_sin_sq (x' 1))
    (by
      have hX : cos (x 0) * (r * sin (x 0) + sin (x 1)) - sin (x 0) * (r * cos (x 0) + cos (x 1))
          = sin (x 1 - x 0) := by
        rw [sin_sub]
        ring
      have hY : cos (x' 0) * (r * sin (x 0) + sin (x 1)) -
          sin (x' 0) * (r * cos (x 0) + cos (x 1)) = sin (x' 1 - x' 0) := by
        rw [hz0, hz1, sin_sub]
        ring
      rw [hX, hY]
      exact hp)
  have e0 : x 0 = x' 0 := eq_of_cos_sin_eq hx.1 hx'.1 key.1 key.2
  have hc1 : cos (x 1) = cos (x' 1) := by rw [key.1] at hz0; linarith
  have hs1 : sin (x 1) = sin (x' 1) := by rw [key.2] at hz1; linarith
  have e1 : x 1 = x' 1 := eq_of_cos_sin_eq hx.2.1 hx'.2.1 hc1 hs1
  funext i
  fin_cases i
  · exact e0
  · exact e1

/-- On each sign set the pair map pulls a null set back to a null set (change of variables). -/
theorem volume_pairSignSet_inter_preimage (y : Plane) {r : ℝ} (hr : 0 < r) (ε : ℝ)
    {N : Set (Fin 2 → ℝ)} (hN : MeasurableSet N) (h0 : volume N = 0) :
    volume (pairSignSet ε ∩ pairMap y r ⁻¹' N) = 0 := by
  have hs := measurableSet_pairSignSet ε
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun x _ => (hasFDerivAt_pairMap y r x).hasFDerivWithinAt) (injOn_pairMap y hr ε)
    (N.indicator 1)
  have hle : ∫⁻ x in pairMap y r '' pairSignSet ε, N.indicator 1 x ∂volume = 0 := by
    refine le_antisymm ?_ zero_le
    calc _ ≤ ∫⁻ x, N.indicator 1 x ∂volume := setLIntegral_le_lintegral _ _
      _ = 0 := by rw [lintegral_indicator_one hN, h0]
  rw [hle] at hcov
  simp_rw [pairMapDeriv_det] at hcov
  have hG : Measurable (pairMap y r) :=
    (continuous_iff_continuousAt.2 fun x => (hasFDerivAt_pairMap y r x).continuousAt).measurable
  have hmeas : Measurable fun x : Fin 2 → ℝ =>
      ENNReal.ofReal |r * sin (x 1 - x 0)| * N.indicator 1 (pairMap y r x) :=
    ((by fun_prop : Continuous fun x : Fin 2 → ℝ => |r * sin (x 1 - x 0)|).measurable
      |>.ennreal_ofReal).mul ((measurable_one.indicator hN).comp hG)
  rw [eq_comm, lintegral_eq_zero_iff hmeas] at hcov
  rw [Set.inter_comm, ← Measure.restrict_apply' hs, measure_eq_zero_iff_ae_notMem]
  filter_upwards [hcov, ae_restrict_mem hs] with x hx hxs hxN
  have hsin : sin (x 1 - x 0) ≠ 0 := by
    intro h
    have := hxs.2.2
    rw [h, mul_zero] at this
    exact lt_irrefl 0 this
  have hpos : 0 < |r * sin (x 1 - x 0)| := abs_pos.2 (mul_ne_zero hr.ne' hsin)
  simp only [Pi.zero_apply, Set.mem_preimage] at hx hxN
  rw [Set.indicator_of_mem hxN, Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero] at hx
  exact absurd hx (not_le.2 hpos)

/-- The parallel locus `{sin (v - e) = 0}` is null in the plane of angle pairs. -/
theorem prod_sin_sub_eq_zero_null :
    (volume.prod volume : Measure (ℝ × ℝ)) {p | sin (p.2 - p.1) = 0} = 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | sin (p.2 - p.1) = 0} :=
    measurableSet_eq_fun (continuous_sin.measurable.comp (measurable_snd.sub measurable_fst))
      measurable_const
  rw [Measure.measure_prod_null hm]
  refine ae_of_all _ fun e => ?_
  have hc : (Prod.mk e ⁻¹' {p : ℝ × ℝ | sin (p.2 - p.1) = 0}).Countable := by
    refine (Set.countable_range fun k : ℤ => e + k * π).mono ?_
    intro v hv
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hv
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hv
    exact ⟨k, by linarith⟩
  simpa using hc.measure_zero _

/-- The pair map pulls plane-null sets back to null sets of angle pairs. -/
theorem angle_prod_pair_null (y : Plane) {r : ℝ} (hr : 0 < r) {N : Set Plane}
    (hN : MeasurableSet N) (h0 : volume N = 0) :
    (angleMeasure.prod angleMeasure) {p : ℝ × ℝ | y + r • unitVec p.1 + unitVec p.2 ∈ N} = 0 := by
  have hG : Continuous fun p : ℝ × ℝ => y + r • unitVec p.1 + unitVec p.2 :=
    (continuous_const.add ((continuous_unitVec.comp continuous_fst).const_smul r)).add
      (continuous_unitVec.comp continuous_snd)
  have hT : MeasurableSet {p : ℝ × ℝ | y + r • unitVec p.1 + unitVec p.2 ∈ N} :=
    hN.preimage hG.measurable
  have hvp := PiLp.volume_preserving_toLp (Fin 2)
  have hN₀ : MeasurableSet (WithLp.toLp 2 ⁻¹' N : Set (Fin 2 → ℝ)) := hN.preimage hvp.measurable
  have h0₀ : volume (WithLp.toLp 2 ⁻¹' N : Set (Fin 2 → ℝ)) = 0 := by
    rw [hvp.measure_preimage hN.nullMeasurableSet]
    exact h0
  have hmap : (volume.prod volume : Measure (ℝ × ℝ)) =
      Measure.map MeasurableEquiv.finTwoArrow volume :=
    (volume_preserving_finTwoArrow ℝ).map_eq.symm
  have hsign : ∀ ε : ℝ, (volume.prod volume : Measure (ℝ × ℝ))
      {p | p.1 ∈ Set.Ioc 0 (2 * π) ∧ p.2 ∈ Set.Ioc 0 (2 * π) ∧ 0 < ε * sin (p.2 - p.1) ∧
        y + r • unitVec p.1 + unitVec p.2 ∈ N} = 0 := by
    intro ε
    rw [hmap, MeasurableEquiv.map_apply]
    refine measure_mono_null (fun x hx => ?_) (volume_pairSignSet_inter_preimage y hr ε hN₀ h0₀)
    obtain ⟨h1, h2, h3, h4⟩ := hx
    refine ⟨⟨h1, h2, h3⟩, ?_⟩
    change WithLp.toLp 2 (WithLp.ofLp (y + r • unitVec (x 0) + unitVec (x 1))) ∈ N
    simpa using h4
  rw [angleMeasure, Measure.prod_restrict, Measure.restrict_apply hT]
  refine measure_mono_null (fun p hp => ?_)
    (measure_union_null (measure_union_null prod_sin_sub_eq_zero_null (hsign 1)) (hsign (-1)))
  obtain ⟨hpN, hp1, hp2⟩ := hp
  rcases lt_trichotomy (sin (p.2 - p.1)) 0 with h | h | h
  · exact Or.inr ⟨hp1, hp2, by linarith, hpN⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr ⟨hp1, hp2, by linarith, hpN⟩)

/-- Sec. 5.1 for an almost everywhere measurable colouring: almost every point is typical. -/
theorem ae_isTypical_of_aemeasurable {k : ℕ} {c : Plane → Fin k}
    (hc : AEMeasurable c (volume : Measure Plane)) :
    ∀ᵐ p ∂(volume : Measure Plane), IsTypical c p := by
  have hset : ∀ (i : Fin k) (s : Set Plane),
      volume (c ⁻¹' {i} ∩ s) = volume (hc.mk c ⁻¹' {i} ∩ s) := by
    intro i s
    refine measure_congr (Filter.eventuallyEq_set.2 ?_)
    filter_upwards [hc.ae_eq_mk] with x hx
    simp [hx]
  filter_upwards [ae_isTypical hc.measurable_mk, hc.ae_eq_mk] with p hp hcp
  unfold IsTypical at hp ⊢
  simpa only [hset, hcp] using hp

/-- For a weak measurable colouring and a typical circle sampling `(y, r)`, `r > 0`, the two ends of
almost every angle pair `(e, v)` carry different labels. -/
theorem IsWeakMeasurableColouring.ae_ne_of_isTypicalCircleSampling {k : ℕ} {c : Plane → Fin k}
    (hc : IsWeakMeasurableColouring c) {y : Plane} {r : ℝ} (hr : 0 < r)
    (hs : IsTypicalCircleSampling c y r) :
    ∀ᵐ p ∂(angleMeasure.prod angleMeasure),
      c (y + r • unitVec p.1) ≠ c (y + r • unitVec p.1 + unitVec p.2) := by
  obtain ⟨N, hNsub, hNm, hN0⟩ :=
    exists_measurable_superset_of_null (ae_iff.1 (ae_isTypical_of_aemeasurable hc.1))
  have h1 : ∀ᵐ p ∂(angleMeasure.prod angleMeasure), IsTypical c (y + r • unitVec p.1) := by
    rw [ae_iff]
    have e : {p : ℝ × ℝ | ¬IsTypical c (y + r • unitVec p.1)} =
        {t | ¬IsTypical c (y + r • unitVec t)} ×ˢ Set.univ := by
      ext p
      simp
    rw [e, Measure.prod_prod, ae_iff.1 hs, zero_mul]
  have h2 : ∀ᵐ p ∂(angleMeasure.prod angleMeasure), y + r • unitVec p.1 + unitVec p.2 ∉ N := by
    rw [ae_iff]
    simpa only [not_not] using angle_prod_pair_null y hr hNm hN0
  filter_upwards [h1, h2] with p hp1 hp2
  have hp2' : IsTypical c (y + r • unitVec p.1 + unitVec p.2) := by
    by_contra h
    exact hp2 (hNsub h)
  exact hc.ne_of_isTypical hp1 hp2' (dist_add_unitVec _ _)

theorem IsWeakMeasurableColouring.ae_classIndicator_mul_eq_zero {k : ℕ} {c : Plane → Fin k}
    (hc : IsWeakMeasurableColouring c) {y : Plane} {r : ℝ} (hr : 0 < r)
    (hs : IsTypicalCircleSampling c y r) (i : Fin k) :
    ∀ᵐ p ∂(angleMeasure.prod angleMeasure),
      classIndicator c i (y + r • unitVec p.1) *
        classIndicator c i (y + r • unitVec p.1 + unitVec p.2) = 0 := by
  filter_upwards [hc.ae_ne_of_isTypicalCircleSampling hr hs] with p hp
  unfold classIndicator
  split_ifs with h1 h2 <;> simp_all

end HadwigerNelsonSeven

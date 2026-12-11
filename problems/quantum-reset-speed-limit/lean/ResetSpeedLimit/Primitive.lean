import Mathlib

/-!
# Primitives of integrable functions

`IsPrimitive T x X` says that `X` is a primitive of the integrable function `x` on `[0,T]`. A
primitive is absolutely continuous; products and exponentials of primitives are primitives.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace ResetSpeedLimit

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- `X` is a primitive of the integrable function `x` on `[0,T]`. -/
def IsPrimitive (T : ℝ) (x X : ℝ → E) : Prop :=
  IntervalIntegrable x volume 0 T ∧ ∀ t ∈ Icc 0 T, X t = X 0 + ∫ s in (0 : ℝ)..t, x s

omit [CompleteSpace E] [NormedSpace ℝ E] [CompleteSpace F] [NormedSpace ℝ F]
  [CompleteSpace G] [NormedSpace ℝ G] in
/-- Absolute continuity is inherited through a Lipschitz domination by two curves. -/
theorem absolutelyContinuous_of_dist_le {a b C : ℝ} {X : ℝ → E} {Y : ℝ → F} {Z : ℝ → G}
    (hX : AbsolutelyContinuousOnInterval X a b) (hY : AbsolutelyContinuousOnInterval Y a b)
    (h : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc a b,
      dist (Z s) (Z t) ≤ C * (dist (X s) (X t) + dist (Y s) (Y t))) :
    AbsolutelyContinuousOnInterval Z a b := by
  have hs : Tendsto (fun E : ℕ × (ℕ → ℝ × ℝ) => C *
      ((∑ i ∈ Finset.range E.1, dist (X (E.2 i).1) (X (E.2 i).2)) +
        ∑ i ∈ Finset.range E.1, dist (Y (E.2 i).1) (Y (E.2 i).2)))
      (AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
        𝓟 (AbsolutelyContinuousOnInterval.disjWithin a b)) (𝓝 0) := by
    simpa using (Tendsto.add hX hY).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun E => ?_) ?_ hs
  · exact Finset.sum_nonneg fun i _ => dist_nonneg
  · refine eventually_inf_principal.2 (Eventually.of_forall fun E hE => ?_)
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => h _ (hE.1 i hi).1 _ (hE.1 i hi).2

namespace IsPrimitive

variable {T : ℝ} {x X : ℝ → E} {y Y : ℝ → F}

omit [CompleteSpace E] in
theorem mono_int (h : IsPrimitive T x X) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable x volume s t :=
  h.1.mono_set (by
    rw [uIcc_of_le (hs.1.trans hs.2)]
    exact uIcc_subset_Icc hs ht)

omit [CompleteSpace E] in
theorem sub_eq (h : IsPrimitive T x X) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    X t - X s = ∫ u in s..t, x u := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hs.1.trans hs.2⟩
  rw [h.2 t ht, h.2 s hs, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (h.mono_int h0 ht) (h.mono_int h0 hs)]

omit [CompleteSpace E] in
/-- A primitive is absolutely continuous. -/
theorem ac (h : IsPrimitive T x X) (hT : 0 ≤ T) : AbsolutelyContinuousOnInterval X 0 T := by
  have g := h.1.norm.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  refine absolutelyContinuous_of_dist_le (C := 1) g g fun s hs t ht => ?_
  rw [uIcc_of_le hT] at hs ht
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  rw [dist_comm, dist_eq_norm, h.sub_eq hs ht, one_mul]
  have e : dist (∫ v in (0 : ℝ)..s, ‖x v‖) (∫ v in (0 : ℝ)..t, ‖x v‖) =
      |∫ v in s..t, ‖x v‖| := by
    rw [dist_comm, Real.dist_eq, intervalIntegral.integral_interval_sub_left
      (h.mono_int h0 ht).norm (h.mono_int h0 hs).norm]
  rw [e]
  have := intervalIntegral.norm_integral_le_abs_integral_norm (f := x) (a := s) (b := t)
    (μ := volume)
  have p := abs_nonneg (∫ v in s..t, ‖x v‖)
  linarith

omit [CompleteSpace E] in
theorem continuousOn (h : IsPrimitive T x X) (hT : 0 ≤ T) : ContinuousOn X (Icc 0 T) := by
  have := (h.ac hT).continuousOn
  rwa [uIcc_of_le hT] at this

/-- A primitive is differentiable almost everywhere. -/
theorem ae_hasDerivAt (h : IsPrimitive T x X) (hT : 0 ≤ T) :
    ∀ᵐ t, t ∈ Icc 0 T → HasDerivAt X (x t) t := by
  have n0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have nT : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
  filter_upwards [h.1.ae_hasDerivAt_integral, n0, nT] with t ht h0 hT' hmem
  have hm : t ∈ uIcc 0 T := by rwa [uIcc_of_le hT]
  refine ((ht hm 0 left_mem_uIcc).const_add (X 0)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne hmem.1 h0.symm) (lt_of_le_of_ne hmem.2 hT')]
    with s hs
  exact h.2 s (Ioo_subset_Icc_self hs)

/-- An absolutely continuous curve is a primitive of its almost everywhere derivative. -/
theorem of_ac (hT : 0 ≤ T) (hX : AbsolutelyContinuousOnInterval X 0 T)
    (hx : IntervalIntegrable x volume 0 T) (hd : ∀ᵐ t, t ∈ Icc 0 T → HasDerivAt X (x t) t) :
    IsPrimitive T x X := by
  refine ⟨hx, ?_⟩
  have p : IsPrimitive T x fun t => ∫ s in (0 : ℝ)..t, x s := ⟨hx, fun t _ => by simp⟩
  have hc : AbsolutelyContinuousOnInterval (fun t => X t - ∫ s in (0 : ℝ)..t, x s) 0 T :=
    hX.fun_sub (p.ac hT)
  obtain ⟨C, hC⟩ := hc.const_of_ae_hasDerivAt_zero (by
    filter_upwards [hd, p.ae_hasDerivAt hT] with t h1 h2 ht
    rw [uIcc_of_le hT] at ht
    simpa using (h1 ht).fun_sub (h2 ht))
  rw [uIcc_of_le hT] at hC
  intro t ht
  have h0 := hC 0 ⟨le_rfl, hT⟩
  have h1 := hC t ht
  simp only [intervalIntegral.integral_same, sub_zero] at h0
  rw [h0, ← h1, sub_add_cancel]

omit [CompleteSpace E] in
theorem congr (h : IsPrimitive T x X) {x' : ℝ → E} (hT : 0 ≤ T)
    (e : ∀ᵐ t, t ∈ Icc 0 T → x t = x' t) : IsPrimitive T x' X := by
  have e' : ∀ᵐ t, t ∈ uIoc 0 T → x t = x' t := by
    filter_upwards [e] with t ht hm
    rw [uIoc_of_le hT] at hm
    exact ht (Ioc_subset_Icc_self hm)
  refine ⟨h.1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 e'), fun t ht => ?_⟩
  rw [h.2 t ht]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [e] with s hs hm
  rw [uIoc_of_le ht.1] at hm
  exact hs ⟨hm.1.le, hm.2.trans ht.2⟩

omit [CompleteSpace E] in
theorem congr_curve (h : IsPrimitive T x X) (hT : 0 ≤ T) {X' : ℝ → E}
    (e : ∀ t ∈ Icc 0 T, X t = X' t) : IsPrimitive T x X' :=
  ⟨h.1, fun t ht => by rw [← e t ht, ← e 0 ⟨le_rfl, hT⟩, h.2 t ht]⟩

theorem clm (h : IsPrimitive T x X) (L : E →L[ℝ] F) :
    IsPrimitive T (fun t => L (x t)) fun t => L (X t) := by
  have i : IntervalIntegrable (fun t => L (x t)) volume 0 T :=
    ⟨L.integrable_comp h.1.1, L.integrable_comp h.1.2⟩
  refine ⟨i, fun t ht => ?_⟩
  beta_reduce
  rw [h.2 t ht, map_add, L.intervalIntegral_comp_comm (h.mono_int ⟨le_rfl, ht.1.trans ht.2⟩ ht)]

omit [CompleteSpace E] in
theorem const (T : ℝ) (c : E) : IsPrimitive T (fun _ => 0) fun _ => c := ⟨by simp, by simp⟩

omit [CompleteSpace E] in
theorem add (h : IsPrimitive T x X) {x' X' : ℝ → E} (h' : IsPrimitive T x' X') :
    IsPrimitive T (fun t => x t + x' t) fun t => X t + X' t := by
  refine ⟨h.1.add h'.1, fun t ht => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  beta_reduce
  rw [h.2 t ht, h'.2 t ht,
    intervalIntegral.integral_add (h.mono_int h0 ht) (h'.mono_int h0 ht)]
  abel

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] in
theorem integrable_bilin (hT : 0 ≤ T) (B : E →L[ℝ] F →L[ℝ] G)
    (hx : IntervalIntegrable x volume 0 T) (hY : ContinuousOn Y (Icc 0 T)) :
    IntervalIntegrable (fun t => B (x t) (Y t)) volume 0 T := by
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hY
  rw [intervalIntegrable_iff, uIoc_of_le hT] at hx ⊢
  have m : AEStronglyMeasurable Y (volume.restrict (Ioc 0 T)) :=
    (hY.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine (hx.norm.const_mul (‖B‖ * N)).mono' (B.aestronglyMeasurable_comp₂ hx.1 m) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hN' := hN t (Ioc_subset_Icc_self ht)
  calc _ ≤ ‖B‖ * ‖x t‖ * ‖Y t‖ := B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * ‖x t‖ * N := by gcongr
    _ = _ := by ring

/-- The product rule. -/
theorem bilin (hT : 0 ≤ T) (h : IsPrimitive T x X) (h' : IsPrimitive T y Y)
    (B : E →L[ℝ] F →L[ℝ] G) :
    IsPrimitive T (fun t => B (x t) (Y t) + B (X t) (y t)) fun t => B (X t) (Y t) := by
  have cX := (h.ac hT).continuousOn
  have cY := (h'.ac hT).continuousOn
  obtain ⟨M, hM⟩ := (h.ac hT).exists_bound
  obtain ⟨N, hN⟩ := (h'.ac hT).exists_bound
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 left_mem_uIcc)
  have N0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 left_mem_uIcc)
  apply of_ac hT
  · refine absolutelyContinuous_of_dist_le (C := ‖B‖ * (M + N)) (h.ac hT) (h'.ac hT)
      fun s hs t ht => ?_
    have e : B (X s) (Y s) - B (X t) (Y t) = B (X s - X t) (Y s) + B (X t) (Y s - Y t) := by
      simp
    rw [dist_eq_norm, e, dist_eq_norm, dist_eq_norm]
    have h1 : ‖B (X s - X t) (Y s)‖ ≤ ‖B‖ * ‖X s - X t‖ * N :=
      (B.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left (hN s hs) (by positivity))
    have h2 : ‖B (X t) (Y s - Y t)‖ ≤ ‖B‖ * M * ‖Y s - Y t‖ :=
      (B.le_opNorm₂ _ _).trans (by gcongr; exact hM t ht)
    have n1 : 0 ≤ ‖B‖ * ‖X s - X t‖ * M := by positivity
    have n2 : 0 ≤ ‖B‖ * ‖Y s - Y t‖ * N := by positivity
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by nlinarith
  · rw [uIcc_of_le hT] at cX cY
    exact (integrable_bilin hT B h.1 cY).add (integrable_bilin hT B.flip h'.1 cX)
  · filter_upwards [h.ae_hasDerivAt hT, h'.ae_hasDerivAt hT] with t h1 h2 ht
    have b := B.isBoundedBilinearMap.hasFDerivAt (X t, Y t)
    have := b.comp_hasDerivAt t ((h1 ht).prodMk (h2 ht))
    refine this.congr_deriv ?_
    simp [IsBoundedBilinearMap.deriv_apply, add_comm]

/-- The exponential of a primitive. -/
theorem exp (hT : 0 ≤ T) {k K : ℝ → ℝ} (h : IsPrimitive T k K) :
    IsPrimitive T (fun t => Real.exp (K t) * k t) fun t => Real.exp (K t) := by
  obtain ⟨M, hM⟩ := (h.ac hT).exists_bound
  apply of_ac hT
  · obtain ⟨C, hC⟩ := (Real.contDiff_exp.contDiffOn (s := Icc (-M) M) (n := 1)
      ).exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
    refine absolutelyContinuous_of_dist_le (C := C) (h.ac hT) (h.ac hT) fun s hs t ht => ?_
    have := hC.dist_le_mul _ (abs_le.1 (hM s hs)) _ (abs_le.1 (hM t ht))
    refine this.trans ?_
    have n : 0 ≤ (C : ℝ) * dist (K s) (K t) := by positivity
    linarith
  · exact h.1.continuousOn_mul (Real.continuous_exp.comp_continuousOn (h.ac hT).continuousOn)
  · filter_upwards [h.ae_hasDerivAt hT] with t h1 ht
    exact (h1 ht).exp

end IsPrimitive

end ResetSpeedLimit

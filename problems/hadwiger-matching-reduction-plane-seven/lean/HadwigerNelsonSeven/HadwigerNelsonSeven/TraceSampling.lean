import HadwigerNelsonSeven.TraceVector

set_option autoImplicit false

/-!
# Typical points, typical circle samplings and nonempty trace families

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Sec. 5.1:

> Call a point typical if it has density one of its actual color. Typical points form a conull set.

> Call (y, r), with y ∈ R2 and r > 0, a typical circle sampling if y + re is typical for almost
> every e ∈ S. For each fixed r, this holds for almost every y by Fubini and translation
> invariance of plane measure.

> Typical samplings with radius one can be chosen at centers approaching any prescribed x.
> [...] Thus W x is nonempty.

Definition 5.1 forms `W_x` from typical circle samplings `(yn, rn)`, `yn → x`, `rn → 1`;
"Constant sequences are permitted".

For a measurable colouring `c`: almost every point is typical (`ae_isTypical`, from the density
theorem `Besicovitch.ae_tendsto_measure_inter_div` applied to each colour class); for every radius
`r`, almost every centre gives a typical circle sampling (`ae_isTypicalCircleSampling`: the atypical
set has a measurable null hull, each of its translates is null, and the two almost-everywhere
quantifiers commute by Tonelli, `Measure.ae_ae_comm`); hence centres of typical samplings of radius
one accumulate at every point (`exists_typicalCircleSampling_tendsto`). The trace family
`traceSet μ hc x` is Definition 5.1 over `L²(μ; ℝᵏ)` with weak convergence; its members are
simplex-valued and it is nonempty.
-/

namespace HadwigerNelsonSeven

open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace ENNReal

/-- Sec. 5.1: almost every point is typical for a measurable colouring (density theorem). -/
theorem ae_isTypical {k : ℕ} {c : Plane → Fin k} (hc : Measurable c) :
    ∀ᵐ p ∂(volume : Measure Plane), IsTypical c p := by
  have h : ∀ i : Fin k, ∀ᵐ p ∂(volume : Measure Plane), c p = i → IsTypical c p := by
    intro i
    have hS : MeasurableSet (c ⁻¹' {i}) := hc (measurableSet_singleton i)
    have hd := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure Plane) (c ⁻¹' {i})
    rw [ae_restrict_iff' hS] at hd
    filter_upwards [hd] with p hp hci
    unfold IsTypical
    rw [hci]
    exact hp hci
  filter_upwards [ae_all_iff.2 h] with p hp
  exact hp (c p) rfl

/-- For every radius, almost every centre gives a typical circle sampling. -/
theorem ae_isTypicalCircleSampling {k : ℕ} {c : Plane → Fin k} (hc : Measurable c) (r : ℝ) :
    ∀ᵐ y ∂(volume : Measure Plane), IsTypicalCircleSampling c y r := by
  obtain ⟨N, hN0, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.1 (ae_isTypical hc))
  have hcont : Continuous fun z : Plane × ℝ => z.1 + r • unitVec z.2 :=
    continuous_fst.add ((continuous_unitVec.comp continuous_snd).const_smul r)
  have hmeas : MeasurableSet {z : Plane × ℝ | z.1 + r • unitVec z.2 ∉ N} :=
    (hNm.preimage hcont.measurable).compl
  have hswap : ∀ᵐ t ∂angleMeasure, ∀ᵐ y ∂(volume : Measure Plane), y + r • unitVec t ∉ N := by
    refine ae_of_all _ fun t => ?_
    rw [ae_iff]
    simp only [not_not]
    exact (measure_preimage_add_right (volume : Measure Plane) (r • unitVec t) N).trans hN
  filter_upwards [(Measure.ae_ae_comm hmeas).2 hswap] with y hy
  filter_upwards [hy] with t ht
  by_contra hnt
  exact ht (hN0 hnt)

/-- Centres of typical circle samplings of radius one accumulate at every point. -/
theorem exists_typicalCircleSampling_tendsto {k : ℕ} {c : Plane → Fin k} (hc : Measurable c)
    (x : Plane) :
    ∃ y : ℕ → Plane, Tendsto y atTop (𝓝 x) ∧ ∀ n, IsTypicalCircleSampling c (y n) 1 := by
  have hae := ae_isTypicalCircleSampling hc 1
  have hex : ∀ n : ℕ, ∃ z, dist z x < 1 / ((n : ℝ) + 1) ∧ IsTypicalCircleSampling c z 1 := by
    intro n
    have hpos : (volume : Measure Plane) (Metric.ball x (1 / ((n : ℝ) + 1))) ≠ 0 :=
      (Metric.measure_ball_pos _ _ (by positivity)).ne'
    have : NeBot (ae ((volume : Measure Plane).restrict (Metric.ball x (1 / ((n : ℝ) + 1))))) :=
      ae_neBot.2 fun h => hpos (Measure.restrict_eq_zero.1 h)
    have h1 : ∀ᵐ z ∂(volume : Measure Plane).restrict (Metric.ball x (1 / ((n : ℝ) + 1))),
        z ∈ Metric.ball x (1 / ((n : ℝ) + 1)) := ae_restrict_mem measurableSet_ball
    obtain ⟨z, hz1, hz2⟩ := (h1.and (ae_restrict_of_ae hae)).exists
    exact ⟨z, Metric.mem_ball.1 hz1, hz2⟩
  choose y hy using hex
  refine ⟨y, tendsto_iff_dist_tendsto_zero.2 ?_, fun n => (hy n).2⟩
  exact squeeze_zero (fun n => dist_nonneg) (fun n => (hy n).1.le)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- Definition 5.1 over `L²(μ; ℝᵏ)`: the weak limits of circle traces on typical samplings
`(y n, r n)` with `y n → x`, `r n → 1`. -/
def traceSet (μ : Measure ℝ) [IsFiniteMeasure μ] {k : ℕ} {c : Plane → Fin k} (hc : Measurable c)
    (x : Plane) : Set (Lp (EuclideanSpace ℝ (Fin k)) 2 μ) :=
  {bl | ∃ y : ℕ → Plane, ∃ r : ℕ → ℝ, Tendsto y atTop (𝓝 x) ∧ Tendsto r atTop (𝓝 1) ∧
    (∀ n, 0 < r n ∧ IsTypicalCircleSampling c (y n) (r n)) ∧
    ∀ g, Tendsto (fun n => ⟪traceVec μ hc (y n) (r n), g⟫) atTop (𝓝 ⟪bl, g⟫)}

/-- Every member of the trace family is simplex-valued almost everywhere. -/
theorem simplex_of_mem_traceSet (μ : Measure ℝ) [IsFiniteMeasure μ] {k : ℕ} {c : Plane → Fin k}
    (hc : Measurable c) {x : Plane} {bl : Lp (EuclideanSpace ℝ (Fin k)) 2 μ}
    (hb : bl ∈ traceSet μ hc x) : ∀ᵐ s ∂μ, (∀ i, 0 ≤ bl s i) ∧ ∑ i, bl s i = 1 := by
  obtain ⟨y, r, -, -, -, hw⟩ := hb
  exact simplex_of_weak_limit (fun n => traceVec_simplex μ hc (y n) (r n)) hw

/-- The trace family of a measurable colouring is nonempty at every centre. -/
theorem traceSet_nonempty (μ : Measure ℝ) [IsFiniteMeasure μ] {k : ℕ} {c : Plane → Fin k}
    (hc : Measurable c) (x : Plane) : (traceSet μ hc x).Nonempty := by
  obtain ⟨y, hy, hty⟩ := exists_typicalCircleSampling_tendsto hc x
  obtain ⟨bl, φ, hφ, hw, -⟩ := exists_traceVec_weak_limit μ hc y (fun _ => 1)
  exact ⟨bl, y ∘ φ, fun _ => 1, hy.comp hφ.tendsto_atTop, tendsto_const_nhds,
    fun n => ⟨one_pos, hty (φ n)⟩, hw⟩

end HadwigerNelsonSeven

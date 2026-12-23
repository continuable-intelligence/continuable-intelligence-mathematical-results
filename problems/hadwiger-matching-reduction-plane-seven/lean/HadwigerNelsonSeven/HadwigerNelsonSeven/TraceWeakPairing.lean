import HadwigerNelsonSeven.TraceL2

set_option autoImplicit false

/-!
# The pairing core of Lemma 5.2 in `L²`

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), proof of Lemma 5.2:

> Weak-* convergence of `B_n` then applies to the fixed `L¹(S)` test `∫_S Q(e, v) dσ(v)`. [...]
> Both factors are nonnegative, so their product is zero almost everywhere. [...] Use (5.6) to
> replace the second factor strongly in `L¹`, and then use weak-* convergence of the first factor.
> Nonnegativity gives `b_i(f) 1_{D_i}(s(f)) = 0` almost everywhere.

Both passages (assertions 1 and 3 of Lemma 5.2) have one form over the `L²` trace layer: a
bounded weakly convergent sequence of `ℝ^ι`-valued classes, whose `i`-th coordinate is orthogonal
to a norm convergent sequence of real classes, has a limit whose `i`-th coordinate times the limit
of the second sequence vanishes almost everywhere, once both are nonnegative:
`coord_mul_ae_eq_zero_of_weak`. The coordinate pairing is the inner product of `L²(μ; ℝ^ι)`
against the image of the real class under `t ↦ t • single i 1` (`inner_compLp_single`).
-/

namespace HadwigerNelsonSeven

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

/-- The embedding `t ↦ t • single i 1` of the reals onto the `i`-th axis of `ℝ^ι`. -/
noncomputable def axisMap {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    ℝ →L[ℝ] EuclideanSpace ℝ ι :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))

/-- The `L²` inner product against the `i`-th axis image of a real class is the integral of the
`i`-th coordinate times that class, pointwise almost everywhere. -/
theorem inner_compLp_single_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (i : ι) (f : Lp (EuclideanSpace ℝ ι) 2 μ) (g : Lp ℝ 2 μ) :
    (fun s => ⟪f s, (axisMap i).compLp g s⟫) =ᵐ[μ] fun s => f s i * g s := by
  filter_upwards [(axisMap i).coeFn_compLp g] with s hs
  rw [hs]
  simp only [axisMap, ContinuousLinearMap.toSpanSingleton_apply, inner_smul_right]
  rw [EuclideanSpace.inner_single_right]
  simp [mul_comm]

theorem inner_compLp_single {α : Type*} [MeasurableSpace α] {μ : Measure α} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (i : ι) (f : Lp (EuclideanSpace ℝ ι) 2 μ) (g : Lp ℝ 2 μ) :
    ⟪f, (axisMap i).compLp g⟫ = ∫ s, f s i * g s ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  exact integral_congr_ae (inner_compLp_single_ae i f g)

theorem integrable_coord_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {ι : Type*}
    [Fintype ι] (i : ι) (f : Lp (EuclideanSpace ℝ ι) 2 μ) (g : Lp ℝ 2 μ) :
    Integrable (fun s => f s i * g s) μ := by
  classical
  exact (MeasureTheory.L2.integrable_inner f ((axisMap i).compLp g)).congr
    (inner_compLp_single_ae i f g)

theorem coord_mul_ae_eq_zero_of_weak {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} [Fintype ι] {b : ℕ → Lp (EuclideanSpace ℝ ι) 2 μ}
    {bl : Lp (EuclideanSpace ℝ ι) 2 μ} {M : ℝ} (hb : ∀ n, ‖b n‖ ≤ M)
    (hweak : ∀ g, Tendsto (fun n => ⟪b n, g⟫) atTop (𝓝 ⟪bl, g⟫))
    {G : ℕ → Lp ℝ 2 μ} {Gl : Lp ℝ 2 μ} (hG : Tendsto G atTop (𝓝 Gl)) (i : ι)
    (h0 : ∀ n, ∫ s, b n s i * G n s ∂μ = 0)
    (hbl : ∀ᵐ s ∂μ, 0 ≤ bl s i) (hGl : ∀ᵐ s ∂μ, 0 ≤ Gl s) :
    ∀ᵐ s ∂μ, bl s i * Gl s = 0 := by
  classical
  have hQ : Tendsto (fun n => (axisMap i).compLp (G n)) atTop
      (𝓝 ((axisMap i).compLp Gl)) :=
    ((axisMap i).compLpL 2 μ).continuous.continuousAt.tendsto.comp hG
  have hlim := inner_tendsto_of_weak_of_tendsto hb hweak hQ
  simp_rw [inner_compLp_single, h0] at hlim
  have hint0 : ∫ s, bl s i * Gl s ∂μ = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  have h := mul_ae_eq_zero_of_integral_eq_zero (f := fun s => bl s i) (g := fun s => Gl s)
    hbl hGl (integrable_coord_mul i bl Gl) hint0
  filter_upwards [h] with s hs
  simpa using hs

end HadwigerNelsonSeven

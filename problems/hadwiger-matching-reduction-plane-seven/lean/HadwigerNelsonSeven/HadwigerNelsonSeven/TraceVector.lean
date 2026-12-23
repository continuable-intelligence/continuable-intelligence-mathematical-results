import HadwigerNelsonSeven.Palette
import HadwigerNelsonSeven.TracePalette

set_option autoImplicit false

/-!
# Circle traces as simplex-valued elements of `L²`

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Sec. 5.1, Definition 5.1:

> For each fixed center `x`, let `W_x` be the family of vector functions in `L∞(S; R5)` that can
> be obtained as `b = w∗ − lim (ai(yn + rn e))_i`, `yn → x`, `rn → 1`, where every `(yn, rn)` is a
> typical circle sampling.

In the trace layer over `L²` the vector `(ai(y + r e))_i` of label indicators on the circle of
centre `y` and radius `r` is `traceFun c y r`, the function
`θ ↦ EuclideanSpace.single (c (y + r • unitVec θ)) 1`. For a measurable colouring it is a bounded
measurable function, so it lies in `L²(μ; ℝᵏ)` for every finite measure `μ` on the line of angles
(`memLp_traceFun`); its class `traceVec μ c y r` is simplex-valued almost everywhere
(`traceVec_simplex`). The angular measure `angleMeasure` of Definition 5.1 is finite
(`isFiniteMeasure_angleMeasure`), so all of this applies to it.
-/

namespace HadwigerNelsonSeven

open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace ENNReal

/-- The unit vector at angle `t` depends continuously on `t`. -/
theorem continuous_unitVec : Continuous unitVec := by
  unfold unitVec
  fun_prop

instance isFiniteMeasure_angleMeasure : IsFiniteMeasure angleMeasure := by
  unfold angleMeasure
  exact isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

/-- The vector of label indicators on the circle of centre `y` and radius `r`, as a function of
the angle. -/
noncomputable def traceFun {k : ℕ} (c : Plane → Fin k) (y : Plane) (r : ℝ) (θ : ℝ) :
    EuclideanSpace ℝ (Fin k) :=
  EuclideanSpace.single (c (y + r • unitVec θ)) (1 : ℝ)

theorem measurable_traceFun {k : ℕ} {c : Plane → Fin k} (hc : Measurable c) (y : Plane) (r : ℝ) :
    Measurable (traceFun c y r) := by
  have h1 : Continuous fun θ : ℝ => y + r • unitVec θ :=
    continuous_const.add (continuous_unitVec.const_smul r)
  have h2 : Measurable fun θ : ℝ => c (y + r • unitVec θ) := hc.comp h1.measurable
  have h3 : Measurable fun i : Fin k => EuclideanSpace.single i (1 : ℝ) := measurable_of_finite _
  exact h3.comp h2

theorem norm_traceFun {k : ℕ} (c : Plane → Fin k) (y : Plane) (r θ : ℝ) :
    ‖traceFun c y r θ‖ = 1 := by
  simp [traceFun]

/-- **(membership).** The circle trace of a measurable colouring lies in `L²(μ; ℝᵏ)` for every
finite measure `μ` on the line of angles. -/
theorem memLp_traceFun (μ : Measure ℝ) [IsFiniteMeasure μ] {k : ℕ} {c : Plane → Fin k}
    (hc : Measurable c) (y : Plane) (r : ℝ) : MemLp (traceFun c y r) 2 μ :=
  MemLp.of_bound (measurable_traceFun hc y r).aestronglyMeasurable 1
    (ae_of_all _ fun θ => (norm_traceFun c y r θ).le)

/-- The class of the circle trace in `L²(μ; ℝᵏ)`. -/
noncomputable def traceVec (μ : Measure ℝ) [IsFiniteMeasure μ] {k : ℕ} {c : Plane → Fin k}
    (hc : Measurable c) (y : Plane) (r : ℝ) : Lp (EuclideanSpace ℝ (Fin k)) 2 μ :=
  (memLp_traceFun μ hc y r).toLp _

/-- **(simplex).** The class of the circle trace is simplex-valued almost everywhere. -/
theorem traceVec_simplex (μ : Measure ℝ) [IsFiniteMeasure μ] {k : ℕ} {c : Plane → Fin k}
    (hc : Measurable c) (y : Plane) (r : ℝ) :
    ∀ᵐ s ∂μ, (∀ i, 0 ≤ traceVec μ hc y r s i) ∧ ∑ i, traceVec μ hc y r s i = 1 := by
  filter_upwards [MemLp.coeFn_toLp (memLp_traceFun μ hc y r)] with s hs
  simp only [traceVec, hs, traceFun, PiLp.single_apply]
  refine ⟨fun i => by split_ifs <;> norm_num, ?_⟩
  simp

/-- For every sequence of centres and radii, the circle traces of a measurable colouring have a
weakly convergent subsequence whose limit is simplex-valued. -/
theorem exists_traceVec_weak_limit (μ : Measure ℝ) [IsFiniteMeasure μ] {k : ℕ}
    {c : Plane → Fin k} (hc : Measurable c) (y : ℕ → Plane) (r : ℕ → ℝ) :
    ∃ bl : Lp (EuclideanSpace ℝ (Fin k)) 2 μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ g, Tendsto (fun n => ⟪traceVec μ hc (y (φ n)) (r (φ n)), g⟫) atTop (𝓝 ⟪bl, g⟫)) ∧
      ∀ᵐ s ∂μ, (∀ i, 0 ≤ bl s i) ∧ ∑ i, bl s i = 1 :=
  exists_simplex_weak_limit μ (b := fun n => traceVec μ hc (y n) (r n))
    fun n => traceVec_simplex μ hc (y n) (r n)

end HadwigerNelsonSeven

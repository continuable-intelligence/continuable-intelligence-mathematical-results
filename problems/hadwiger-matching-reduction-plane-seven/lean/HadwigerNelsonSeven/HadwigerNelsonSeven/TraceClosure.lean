import HadwigerNelsonSeven.TraceSampling

set_option autoImplicit false

/-!
# Closure of the trace family under varying centres

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Sec. 5.1, closure property
(5.1) used in Lemma 5.2 and Proposition 5.6: a weak limit of traces at centres `xn → x` is a trace
at `x`, by a diagonal choice of samplings.

In the trace layer over `L²(μ; ℝᵏ)`: `tendsto_inner_of_denseRange` reduces weak convergence of a
bounded sequence of a real inner product space to convergence against a dense sequence (the
functionals `h ↦ ⟪T n, h⟫` are uniformly Lipschitz, hence equicontinuous, and the set where they
converge is closed). `mem_traceSet_of_tendsto` chooses, for the `n`-th trace, one sampling of its
realizing sequence within `1/(n+1)` of the centre `xn`, of the radius one and, against the first
`n + 1` members of a dense sequence of the separable space `L²(μ; ℝᵏ)`, of the trace; the traces are
bounded by the simplex bound.
-/

namespace HadwigerNelsonSeven

open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace ENNReal NNReal

/-- Weak convergence of a bounded sequence is tested on a dense sequence. -/
theorem tendsto_inner_of_denseRange {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℕ → E} {C : ℝ} (hT : ∀ n, ‖T n‖ ≤ C) {bl : E} {g : ℕ → E} (hg : DenseRange g)
    (hk : ∀ j, Tendsto (fun n => ⟪T n, g j⟫) atTop (𝓝 ⟪bl, g j⟫)) (h : E) :
    Tendsto (fun n => ⟪T n, h⟫) atTop (𝓝 ⟪bl, h⟫) := by
  have hL : ∀ n, LipschitzWith C.toNNReal fun v : E => ⟪T n, v⟫ := fun n =>
    LipschitzWith.of_dist_le_mul fun v w => by
      rw [dist_eq_norm, dist_eq_norm, ← inner_sub_right, Real.coe_toNNReal']
      exact (norm_inner_le_norm (T n) (v - w)).trans
        (mul_le_mul_of_nonneg_right ((hT n).trans (le_max_left _ _)) (norm_nonneg _))
  have hcl := (LipschitzWith.uniformEquicontinuous _ _ hL).equicontinuous.isClosed_setOfPred_tendsto
    (l := atTop) ((continuous_const (y := bl)).inner continuous_id)
  have hsub : Set.range g ⊆ {v : E | Tendsto (fun n => ⟪T n, v⟫) atTop (𝓝 ⟪bl, v⟫)} := by
    rintro _ ⟨j, rfl⟩
    exact hk j
  have hall := hcl.closure_subset_iff.2 hsub
  rw [hg.closure_eq] at hall
  exact hall (Set.mem_univ h)

/-- A weak limit of traces at centres `xs n → x` is a trace at `x`. -/
theorem mem_traceSet_of_tendsto (μ : Measure ℝ) [IsFiniteMeasure μ] {k : ℕ} {c : Plane → Fin k}
    (hc : Measurable c) {x : Plane} {xs : ℕ → Plane} (hx : Tendsto xs atTop (𝓝 x))
    {b : ℕ → Lp (EuclideanSpace ℝ (Fin k)) 2 μ} (hb : ∀ n, b n ∈ traceSet μ hc (xs n))
    {bl : Lp (EuclideanSpace ℝ (Fin k)) 2 μ}
    (hw : ∀ g, Tendsto (fun n => ⟪b n, g⟫) atTop (𝓝 ⟪bl, g⟫)) :
    bl ∈ traceSet μ hc x := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨g, hg⟩ := TopologicalSpace.exists_dense_seq (Lp (EuclideanSpace ℝ (Fin k)) 2 μ)
  simp only [traceSet, Set.mem_ofPred_eq] at hb
  choose y r hy hr hpos hwn using hb
  have hev : ∀ n : ℕ, ∀ᶠ m in atTop, dist (y n m) (xs n) < 1 / ((n : ℝ) + 1) ∧
      dist (r n m) 1 < 1 / ((n : ℝ) + 1) ∧ ∀ j ∈ Finset.range (n + 1),
        dist ⟪traceVec μ hc (y n m) (r n m), g j⟫ ⟪b n, g j⟫ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    filter_upwards [Metric.tendsto_nhds.1 (hy n) _ hε, Metric.tendsto_nhds.1 (hr n) _ hε,
      (eventually_all_finset (Finset.range (n + 1))).2
        fun j _ => Metric.tendsto_nhds.1 (hwn n (g j)) _ hε] with m h1 h2 h3
    exact ⟨h1, h2, h3⟩
  choose m hm using fun n => (hev n).exists
  have hbd : ∀ n, ‖traceVec μ hc (y n (m n)) (r n (m n))‖ ≤
      (measureUnivNNReal μ : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * 1 := fun n =>
    Lp.norm_le_of_ae_bound zero_le_one
      ((traceVec_simplex μ hc _ _).mono fun s hs => norm_le_one_of_simplex hs.1 hs.2)
  refine ⟨fun n => y n (m n), fun n => r n (m n), ?_, ?_, fun n => hpos n (m n), ?_⟩
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_triangle _ (xs n) x).trans (add_le_add (hm n).1.le le_rfl)) ?_)
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add (tendsto_iff_dist_tendsto_zero.1 hx)
  · exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hm n).2.1.le) tendsto_one_div_add_atTop_nhds_zero_nat)
  · refine tendsto_inner_of_denseRange hbd hg fun j => ?_
    refine tendsto_of_tendsto_of_dist (hw (g j)) (squeeze_zero' (Eventually.of_forall fun _ =>
      dist_nonneg) (eventually_atTop.2 ⟨j, fun n hn => ?_⟩) tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [dist_comm]
    exact ((hm n).2.2 j (Finset.mem_range.2 (by omega))).le

end HadwigerNelsonSeven

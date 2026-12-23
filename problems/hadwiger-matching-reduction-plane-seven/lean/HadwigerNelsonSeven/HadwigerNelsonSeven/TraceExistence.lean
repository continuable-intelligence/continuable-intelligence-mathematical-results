import Mathlib

set_option autoImplicit false

/-!
# Trace existence in `L²`

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Sec. 5.1, after
Definition 5.1:

> Typical samplings with radius one can be chosen at centers approaching any prescribed x. Their
> bounded vectors have weak-* convergent subsequences, since L1 (S) is separable and the bounded
> ball of its dual is weak-* compact and metrizable. Thus W x is nonempty.

In the trace layer over `L²` the same step is the weak sequential compactness of a closed ball of a
separable real Hilbert space: Riesz representation (`InnerProductSpace.toDual`) carries the ball
onto a ball of the dual, which is weak-* sequentially compact (`WeakDual.isSeqCompact_closedBall`).
The output is the hypothesis `hweak` of `inner_tendsto_of_weak_of_tendsto` (`TraceL2`).
`exists_weak_subseq_L2` states it for vector traces `L²(μ; ℝ⁶)` over a finite measure on the line of
angles.
-/

namespace HadwigerNelsonSeven

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

/-- A bounded sequence of a separable real Hilbert space has a weakly convergent subsequence, whose
limit keeps the bound. -/
theorem exists_weak_subseq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {b : ℕ → E} {M : ℝ}
    (hb : ∀ n, ‖b n‖ ≤ M) :
    ∃ bl : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ‖bl‖ ≤ M ∧
      ∀ g : E, Tendsto (fun n => ⟪b (φ n), g⟫) atTop (𝓝 ⟪bl, g⟫) := by
  set ψ : ℕ → WeakDual ℝ E :=
    fun n => WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℝ E (b n)) with hψ
  have hmem : ∀ n, ψ n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) M := by
    intro n
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, hψ,
      LinearEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map]
    exact hb n
  obtain ⟨a, ha, φ, hφ, hlim⟩ := WeakDual.isSeqCompact_closedBall ℝ E 0 M hmem
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual a), φ, hφ, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_closedBall, dist_zero_right] using ha
  · intro g
    have h := ((WeakDual.eval_continuous g).tendsto a).comp hlim
    have hl : ⟪(InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual a), g⟫ = a g := by
      rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
      rfl
    rw [hl]
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, hψ]
    rw [← InnerProductSpace.toDual_apply_apply]
    rfl

/-- **For vector traces.** Bounded sequences in `L²(μ; ℝ⁶)` over a finite measure on the line of
angles have weakly convergent subsequences. -/
theorem exists_weak_subseq_L2 (μ : Measure ℝ) [IsFiniteMeasure μ]
    {b : ℕ → Lp (EuclideanSpace ℝ (Fin 6)) 2 μ} {M : ℝ} (hb : ∀ n, ‖b n‖ ≤ M) :
    ∃ bl : Lp (EuclideanSpace ℝ (Fin 6)) 2 μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ‖bl‖ ≤ M ∧
      ∀ g : Lp (EuclideanSpace ℝ (Fin 6)) 2 μ,
        Tendsto (fun n => ⟪b (φ n), g⟫) atTop (𝓝 ⟪bl, g⟫) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  exact exists_weak_subseq hb

end HadwigerNelsonSeven

import Mathlib

set_option autoImplicit false

/-!
# Weak limit against a strong limit in a Hilbert space (first lemma of the trace layer in `L²`)

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), proof of Lemma 5.2:

> Use (5.6) to replace the second factor strongly in `L¹`, and then use weak-* convergence of the
> first factor. [...] In particular this passage used a strongly convergent factor against a weak-*
> limit, not a product of two weak-* limits.

In the trace layer over `L²` (traces as weak limits in `L²` instead of weak-* limits in `L^∞`),
this passage is the continuity of the inner product along a bounded weakly convergent sequence
and a norm convergent sequence: `inner_tendsto_of_weak_of_tendsto`. Its two companions:
`mul_ae_eq_zero_of_integral_eq_zero` (nonnegative factors) and `sq_sub_le_abs_sub`,
`integral_sq_sub_le` (for `[0, 1]`-valued factors strong `L¹` convergence is strong `L²`
convergence, so (5.5) and (5.6) feed the `L²` pairing).
-/

namespace HadwigerNelsonSeven

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

/-- A bounded sequence converging weakly (against every vector), paired with a norm convergent
sequence: the inner products converge to the inner product of the limits. -/
theorem inner_tendsto_of_weak_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b Q : ℕ → E} {bl Ql : E} {M : ℝ} (hb : ∀ n, ‖b n‖ ≤ M)
    (hweak : ∀ g : E, Tendsto (fun n => ⟪b n, g⟫) atTop (𝓝 ⟪bl, g⟫))
    (hQ : Tendsto Q atTop (𝓝 Ql)) :
    Tendsto (fun n => ⟪b n, Q n⟫) atTop (𝓝 ⟪bl, Ql⟫) := by
  have hQ0 : Tendsto (fun n => ‖Q n - Ql‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hQ
  have h2 : Tendsto (fun n => ⟪b n, Q n - Ql⟫) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using hQ0.const_mul M)
    calc ‖⟪b n, Q n - Ql⟫‖ ≤ ‖b n‖ * ‖Q n - Ql‖ := norm_inner_le_norm _ _
      _ ≤ M * ‖Q n - Ql‖ := mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _)
  have h := (hweak Ql).add h2
  rw [add_zero] at h
  refine h.congr fun n => ?_
  rw [← inner_add_right, add_sub_cancel]

/-- Nonnegativity: a vanishing integral of a product of two a.e. nonnegative functions makes the
product vanish a.e. (the source's "Both factors are nonnegative, so their product is zero almost
everywhere"). -/
theorem mul_ae_eq_zero_of_integral_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : 0 ≤ᵐ[μ] f) (hg : 0 ≤ᵐ[μ] g) (hint : Integrable (f * g) μ)
    (h : ∫ x, (f * g) x ∂μ = 0) : f * g =ᵐ[μ] 0 := by
  have hnn : 0 ≤ᵐ[μ] f * g := by
    filter_upwards [hf, hg] with x a b
    exact mul_nonneg a b
  exact (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h

/-- Values in `[0, 1]`: the square of a difference is at most its absolute value, so strong `L¹`
convergence of indicator-type factors (the source's (5.5), (5.6)) is strong `L²` convergence. -/
theorem sq_sub_le_abs_sub {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    (a - b) ^ 2 ≤ |a - b| := by
  have h1 : |a - b| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  calc (a - b) ^ 2 = |a - b| * |a - b| := by rw [← sq_abs, sq]
    _ ≤ |a - b| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |a - b| := mul_one _

theorem integral_sq_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1)
    (hint : Integrable (fun x => |f x - g x|) μ) (hint2 : Integrable (fun x => (f x - g x) ^ 2) μ) :
    ∫ x, (f x - g x) ^ 2 ∂μ ≤ ∫ x, |f x - g x| ∂μ :=
  integral_mono hint2 hint fun x => sq_sub_le_abs_sub (hf x) (hg x)

end HadwigerNelsonSeven

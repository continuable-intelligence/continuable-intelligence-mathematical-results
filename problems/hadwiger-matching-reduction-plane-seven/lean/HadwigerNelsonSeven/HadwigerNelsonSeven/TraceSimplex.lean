import Mathlib

set_option autoImplicit false

/-!
# The weak limit of simplex-valued traces is simplex-valued

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Sec. 5.1, after
Definition 5.1:

> Every b ∈ W x has nonnegative coordinates and ∑i bi = 1 almost everywhere, since these
> assertions pass to a weak-* limit by integration against nonnegative test functions.

In the trace layer over `L²` the test functions are the indicator vectors
`indicatorConstLp 2 hA hμA c`, whose inner product with a trace is the set integral
`∫ x in A, ⟪c, b x⟫` (`L2.inner_indicatorConstLp_eq_setIntegral_inner`):
`setIntegral_inner_tendsto_of_weak`. A closed half-space condition `r ≤ ⟪c, b n x⟫` a.e. passes to
the weak limit (`ae_le_inner_of_weak`, by `ae_nonneg_of_forall_setIntegral_nonneg`), hence so does a
hyperplane condition (`ae_eq_inner_of_weak`), and the simplex is the intersection of the half-spaces
`0 ≤ v i` with the hyperplane `∑ i, v i = 1`: `simplex_of_weak_limit`.
-/

namespace HadwigerNelsonSeven

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

section WeakLimit

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weak `L²` convergence passes to the set integrals of a fixed linear functional. -/
theorem setIntegral_inner_tendsto_of_weak {b : ℕ → Lp E 2 μ} {bl : Lp E 2 μ}
    (hw : ∀ g : Lp E 2 μ, Tendsto (fun n => ⟪b n, g⟫) atTop (𝓝 ⟪bl, g⟫))
    (c : E) {A : Set α} (hA : MeasurableSet A) :
    Tendsto (fun n => ∫ x in A, ⟪c, b n x⟫ ∂μ) atTop (𝓝 (∫ x in A, ⟪c, bl x⟫ ∂μ)) := by
  have hμA : μ A ≠ ⊤ := measure_ne_top μ A
  have e : ∀ f : Lp E 2 μ, ⟪f, indicatorConstLp 2 hA hμA c⟫ = ∫ x in A, ⟪c, f x⟫ ∂μ := by
    intro f
    rw [real_inner_comm]
    exact L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ f hA c hμA
  simpa only [e] using hw (indicatorConstLp 2 hA hμA c)

/-- A closed half-space condition holding a.e. along the sequence holds a.e. for the weak limit. -/
theorem ae_le_inner_of_weak {b : ℕ → Lp E 2 μ} {bl : Lp E 2 μ}
    (hw : ∀ g : Lp E 2 μ, Tendsto (fun n => ⟪b n, g⟫) atTop (𝓝 ⟪bl, g⟫))
    (c : E) (r : ℝ) (hb : ∀ n, ∀ᵐ x ∂μ, r ≤ ⟪c, b n x⟫) :
    ∀ᵐ x ∂μ, r ≤ ⟪c, bl x⟫ := by
  have hint : ∀ f : Lp E 2 μ, Integrable (fun x => ⟪c, f x⟫) μ := fun f =>
    ((Lp.memLp f).integrable (by norm_num)).const_inner c
  have h0 : 0 ≤ᵐ[μ] fun x => ⟪c, bl x⟫ - r := by
    refine ae_nonneg_of_forall_setIntegral_nonneg ((hint bl).sub (integrable_const r)) ?_
    intro A hA _
    have key : ∀ f : Lp E 2 μ,
        ∫ x in A, (⟪c, f x⟫ - r) ∂μ = ∫ x in A, ⟪c, f x⟫ ∂μ - μ.real A * r := by
      intro f
      rw [integral_sub (hint f).integrableOn (integrable_const r), setIntegral_const, smul_eq_mul]
    have ht : Tendsto (fun n => ∫ x in A, (⟪c, b n x⟫ - r) ∂μ) atTop
        (𝓝 (∫ x in A, (⟪c, bl x⟫ - r) ∂μ)) := by
      simp_rw [key]
      exact (setIntegral_inner_tendsto_of_weak hw c hA).sub_const _
    exact ge_of_tendsto' ht fun n =>
      integral_nonneg_of_ae (ae_restrict_of_ae ((hb n).mono fun x hx => sub_nonneg.mpr hx))
  filter_upwards [h0] with x hx
  exact sub_nonneg.mp hx

/-- A hyperplane condition holding a.e. along the sequence holds a.e. for the weak limit. -/
theorem ae_eq_inner_of_weak {b : ℕ → Lp E 2 μ} {bl : Lp E 2 μ}
    (hw : ∀ g : Lp E 2 μ, Tendsto (fun n => ⟪b n, g⟫) atTop (𝓝 ⟪bl, g⟫))
    (c : E) (r : ℝ) (hb : ∀ n, ∀ᵐ x ∂μ, ⟪c, b n x⟫ = r) :
    ∀ᵐ x ∂μ, ⟪c, bl x⟫ = r := by
  have h1 := ae_le_inner_of_weak hw c r fun n => (hb n).mono fun x hx => hx.ge
  have h2 := ae_le_inner_of_weak hw (-c) (-r) fun n => (hb n).mono fun x hx => by
    rw [inner_neg_left, hx]
  filter_upwards [h1, h2] with x hx1 hx2
  rw [inner_neg_left, neg_le_neg_iff] at hx2
  exact le_antisymm hx2 hx1

/-- Simplex-valued vector traces have a simplex-valued weak limit in `L²(μ; ℝ^ι)`. -/
theorem simplex_of_weak_limit {ι : Type*} [Fintype ι]
    {b : ℕ → Lp (EuclideanSpace ℝ ι) 2 μ} {bl : Lp (EuclideanSpace ℝ ι) 2 μ}
    (hb : ∀ n, ∀ᵐ s ∂μ, (∀ i, 0 ≤ b n s i) ∧ ∑ i, b n s i = 1)
    (hw : ∀ g, Tendsto (fun n => ⟪b n, g⟫) atTop (𝓝 ⟪bl, g⟫)) :
    ∀ᵐ s ∂μ, (∀ i, 0 ≤ bl s i) ∧ ∑ i, bl s i = 1 := by
  classical
  have hcoord : ∀ (i : ι) (v : EuclideanSpace ℝ ι),
      ⟪EuclideanSpace.single i (1 : ℝ), v⟫ = v i := by
    intro i v
    simp [EuclideanSpace.inner_single_left]
  have hsum : ∀ v : EuclideanSpace ℝ ι,
      ⟪∑ i, EuclideanSpace.single i (1 : ℝ), v⟫ = ∑ i, v i := by
    intro v
    simp [sum_inner, hcoord]
  have hnn : ∀ i, ∀ᵐ s ∂μ, 0 ≤ bl s i := by
    intro i
    have h := ae_le_inner_of_weak hw (EuclideanSpace.single i (1 : ℝ)) 0 fun n =>
      (hb n).mono fun s hs => by rw [hcoord]; exact hs.1 i
    filter_upwards [h] with s hs
    rwa [hcoord] at hs
  have hone := ae_eq_inner_of_weak hw (∑ i, EuclideanSpace.single i (1 : ℝ)) 1 fun n =>
    (hb n).mono fun s hs => by rw [hsum]; exact hs.2
  filter_upwards [ae_all_iff.mpr hnn, hone] with s h1 h2
  exact ⟨h1, by rwa [hsum] at h2⟩

end WeakLimit

end HadwigerNelsonSeven

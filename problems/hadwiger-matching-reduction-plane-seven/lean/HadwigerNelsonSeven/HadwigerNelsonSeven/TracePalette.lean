import HadwigerNelsonSeven.TraceExistence
import HadwigerNelsonSeven.TraceSimplex

set_option autoImplicit false

/-!
# Nonempty trace families and countable essential unions

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Sec. 5.1, after
Definition 5.1:

> Their bounded vectors have weak-* convergent subsequences, since L1 (S) is separable and the
> bounded ball of its dual is weak-* compact and metrizable. Thus W x is nonempty.

> For completeness, the essential union for a fixed label can always be taken over a countable
> subfamily. Let Mi be the supremum of the measures of finite unions of the sets {bi > 0}.

In the trace layer over `L²`: `exists_simplex_weak_limit` gives, for any sequence of simplex-valued
traces, a weakly convergent subsequence with a simplex-valued limit; `exists_countable_essUnion`
gives the essential union of any family of measurable sets of a finite measure space as the union of
a countable subfamily. There the supremum runs over countable subfamilies rather than finite unions.
A countable union of countable subfamilies is again admissible, so the supremum is attained without
continuity from below.
-/

namespace HadwigerNelsonSeven

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal NNReal

/-- A point of the standard simplex has Euclidean norm at most one. -/
theorem norm_le_one_of_simplex {ι : Type*} [Fintype ι] {v : EuclideanSpace ℝ ι}
    (h0 : ∀ i, 0 ≤ v i) (h1 : ∑ i, v i = 1) : ‖v‖ ≤ 1 := by
  have hle : ∀ i, v i ≤ 1 := fun i =>
    h1 ▸ Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  have hsum : ∑ i, ‖v i‖ ^ 2 ≤ 1 := by
    calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, v i := Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs, sq_abs]
          nlinarith [h0 i, hle i]
      _ = 1 := h1
  rw [EuclideanSpace.norm_eq]
  calc √(∑ i, ‖v i‖ ^ 2) ≤ √1 := Real.sqrt_le_sqrt hsum
    _ = 1 := Real.sqrt_one

/-- Simplex-valued traces in `L²(μ; ℝ^ι)` over a finite measure on the line of angles have a weakly
convergent subsequence whose limit is simplex-valued. -/
theorem exists_simplex_weak_limit (μ : Measure ℝ) [IsFiniteMeasure μ] {ι : Type*} [Fintype ι]
    {b : ℕ → Lp (EuclideanSpace ℝ ι) 2 μ}
    (hb : ∀ n, ∀ᵐ s ∂μ, (∀ i, 0 ≤ b n s i) ∧ ∑ i, b n s i = 1) :
    ∃ bl : Lp (EuclideanSpace ℝ ι) 2 μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ g, Tendsto (fun n => ⟪b (φ n), g⟫) atTop (𝓝 ⟪bl, g⟫)) ∧
      ∀ᵐ s ∂μ, (∀ i, 0 ≤ bl s i) ∧ ∑ i, bl s i = 1 := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hn : ∀ n, ‖b n‖ ≤ (measureUnivNNReal μ : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * 1 := fun n =>
    Lp.norm_le_of_ae_bound zero_le_one
      ((hb n).mono fun s hs => norm_le_one_of_simplex hs.1 hs.2)
  obtain ⟨bl, φ, hφ, -, hw⟩ := exists_weak_subseq hn
  exact ⟨bl, φ, hφ, hw, simplex_of_weak_limit (fun n => hb (φ n)) hw⟩

/-- The essential union of a family of measurable sets of a finite measure space is the union of a
countable subfamily: every member lies in it up to a null set. -/
theorem exists_countable_essUnion {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (F : Set (Set α)) (hF : ∀ S ∈ F, MeasurableSet S) :
    ∃ G ⊆ F, G.Countable ∧ ∀ S ∈ F, μ (S \ ⋃₀ G) = 0 := by
  set V : Set ℝ≥0∞ := {m | ∃ G ⊆ F, G.Countable ∧ μ (⋃₀ G) = m} with hV
  have hne : V.Nonempty := ⟨μ (⋃₀ ∅), ∅, Set.empty_subset F, Set.countable_empty, rfl⟩
  have hbdd : BddAbove V :=
    ⟨μ Set.univ, fun m ⟨G, _, _, hm⟩ => hm ▸ measure_mono (Set.subset_univ _)⟩
  obtain ⟨u, -, hlim, hu⟩ := exists_seq_tendsto_sSup hne hbdd
  choose Gs hGF hGc hGu using hu
  set G : Set (Set α) := ⋃ n, Gs n with hG
  have hGsub : G ⊆ F := Set.iUnion_subset hGF
  have hGcount : G.Countable := Set.countable_iUnion hGc
  have hGmeas : MeasurableSet (⋃₀ G) :=
    MeasurableSet.sUnion hGcount fun S hS => hF S (hGsub hS)
  have hle : μ (⋃₀ G) ≤ sSup V := le_sSup ⟨G, hGsub, hGcount, rfl⟩
  have hge : sSup V ≤ μ (⋃₀ G) := le_of_tendsto' hlim fun n =>
    hGu n ▸ measure_mono (Set.sUnion_mono (Set.subset_iUnion Gs n))
  refine ⟨G, hGsub, hGcount, fun S hS => ?_⟩
  have hins : μ (⋃₀ insert S G) ≤ sSup V :=
    le_sSup ⟨insert S G, Set.insert_subset hS hGsub, hGcount.insert S, rfl⟩
  rw [Set.sUnion_insert, Set.union_comm, ← Set.union_sdiff_self,
    measure_union Set.disjoint_sdiff_right ((hF S hS).diff hGmeas)] at hins
  have hfin : μ (⋃₀ G) ≠ ⊤ := measure_ne_top μ _
  have h2 : μ (⋃₀ G) + μ (S \ ⋃₀ G) ≤ μ (⋃₀ G) + 0 := by
    rw [add_zero]
    exact hins.trans (le_antisymm hle hge).ge
  exact le_antisymm ((ENNReal.add_le_add_iff_left hfin).mp h2) zero_le

end HadwigerNelsonSeven

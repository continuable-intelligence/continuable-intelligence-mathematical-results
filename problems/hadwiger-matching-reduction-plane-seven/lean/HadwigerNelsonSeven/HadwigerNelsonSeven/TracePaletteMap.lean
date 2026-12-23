import HadwigerNelsonSeven.TraceClosure

set_option autoImplicit false

/-!
# Palettes of a measurable colouring

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Definition 5.1:

> For a label i, form the essential measurable union Dx,i = ess union_{b ∈ W x} {e : bi(e) > 0}.
> The maximal palette is the measurable set-valued function Px(e) = {i : e ∈ Dx,i}, defined up to
> angular null sets.

and Sec. 5.1: "For completeness, the essential union for a fixed label can always be taken over a
countable subfamily."

Every trace has its positive coordinates in the palette almost everywhere, every label of the
palette is carried by a trace at that angle, and the palette is nonempty almost everywhere.
`exists_periodic_palette` transfers the palette for the angular measure `angleMeasure` on `(0, 2π]`
to a `2π`-periodic palette on the whole line, with the almost-everywhere statements for Lebesgue
measure on `ℝ`, the form consumed by `palette_transport_tau_false` (`ae_comp_toIocMod`: the bad set
of the periodic extension lies in the countable union of the translates of a null set by `2πm`,
`m ∈ ℤ`).
-/

namespace HadwigerNelsonSeven

open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace ENNReal

/-- The positivity set of a coordinate of an `L²` element is measurable. -/
theorem measurableSet_pos_coord {μ : Measure ℝ} {k : ℕ}
    (bl : Lp (EuclideanSpace ℝ (Fin k)) 2 μ) (i : Fin k) : MeasurableSet {s | 0 < bl s i} := by
  have hm : Measurable (bl : ℝ → EuclideanSpace ℝ (Fin k)) := (Lp.stronglyMeasurable bl).measurable
  have hi : Continuous fun v : EuclideanSpace ℝ (Fin k) => v i := by fun_prop
  exact measurableSet_lt measurable_const (hi.measurable.comp hm)

/-- **(palettes on one period).** -/
theorem exists_palette (μ : Measure ℝ) [IsFiniteMeasure μ] {k : ℕ} {c : Plane → Fin k}
    (hc : Measurable c) (x : Plane) :
    ∃ P : ℝ → Finset (Fin k), (∀ i, MeasurableSet {s | i ∈ P s}) ∧
      (∀ bl ∈ traceSet μ hc x, ∀ᵐ s ∂μ, ∀ i, 0 < bl s i → i ∈ P s) ∧
      (∀ s i, i ∈ P s → ∃ bl ∈ traceSet μ hc x, 0 < bl s i) ∧
      ∀ᵐ s ∂μ, (P s).Nonempty := by
  classical
  have hF : ∀ i : Fin k, ∀ S ∈ {S : Set ℝ | ∃ bl ∈ traceSet μ hc x, S = {s | 0 < bl s i}},
      MeasurableSet S := by
    rintro i S ⟨bl, -, rfl⟩
    exact measurableSet_pos_coord bl i
  choose G hGF hGc hGn using fun i => exists_countable_essUnion μ _ (hF i)
  refine ⟨fun s => Finset.univ.filter fun i => s ∈ ⋃₀ G i, fun i => ?_, fun bl hbl => ?_,
    fun s i hi => ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact MeasurableSet.sUnion (hGc i) fun S hS => hF i S (hGF i hS)
  · refine ae_all_iff.2 fun i => ae_iff.2 (measure_mono_null (fun s hs => ?_)
      (hGn i _ ⟨bl, hbl, rfl⟩))
    have hs' : ¬ (0 < bl s i → i ∈ Finset.univ.filter fun i => s ∈ ⋃₀ G i) := hs
    rw [Classical.not_imp] at hs'
    exact ⟨hs'.1, fun h => hs'.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨S, hS, hsS⟩ := hi
    obtain ⟨bl, hbl, rfl⟩ := hGF i hS
    exact ⟨bl, hbl, hsS⟩
  · obtain ⟨bl, hbl⟩ := traceSet_nonempty μ hc x
    have hcov : ∀ᵐ s ∂μ, ∀ i, 0 < bl s i → s ∈ ⋃₀ G i := by
      refine ae_all_iff.2 fun i => ae_iff.2 (measure_mono_null (fun s hs => ?_)
        (hGn i _ ⟨bl, hbl, rfl⟩))
      have hs' : ¬ (0 < bl s i → s ∈ ⋃₀ G i) := hs
      rw [Classical.not_imp] at hs'
      exact hs'
    filter_upwards [simplex_of_mem_traceSet μ hc hbl, hcov] with s hs hc'
    have hex : ∃ i, 0 < bl s i := by
      by_contra hne
      simp only [not_exists, not_lt] at hne
      have : ∑ i, bl s i ≤ 0 := Finset.sum_nonpos fun i _ => hne i
      linarith [hs.2]
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, by simpa using hc' i hi⟩

theorem measurable_toIocMod_two_pi : Measurable (toIocMod two_pi_pos 0) := by
  have h : (toIocMod two_pi_pos 0 : ℝ → ℝ) =
      fun b => b - ((-⌊(0 + 2 * π - b) / (2 * π)⌋ : ℤ) : ℝ) * (2 * π) := by
    funext b
    rw [← self_sub_toIocDiv_zsmul, toIocDiv_eq_neg_floor, zsmul_eq_mul]
  rw [h]
  have hf : Measurable fun b : ℝ => ((-⌊(0 + 2 * π - b) / (2 * π)⌋ : ℤ) : ℝ) :=
    (measurable_of_countable fun n : ℤ => ((-n : ℤ) : ℝ)).comp
      (Int.measurable_floor.comp (by fun_prop))
  exact measurable_id.sub (hf.mul_const _)

/-- A property that holds for almost every angle of `(0, 2π]` holds, at the reduced angle, for
almost every real number. -/
theorem ae_comp_toIocMod {p : ℝ → Prop} (h : ∀ᵐ s ∂angleMeasure, p s) :
    ∀ᵐ s, p (toIocMod two_pi_pos 0 s) := by
  rw [angleMeasure, ae_restrict_iff' measurableSet_Ioc, ae_iff] at h
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_iUnion_null fun m : ℤ =>
    (measure_preimage_add_right (volume : Measure ℝ) (m • (2 * π)) _).trans h)
  intro s hs
  refine Set.mem_iUnion.2 ⟨-toIocDiv two_pi_pos 0 s, ?_⟩
  have he : s + (-toIocDiv two_pi_pos 0 s) • (2 * π) = toIocMod two_pi_pos 0 s := by
    rw [neg_zsmul, ← sub_eq_add_neg, self_sub_toIocDiv_zsmul]
  have hmem := toIocMod_mem_Ioc two_pi_pos 0 s
  rw [zero_add] at hmem
  change ¬ (s + (-toIocDiv two_pi_pos 0 s) • (2 * π) ∈ Set.Ioc 0 (2 * π) →
    p (s + (-toIocDiv two_pi_pos 0 s) • (2 * π)))
  rw [he]
  exact fun hcontra => hs (hcontra hmem)

/-- The `2π`-periodic palette at a centre, with the almost-everywhere statements for Lebesgue
measure on the whole line. -/
theorem exists_periodic_palette {k : ℕ} {c : Plane → Fin k} (hc : Measurable c) (x : Plane) :
    ∃ P : ℝ → Finset (Fin k), (∀ i, MeasurableSet {s | i ∈ P s}) ∧
      Function.Periodic P (2 * π) ∧
      (∀ bl ∈ traceSet angleMeasure hc x, ∀ᵐ s, ∀ i,
        0 < bl (toIocMod two_pi_pos 0 s) i → i ∈ P s) ∧
      (∀ s i, i ∈ P s →
        ∃ bl ∈ traceSet angleMeasure hc x, 0 < bl (toIocMod two_pi_pos 0 s) i) ∧
      ∀ᵐ s, (P s).Nonempty := by
  obtain ⟨P, hm, hcov, hgen, hne⟩ := exists_palette angleMeasure hc x
  refine ⟨fun s => P (toIocMod two_pi_pos 0 s), fun i => measurable_toIocMod_two_pi (hm i),
    fun s => by simp only [toIocMod_periodic two_pi_pos 0 s], fun bl hbl => ae_comp_toIocMod
      (hcov bl hbl), fun s i hi => hgen _ i hi, ae_comp_toIocMod hne⟩

end HadwigerNelsonSeven

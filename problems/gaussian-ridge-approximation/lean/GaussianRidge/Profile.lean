import Mathlib

set_option autoImplicit false

/-!
# Measurable profiles
-/

namespace GaussianRidge

open MeasureTheory Filter Topology

/-- If `g ∘ f` is almost everywhere measurable, with `f` continuous, then `g` may be replaced by a
Borel function. -/
theorem exists_measurable_profile {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ] {f : E → ℝ}
    (hf : Continuous f) {g : ℝ → ℝ} (hg : AEStronglyMeasurable (fun x => g (f x)) μ) :
    ∃ g' : ℝ → ℝ, Measurable g' ∧ ∀ᵐ x ∂μ, g (f x) = g' (f x) := by
  obtain ⟨h, hh, hgh⟩ := hg
  obtain ⟨v, hv, hvh⟩ := eventually_iff_exists_mem.1 hgh
  set s : Set E := (toMeasurable μ vᶜ)ᶜ with hsdef
  have hs : ∀ x ∈ s, g (f x) = h x := fun x hx => hvh x (by
    by_contra hxv; exact hx (subset_toMeasurable μ vᶜ hxv))
  have hsm : MeasurableSet s := (measurableSet_toMeasurable μ vᶜ).compl
  have hs0 : μ sᶜ = 0 := by rw [hsdef, compl_compl, measure_toMeasurable]; exact hv
  have hK : ∀ n : ℕ, ∃ K ⊆ s, IsCompact K ∧ μ (s \ K) < (n + 1 : ENNReal)⁻¹ := fun n =>
    hsm.exists_isCompact_sdiff_lt (measure_ne_top μ s) (by simp)
  choose K hKs hKc hKμ using hK
  set T : Set E := ⋃ n, K n with hT
  have hTm : MeasurableSet T := MeasurableSet.iUnion fun n => (hKc n).isClosed.measurableSet
  have hTs : T ⊆ s := Set.iUnion_subset hKs
  have hT0 : μ Tᶜ = 0 := by
    have h1 : μ (s \ T) = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (a := ε) (by simpa using hε.ne')
      rw [zero_add]
      calc μ (s \ T) ≤ μ (s \ K n) := measure_mono (Set.sdiff_subset_sdiff_right
            (Set.subset_iUnion K n))
        _ ≤ (n + 1 : ENNReal)⁻¹ := (hKμ n).le
        _ ≤ (n : ENNReal)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
        _ ≤ ε := hn.le
    refine measure_mono_null (t := sᶜ ∪ s \ T) (fun x hx => ?_) (measure_union_null hs0 h1)
    by_cases hxs : x ∈ s
    · exact Or.inr ⟨hxs, hx⟩
    · exact Or.inl hxs
  have : StandardBorelSpace T := hTm.standardBorel
  set F : T → ℝ := fun x => f x
  have hF : Measurable F := hf.measurable.comp measurable_subtype_coe
  have hrange : MeasurableSet (Set.range F) := by
    have h1 : Set.range F = ⋃ n, f '' K n := by
      rw [← Set.image_iUnion, ← hT]
      ext y; simp [F]
    rw [h1]
    exact MeasurableSet.iUnion fun n => ((hKc n).image hf).isClosed.measurableSet
  have h2 : Measurable (g ∘ F) := by
    have h3 : g ∘ F = fun x : T => h x := funext fun x => hs x (hTs x.2)
    rw [h3]
    exact hh.measurable.comp measurable_subtype_coe
  have h4 := hF.measurable_comp_iff_restrict.1 h2
  refine ⟨Function.extend Subtype.val (Set.domRestrict (Set.range F) g) fun _ => 0,
    (MeasurableEmbedding.subtype_coe hrange).measurable_extend h4 measurable_const, ?_⟩
  have h5 : ∀ᵐ x ∂μ, x ∈ T := hT0
  filter_upwards [h5] with x hx
  have h6 := (Subtype.val_injective (p := (· ∈ Set.range F))).extend_apply
    (Set.domRestrict (Set.range F) g) (fun _ => 0) ⟨f x, ⟨⟨x, hx⟩, rfl⟩⟩
  exact h6.symm

end GaussianRidge

import Mathlib

set_option autoImplicit false

/-!
# Complementary-triple exclusion (CTE) for palettes satisfying (5.2)

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Lemma 5.2 (1):

> For almost every independent-angle pair `(e, v) ∈ S × S`, `c(x + e + v) ∉ Px(e) ∪ Px(v)`. (5.2)

and Corollary 5.4:

> At every fixed center `x`, `Px(f) ∩ Px(Rf) = ∅` for almost every `f ∈ S`. (5.7)

Here these two relations are data: a palette map `P` from angles to sets of labels among six, and a
colour `col e v` (the colour of `x + e + v`), with (5.2) almost everywhere for the product of two
copies of a measure `μ` on the angles; (5.7) with the rotation `R` read as the shift by `κ` on the
real line of angles (Lebesgue measure, translation invariant; `κ = π/3` in the source).

- `cte`: `|P(e) ∪ P(v)| ≤ 5` for almost every `(e, v)`: the colour `col e v` is a label outside the
  union.
- `cte_union_ne_univ`: if `T₁ ⊆ P(e)` on a set of positive measure and `T₂ ⊆ P(v)` on a set of
  positive measure, then `T₁ ∪ T₂` is not all six labels; in particular the triples realized on
  sets of positive measure form an intersecting family (`cte_triples_intersect`).
- `cte_rotation`: if `A ⊆ P(f)` (a triple) for almost every `f ∈ B`, and (5.7) holds, then
  `|P(f + κ)| ≤ 2` for almost every `f ∈ B`: (5.7) puts `P(f + κ)` inside the complement of `A`, and
  CTE excludes the whole complement on a set of positive measure.
- `cte_rotation_data_satisfiable`: the data of `cte_rotation` have a model with a triple on an
  interval of positive measure.
-/

namespace HadwigerNelsonSeven

open MeasureTheory Finset

/-- CTE: under (5.2), `|P(e) ∪ P(v)| ≤ 5` for almost every pair of angles. -/
theorem cte {μ : Measure ℝ} {P : ℝ → Finset (Fin 6)} {col : ℝ → ℝ → Fin 6}
    (h52 : ∀ᵐ ev ∂(μ.prod μ), col ev.1 ev.2 ∉ P ev.1 ∪ P ev.2) :
    ∀ᵐ ev ∂(μ.prod μ), #(P ev.1 ∪ P ev.2) ≤ 5 := by
  filter_upwards [h52] with ev h
  by_contra hc
  have h6 : #(P ev.1 ∪ P ev.2) = Fintype.card (Fin 6) := by
    have := card_le_univ (P ev.1 ∪ P ev.2)
    simp only [Fintype.card_fin] at this ⊢
    omega
  rw [card_eq_iff_eq_univ] at h6
  exact h (h6 ▸ mem_univ _)

/-- Two label sets realized inside the palettes on sets of positive measure do not cover all six
labels. -/
theorem cte_union_ne_univ {μ : Measure ℝ} [SFinite μ] {P : ℝ → Finset (Fin 6)}
    {col : ℝ → ℝ → Fin 6} (h52 : ∀ᵐ ev ∂(μ.prod μ), col ev.1 ev.2 ∉ P ev.1 ∪ P ev.2)
    {T₁ T₂ : Finset (Fin 6)} (h1 : μ {e | T₁ ⊆ P e} ≠ 0) (h2 : μ {v | T₂ ⊆ P v} ≠ 0) :
    T₁ ∪ T₂ ≠ univ := by
  intro hT
  have hsub : {e | T₁ ⊆ P e} ×ˢ {v | T₂ ⊆ P v} ⊆
      {ev : ℝ × ℝ | ¬ col ev.1 ev.2 ∉ P ev.1 ∪ P ev.2} := by
    rintro ⟨e, v⟩ ⟨he, hv⟩
    simp only [Set.mem_ofPred_eq, not_not]
    have : col e v ∈ T₁ ∪ T₂ := hT ▸ mem_univ _
    rcases mem_union.mp this with h | h
    · exact mem_union_left _ (he h)
    · exact mem_union_right _ (hv h)
  have h0 : μ.prod μ ({e | T₁ ⊆ P e} ×ˢ {v | T₂ ⊆ P v}) = 0 :=
    measure_mono_null hsub (ae_iff.mp h52)
  rw [Measure.prod_prod, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact h1 h0
  · exact h2 h0

/-- The triples realized inside the palettes on sets of positive measure pairwise intersect. -/
theorem cte_triples_intersect {μ : Measure ℝ} [SFinite μ] {P : ℝ → Finset (Fin 6)}
    {col : ℝ → ℝ → Fin 6} (h52 : ∀ᵐ ev ∂(μ.prod μ), col ev.1 ev.2 ∉ P ev.1 ∪ P ev.2)
    {T₁ T₂ : Finset (Fin 6)} (hc1 : #T₁ = 3) (hc2 : #T₂ = 3)
    (h1 : μ {e | T₁ ⊆ P e} ≠ 0) (h2 : μ {v | T₂ ⊆ P v} ≠ 0) : (T₁ ∩ T₂).Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro hd
  apply cte_union_ne_univ h52 h1 h2
  rw [← card_eq_iff_eq_univ, card_union_of_disjoint (disjoint_iff_inter_eq_empty.mpr hd), hc1,
    hc2]
  rfl

/-- CTE at the rotation: if a triple `A` lies in the palettes almost everywhere on `B` and (5.7)
holds for the shift `κ`, then `|P(f + κ)| ≤ 2` for almost every `f ∈ B`. -/
theorem cte_rotation {P : ℝ → Finset (Fin 6)} {col : ℝ → ℝ → Fin 6}
    (h52 : ∀ᵐ ev ∂(volume.prod volume), col ev.1 ev.2 ∉ P ev.1 ∪ P ev.2)
    (κ : ℝ) (h57 : ∀ᵐ f ∂volume, Disjoint (P f) (P (f + κ)))
    {A : Finset (Fin 6)} (hA : #A = 3) {B : Set ℝ} (hAB : ∀ᵐ f ∂volume, f ∈ B → A ⊆ P f) :
    ∀ᵐ f ∂volume, f ∈ B → #(P (f + κ)) ≤ 2 := by
  rw [ae_iff]
  by_contra hne
  set F : Set ℝ := {f | ¬ (f ∈ B → #(P (f + κ)) ≤ 2)} ∩
    {f | Disjoint (P f) (P (f + κ))} ∩ {f | f ∈ B → A ⊆ P f}
  have hF : volume F ≠ 0 := by
    intro h0
    apply hne
    have hcov : {f | ¬ (f ∈ B → #(P (f + κ)) ≤ 2)} ⊆
        F ∪ {f | ¬ Disjoint (P f) (P (f + κ))} ∪ {f | ¬ (f ∈ B → A ⊆ P f)} := by
      intro f hf
      by_cases h1 : Disjoint (P f) (P (f + κ))
      · by_cases h2 : f ∈ B → A ⊆ P f
        · exact Or.inl (Or.inl ⟨⟨hf, h1⟩, h2⟩)
        · exact Or.inr h2
      · exact Or.inl (Or.inr h1)
    refine measure_mono_null hcov (measure_union_null (measure_union_null h0 ?_) ?_)
    · exact ae_iff.mp h57
    · exact ae_iff.mp hAB
  -- on `F`, the palette at `f + κ` is the complement of `A`
  have hFc : ∀ f ∈ F, Aᶜ ⊆ P (f + κ) := by
    rintro f ⟨⟨hf, hd⟩, hab⟩
    have hf' : ¬ (f ∈ B → #(P (f + κ)) ≤ 2) := hf
    obtain ⟨hfB, hfc⟩ := Classical.not_imp.mp hf'
    have hAP := hab hfB
    have hsub : P (f + κ) ⊆ Aᶜ := by
      intro i hi
      rw [mem_compl]
      intro hiA
      exact disjoint_left.mp hd (hAP hiA) hi
    have hcard : #(Aᶜ) ≤ #(P (f + κ)) := by
      rw [card_compl, hA, Fintype.card_fin]; omega
    exact (eq_of_subset_of_card_le hsub hcard).symm.subset
  have h1 : volume {e | A ⊆ P e} ≠ 0 := by
    intro h0
    apply hF
    refine measure_mono_null ?_ h0
    rintro f ⟨⟨hf, -⟩, hab⟩
    have hf' : ¬ (f ∈ B → #(P (f + κ)) ≤ 2) := hf
    exact hab (Classical.not_imp.mp hf').1
  have h2 : volume {v | Aᶜ ⊆ P v} ≠ 0 := by
    intro h0
    apply hF
    have hpre : F ⊆ (fun f => f + κ) ⁻¹' {v | Aᶜ ⊆ P v} := fun f hf => hFc f hf
    refine measure_mono_null hpre ?_
    rw [measure_preimage_add_right]
    exact h0
  exact cte_union_ne_univ h52 h1 h2 (by rw [union_compl])

/-- The data of `cte_rotation` are satisfiable with a triple on an interval of positive measure:
palettes `{0, 1, 2}` and `{3}` alternate on the intervals `[kκ, (k + 1)κ)`, and the colour `4`
avoids every palette. -/
theorem cte_rotation_data_satisfiable (κ : ℝ) (hκ : 0 < κ) :
    ∃ (P : ℝ → Finset (Fin 6)) (col : ℝ → ℝ → Fin 6) (B : Set ℝ),
      (∀ᵐ ev ∂(volume.prod volume), col ev.1 ev.2 ∉ P ev.1 ∪ P ev.2) ∧
      (∀ᵐ f ∂volume, Disjoint (P f) (P (f + κ))) ∧
      volume B ≠ 0 ∧ (∀ᵐ f ∂volume, f ∈ B → ({0, 1, 2} : Finset (Fin 6)) ⊆ P f) := by
  classical
  let P : ℝ → Finset (Fin 6) := fun f => if Even ⌊f / κ⌋ then {0, 1, 2} else {3}
  refine ⟨P, fun _ _ => 4, Set.Ico 0 κ, ?_, ?_, ?_, ?_⟩
  · refine Filter.Eventually.of_forall (fun ev => ?_)
    simp only [P]
    split_ifs <;> decide
  · refine Filter.Eventually.of_forall (fun f => ?_)
    have hfl : ⌊(f + κ) / κ⌋ = ⌊f / κ⌋ + 1 := by
      rw [add_div, div_self hκ.ne', Int.floor_add_one]
    simp only [P, hfl, Int.even_add_one]
    split_ifs <;> decide
  · rw [Real.volume_Ico]; simp [hκ]
  · refine Filter.Eventually.of_forall (fun f hf => ?_)
    have h0 : ⌊f / κ⌋ = 0 := by
      rw [Int.floor_eq_iff]
      constructor
      · simp only [Int.cast_zero]; exact div_nonneg hf.1 hκ.le
      · simp only [Int.cast_zero, zero_add]; rw [div_lt_one hκ]; exact hf.2
    simp only [P, h0]
    rw [if_pos ⟨0, by norm_num⟩]

end HadwigerNelsonSeven

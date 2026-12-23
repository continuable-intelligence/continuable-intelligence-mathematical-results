import HadwigerNelsonSeven.PaletteSixty
import HadwigerNelsonSeven.PaletteCTE

set_option autoImplicit false

/-!
# Complementary-triple exclusion for the palettes of a weak measurable colouring

- `palette_cte`: `|P(e) ∪ P(v)| ≤ 5` for almost every pair of angles.
- `palette_triples_intersect`: triples realized on sets of positive measure intersect.
- `palette_card_le_two_sixty`: next to a realized triple the palette rotated by `π/3` has at most
  two labels.
- `realized_sixty_null`: the realized set `{f | A ⊆ P f}` of a nonempty `A` meets its shift by
  `π/3` in a null set.

`IsWeakMeasurableColouring.exists_palette_cte` bundles them for one choice of palettes.
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Real Set

/-- (5.2) of Lemma 5.2 at a centre `x`, in the colour form consumed by `cte`. -/
theorem ae_prod_col_not_mem {c : Plane → Fin 6} {x : Plane} {P : ℝ → Finset (Fin 6)}
    (h52 : ∀ᵐ p : ℝ × ℝ, ∀ i, i ∈ P p.1 ∪ P p.2 → c (x + unitVec p.1 + unitVec p.2) ≠ i) :
    ∀ᵐ ev ∂(volume.prod volume),
      (fun e v => c (x + unitVec e + unitVec v)) ev.1 ev.2 ∉ P ev.1 ∪ P ev.2 := by
  rw [← Measure.volume_eq_prod]
  filter_upwards [h52] with p hp hmem
  exact hp _ hmem rfl

/-- **CTE for the palettes of a centre.** Under (5.2), `|P(e) ∪ P(v)| ≤ 5` for almost every
pair of angles. -/
theorem palette_cte {c : Plane → Fin 6} {x : Plane} {P : ℝ → Finset (Fin 6)}
    (h52 : ∀ᵐ p : ℝ × ℝ, ∀ i, i ∈ P p.1 ∪ P p.2 → c (x + unitVec p.1 + unitVec p.2) ≠ i) :
    ∀ᵐ p : ℝ × ℝ, (P p.1 ∪ P p.2).card ≤ 5 := by
  have h := cte (col := fun e v => c (x + unitVec e + unitVec v)) (ae_prod_col_not_mem h52)
  rwa [← Measure.volume_eq_prod] at h

/-- **Realized triples intersect.** Under (5.2), two triples realized inside the palettes of one
centre on sets of positive measure have a common label. -/
theorem palette_triples_intersect {c : Plane → Fin 6} {x : Plane} {P : ℝ → Finset (Fin 6)}
    (h52 : ∀ᵐ p : ℝ × ℝ, ∀ i, i ∈ P p.1 ∪ P p.2 → c (x + unitVec p.1 + unitVec p.2) ≠ i)
    {T₁ T₂ : Finset (Fin 6)} (hc1 : T₁.card = 3) (hc2 : T₂.card = 3)
    (h1 : volume {e | T₁ ⊆ P e} ≠ 0) (h2 : volume {v | T₂ ⊆ P v} ≠ 0) : (T₁ ∩ T₂).Nonempty :=
  cte_triples_intersect (col := fun e v => c (x + unitVec e + unitVec v))
    (ae_prod_col_not_mem h52) hc1 hc2 h1 h2

/-- **Rotation bound.** Under (5.2) and (5.7), if a triple `A` lies in the palettes almost
everywhere on `B`, the palette rotated by `π/3` has at most two labels almost everywhere
on `B`. -/
theorem palette_card_le_two_sixty {c : Plane → Fin 6} {x : Plane} {P : ℝ → Finset (Fin 6)}
    (h52 : ∀ᵐ p : ℝ × ℝ, ∀ i, i ∈ P p.1 ∪ P p.2 → c (x + unitVec p.1 + unitVec p.2) ≠ i)
    (h57 : ∀ᵐ f, Disjoint (P f) (P (f + π / 3))) {A : Finset (Fin 6)} (hA : A.card = 3)
    {B : Set ℝ} (hAB : ∀ᵐ f, f ∈ B → A ⊆ P f) : ∀ᵐ f, f ∈ B → (P (f + π / 3)).card ≤ 2 :=
  cte_rotation (col := fun e v => c (x + unitVec e + unitVec v))
    (ae_prod_col_not_mem h52) (π / 3) h57 hA hAB

/-- **Realized set law.** Under (5.7), the realized set `{f | A ⊆ P f}` of a nonempty `A` meets
its shift by `π/3` in a null set. -/
theorem realized_sixty_null {k : ℕ} {P : ℝ → Finset (Fin k)}
    (h57 : ∀ᵐ f, Disjoint (P f) (P (f + π / 3))) {A : Finset (Fin k)} (hA : A.Nonempty) :
    volume ({f | A ⊆ P f} ∩ {f | A ⊆ P (f + π / 3)}) = 0 := by
  refine measure_mono_null (fun f hf => ?_) (ae_iff.1 h57)
  obtain ⟨a, ha⟩ := hA
  change ¬ Disjoint (P f) (P (f + π / 3))
  intro hd
  exact Finset.disjoint_left.1 hd ((show A ⊆ P f from hf.1) ha)
    ((show A ⊆ P (f + π / 3) from hf.2) ha)

/-- **CTE for a weak measurable 6-colouring**. One choice of palettes satisfies (5.2), (5.7), CTE,
the intersection of realized triples, the rotation bound and the realized set law at every centre.
-/
theorem IsWeakMeasurableColouring.exists_palette_cte {c : Plane → Fin 6}
    (hw : IsWeakMeasurableColouring c) (hc : Measurable c) :
    ∃ P : Plane → ℝ → Finset (Fin 6),
      (∀ x, ∀ᵐ p : ℝ × ℝ, ∀ i, i ∈ P x p.1 ∪ P x p.2 → c (x + unitVec p.1 + unitVec p.2) ≠ i) ∧
      (∀ x, ∀ᵐ f, Disjoint (P x f) (P x (f + π / 3))) ∧
      (∀ x, ∀ᵐ p : ℝ × ℝ, (P x p.1 ∪ P x p.2).card ≤ 5) ∧
      (∀ x (T₁ T₂ : Finset (Fin 6)), T₁.card = 3 → T₂.card = 3 → volume {e | T₁ ⊆ P x e} ≠ 0 →
        volume {e | T₂ ⊆ P x e} ≠ 0 → (T₁ ∩ T₂).Nonempty) ∧
      (∀ x (A : Finset (Fin 6)) (B : Set ℝ), A.card = 3 → (∀ᵐ f, f ∈ B → A ⊆ P x f) →
        ∀ᵐ f, f ∈ B → (P x (f + π / 3)).card ≤ 2) ∧
      ∀ x (A : Finset (Fin 6)), A.Nonempty →
        volume ({f | A ⊆ P x f} ∩ {f | A ⊆ P x (f + π / 3)}) = 0 := by
  obtain ⟨P, hm, -, -, -, hgen, h52, hdz, -⟩ := hw.exists_palette_transfer hc
  have h57 : ∀ x, ∀ᵐ f, Disjoint (P x f) (P x (f + π / 3)) := fun x =>
    ae_disjoint_palette_sixty hc (hm x) (hdz x) (hgen x)
  exact ⟨P, h52, h57, fun x => palette_cte (h52 x),
    fun x _ _ h1 h2 h3 h4 => palette_triples_intersect (h52 x) h1 h2 h3 h4,
    fun x _ _ hA hAB => palette_card_le_two_sixty (h52 x) (h57 x) hA hAB,
    fun x _ hA => realized_sixty_null (h57 x) hA⟩

/-- Satisfiability witness of the hypotheses of this module (regression guard): for the constant
colour `4` and the palettes `{0, 1, 2}`, `{3}` alternating on the intervals of length `π/3`,
(5.2) and (5.7) hold and the triple `{0, 1, 2}` is realized on a set of positive measure. -/
theorem palette_realized_hyps_witness (x : Plane) :
    ∃ P : ℝ → Finset (Fin 6),
      (∀ᵐ p : ℝ × ℝ, ∀ i, i ∈ P p.1 ∪ P p.2 →
        (fun _ : Plane => (4 : Fin 6)) (x + unitVec p.1 + unitVec p.2) ≠ i) ∧
      (∀ᵐ f, Disjoint (P f) (P (f + π / 3))) ∧
      volume {f | ({0, 1, 2} : Finset (Fin 6)) ⊆ P f} ≠ 0 := by
  classical
  have hκ : (0 : ℝ) < π / 3 := by positivity
  let P : ℝ → Finset (Fin 6) := fun f => if Even ⌊f / (π / 3)⌋ then {0, 1, 2} else {3}
  have h4 : ∀ f, (4 : Fin 6) ∉ P f := fun f => by
    simp only [P]
    split_ifs <;> decide
  refine ⟨P, ae_of_all _ fun p i hi h => ?_, ae_of_all _ fun f => ?_, ?_⟩
  · rw [← show (4 : Fin 6) = i from h] at hi
    rcases Finset.mem_union.1 hi with h1 | h1
    · exact h4 _ h1
    · exact h4 _ h1
  · have hfl : ⌊(f + π / 3) / (π / 3)⌋ = ⌊f / (π / 3)⌋ + 1 := by
      rw [add_div, div_self hκ.ne', Int.floor_add_one]
    simp only [P, hfl, Int.even_add_one]
    split_ifs <;> decide
  · refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (s := Ico 0 (π / 3)) fun f hf => ?_))
    · rw [Real.volume_Ico]
      simp [hκ]
    · have h0 : ⌊f / (π / 3)⌋ = 0 := by
        rw [Int.floor_eq_iff]
        constructor
        · simp only [Int.cast_zero]; exact div_nonneg hf.1 hκ.le
        · simp only [Int.cast_zero, zero_add]; rw [div_lt_one hκ]; exact hf.2
      change ({0, 1, 2} : Finset (Fin 6)) ⊆ P f
      simp only [P, h0]
      rw [if_pos ⟨0, by norm_num⟩]

end HadwigerNelsonSeven
